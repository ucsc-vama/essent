package essent

import essent.Extract._
import essent.Graph.NodeID
import essent.Util._
import essent.ir._
import firrtl._
import firrtl.ir._
import firrtl.PrimOps._
import logger._

import java.io.{BufferedWriter, File, FileWriter}
import java.nio.file.{Files, Path, Paths}
import collection.mutable.ArrayBuffer

import scala.collection.immutable.BitSet
import scala.jdk.CollectionConverters._

// Runs the standalone RepCut-Partitioner (`rcp`) on the statement DAG.
// The embedded partitioner that used to live in ThreadPartitioner.scala is
// gone; the external tool owns the RepCut algorithm.
class ExternalPartitioner(sg: StatementGraph, opt: OptFlags) extends LazyLogging {
  val parts = ArrayBuffer[BitSet]()
  val parts_read = ArrayBuffer[ArrayBuffer[Int]]()
  val parts_write = ArrayBuffer[ArrayBuffer[Int]]()

  private val idToNodeWeight = ArrayBuffer.fill(sg.numNodes())(-1)
  private val idToStmt = sg.idToStmt

  // Only statements that participate in simulation are nodes in the graph.
  // State elements and placeholders are represented as invalid nodes.
  private def isValidNode(id: NodeID): Boolean = {
    if (!sg.validNodes.contains(id)) false
    else sg.idToStmt(id) match {
      case _: DefNode | _: Connect | _: RegUpdate | _: MemWrite | _: Print | _: Stop => true
      case _ => false
    }
  }

  def calculateNodeWeight(id: NodeID): Int = {
    if (idToNodeWeight(id) != -1) {
      return idToNodeWeight(id)
    }


    def exprWeight(e: Expression): Int = e match {

      case r: Reference => r.kind match {
        case firrtl.PortKind => 0
        case firrtl.MemKind => 0
        case firrtl.RegKind => 0
        case firrtl.InstanceKind => 0
        // Connect to other nodes will be handled as dependency, ignore here
        case firrtl.NodeKind => 0
        case _ => 0
      }
      case u: UIntLiteral => {
        val width = u.tpe match {
          case UIntType(IntWidth(w)) => w.toInt
        }
        width
      }
      case s: SIntLiteral => {
        val width = s.tpe match {
          case SIntType(IntWidth(w)) => w.toInt
        }
        width
      }


      case op: DoPrim => {
        val opWidth = op.args map(_.tpe match {
          case UIntType(IntWidth(w)) => w.toInt
          case SIntType(IntWidth(w)) => w.toInt
          case AsyncResetType => 1
          case tpe => throw new Exception(s"Unknown type ${tpe}")
        })
        val maxOpWidth = opWidth.max
        val nWords = (maxOpWidth + 63) / 64

        val opWeight = op.op match {
          case Add | Addw | Sub | Subw => (maxOpWidth + 1) match {
            case w if (w <= 64) => 2
            case w if (w <= 128) => 8
            case w if (w <= 256) => 16
            case _ => 30
          }

          case Mul => maxOpWidth match {
            case m if (m <= 64) => opWidth.min match {
              case w if (w <= 8) => 1
              case w if (w <= 16) => 9
              case _ => 25
            }
            case _ => 25
          }

          // Div/Rem only supports less than 64 bits
          case Div | Rem => 6

          // Logic
          case Eq | Geq | Gt | Leq | Lt | Neq => maxOpWidth match {
            case w if (w <= 64) => 1
            case w if (w <= 128) => 3
            case _ => 5
          }

          // Shift
          case Dshl => {
            val outputWidth = opWidth.head + (1 << opWidth.last) - 1
            if (outputWidth <= 64) 3 else 24
          }
          case Dshlw => {
            if (maxOpWidth <= 64) 6 else nWords * 20
          }
          case Dshr => {
            if (maxOpWidth <= 64) 5 else nWords * 20
          }
          // Shl/Shr are static
          case Shl | Shr => 2

          // Conv
          case Pad => 1
          case Bits => 2
          case Cat => if (opWidth.sum <= 64) 2 else nWords * 5
          case Head => 2
          case Tail => 1

          case AsAsyncReset => 0
          case AsSInt | AsUInt => 1

          case Cvt => 1
          case Neg => 1

          // Bitwise
          case And | Or | Xor | Not => if (maxOpWidth <= 64) 2 else nWords * 2
          case Andr | Orr=> nWords

          case Xorr => maxOpWidth match {
            case w if (w == 1) => 5
            case w if (w <= 64) => 20
            case w if (w <= 192) => nWords * 20
            case w => nWords * 10
          }

          case _ => 2
        }

        val argLiterals = op.args.collect{case arg: UIntLiteral => arg} ++ op.args.collect{case arg: SIntLiteral => arg}

        if (argLiterals.nonEmpty) 0 else opWeight + (op.args map{exprWeight}).sum

      }




      case m: Mux => {
        val opWidth = m.tval.tpe match {
          case UIntType(IntWidth(w)) => w.toInt
          case SIntType(IntWidth(w)) => w.toInt
          case AsyncResetType => 1
          case tpe => throw new Exception(s"Unknown type ${tpe}")
        }
        // Assuming condition is either a boolean expr or a reference
//        val condWeight = exprWeight(m.cond)
//        val tvalWeight = exprWeight(m.tval)
//        val fvalWeight = exprWeight(m.fval)
//        2 + condWeight + ((tvalWeight + fvalWeight) / 2)
        val nWords = (opWidth + 63) / 64
        nWords * 6
      }

      case sf: SubField => 0

      // SubAccess: A field in memory
      case sa: SubAccess => {
        exprWeight(sa.index)
      }

      case _ => throw new Exception("Unknown expression type")
    }


    val currentWeight = idToStmt(id) match {
      case d: DefInstance => throw new Exception("DefInstance should not exists here")
      case d: DefRegister => throw new Exception("DefRegister should not exists here")
      case m: DefMemory => throw new Exception("DefMemory should not exists here")

      case st: Stop => 0
      case pr: Print => 0
      case EmptyStmt => 0

      case mw: MemWrite => 1 + exprWeight(mw.wrEn) + exprWeight(mw.wrData)
      case ru: RegUpdate => ru.expr.tpe match {
        case UIntType(IntWidth(w)) => if (w <= 64) 2 else (w.toInt + 63) / 64 + 1
        case SIntType(IntWidth(w)) => if (w <= 64) 2 else (w.toInt + 63) / 64 + 1
        case AsyncResetType => 2
        case _ => 0
      }

      case c: Connect => {
        val valueWeight = exprWeight(c.expr)
        val declWeight = c.loc.tpe match {
          case UIntType(IntWidth(w)) => if (w <= 64) 2 else (w.toInt + 63) / 64 + 1
          case SIntType(IntWidth(w)) => if (w <= 64) 2 else (w.toInt + 63) / 64 + 1
          case AsyncResetType => 2
          case _ => 0
        }
        declWeight + valueWeight
      }

      case d: DefNode => {
        val valueWeight = exprWeight(d.value)
        val declWeight = d.value.tpe match {
          case UIntType(IntWidth(w)) => if (w <= 64) 2 else (w.toInt + 63) / 64 + 1
          case SIntType(IntWidth(w)) => if (w <= 64) 2 else (w.toInt + 63) / 64 + 1
          case AsyncResetType => 2
          case _ => 0
        }
        valueWeight + declWeight
      }

      case _ => throw new Exception("Unknown IR type")
    }

    idToNodeWeight(id) = currentWeight
    currentWeight
  }


  private def findRcp(): Option[Path] = {
    def executable(p: Path) = Files.isRegularFile(p) && Files.isExecutable(p)
    val fromEnv = sys.env.get("RCP_BIN").map(Paths.get(_))
    fromEnv.filter(executable).orElse {
      sys.env.get("PATH").toSeq
        .flatMap(_.split(File.pathSeparator))
        .map(dir => Paths.get(dir, "rcp"))
        .find(executable)
    }
  }

  private def rcpNotFound(): Nothing = {
    val msg =
      """Error: could not find the RepCut partitioner 'rcp' in PATH.
        |
        |RepCut uses the standalone RepCut-Partitioner tool:
        |  https://github.com/ucsc-vama/RepCut-Partitioner
        |
        |Build it and add it to PATH:
        |  git clone https://github.com/ucsc-vama/RepCut-Partitioner
        |  cd RepCut-Partitioner
        |  git submodule update --init --recursive
        |  cmake -S . -B build -DCMAKE_BUILD_TYPE=Release -DCMAKE_INSTALL_PREFIX=install
        |  cmake --build build -j
        |  cmake --install build
        |  export PATH="$PWD/install/bin:$PATH"
        |
        |Alternatively, set RCP_BIN to the rcp executable.
        |""".stripMargin
    System.err.println(msg)
    throw new RuntimeException("rcp was not found (see message above)")
  }

  private def writeGraph(file: Path): Unit = {
    val valid = BitSet.fromSpecific((0 until sg.numNodes()).filter(isValidNode))
    val outEdges = (0 until sg.numNodes()).map { id =>
      if (valid(id)) sg.outNeigh(id).filter(valid).distinct.toSeq else Seq.empty[Int]
    }
    val numEdges = outEdges.map(_.size).sum
    val writer = new BufferedWriter(new FileWriter(file.toFile))
    try {
      writer.write(s"$numEdges ${sg.numNodes()}\n")
      var id = 0
      while (id < sg.numNodes()) {
        val label = sg.idToStmt(id).getClass.getSimpleName.replace('$', '_')
        if (valid(id)) {
          val weight = calculateNodeWeight(id).toFloat
          writer.write(s"$label $weight")
          if (outEdges(id).nonEmpty) {
            writer.write(" ")
            writer.write(outEdges(id).mkString(" "))
          }
        } else {
          writer.write(s"$label -1.0")
        }
        writer.write("\n")
        id += 1
      }
    } finally writer.close()
  }

  private def parseOutput(file: Path): Unit = {
    val lines = Files.readAllLines(file).asScala
    parts.clear()
    lines.foreach { line =>
      val trimmed = line.trim
      val ids =
        if (trimmed.isEmpty) Seq.empty[Int]
        else trimmed.split(",").iterator.map(_.trim.toInt).toSeq
      parts += BitSet.fromSpecific(ids)
    }
    if (parts.length != opt.parallel)
      throw new Exception(
        s"RepCut partitioner returned ${parts.length} partitions, expected ${opt.parallel} (output: $file)")
  }

  private def computeReadWrite(): Unit = {
    parts_read.clear()
    parts_write.clear()
    val ordered = TopologicalSort(sg)
    def isReadStmt(id: NodeID) = sg.idToStmt(id) match {
      case _: DefRegister => true
      case _: DefMemory => true
      case _ => false
    }
    def isWriteStmt(id: NodeID) = sg.idToStmt(id) match {
      case _: RegUpdate => true
      case _: MemWrite => true
      case _ => false
    }
    val readStmtIdsOrdered = ordered.filter(isReadStmt)
    val writeStmtIdsOrdered = ordered.filter(isWriteStmt)
    parts.foreach { part =>
      val partSource = part.toSeq.flatMap(sg.inNeigh).toSet -- part
      val partSink = part.filter(id => sg.outNeigh(id).isEmpty).toSet
      parts_read += readStmtIdsOrdered.filter(partSource.contains)
      parts_write += writeStmtIdsOrdered.filter(partSink.contains)
    }
  }

  def doOpt(): Unit = {
    val rcp = findRcp().getOrElse(rcpNotFound())
    val workDir = Files.createTempDirectory("essent-rcp-")
    val graphFile = workDir.resolve("design.graph")
    val outputFile = workDir.resolve("rcp_output.txt")

    writeGraph(graphFile)

    val cmd = Seq(
      rcp.toString,
      "--graph_file", graphFile.toString,
      "--work_directory", workDir.toString,
      "--nparts", opt.parallel.toString,
      "--threads", "1",
      "--seed", "-1",
      "--log_level", "warn"
    )
    logger.info(s"RepCut partitioner: ${cmd.mkString(" ")}")

    val result = try {
      os.proc(cmd).call(check = false, stdout = os.Pipe, stderr = os.Pipe)
    } catch {
      case _: java.io.IOException => rcpNotFound()
    }

    if (result.exitCode != 0) {
      logger.error(s"RepCut partitioner failed with exit code ${result.exitCode}")
      val err = result.err.text()
      val out = result.out.text()
      if (err.nonEmpty) System.err.println(err)
      if (out.nonEmpty) System.err.println(out)
      throw new Exception(s"RepCut partitioner failed (work directory: $workDir)")
    }

    val report = result.out.text()
    if (report.nonEmpty) logger.info(report)

    parseOutput(outputFile)
    computeReadWrite()

    logger.info(s"Partitioned ${sg.numValidNodes()} valid nodes into ${parts.length} partitions")
    logger.info(s"Partition sizes: ${parts.map(_.size).mkString(", ")}")

    try os.remove.all(os.Path(workDir.toString)) catch { case _: Exception => }
  }
}

object ExternalPartitioner {
  def apply(sg: StatementGraph, opt: OptFlags): ExternalPartitioner = new ExternalPartitioner(sg, opt)
}
