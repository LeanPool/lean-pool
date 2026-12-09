/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TernaryGoldbach.CertificateGeneration.Format

/-! # Regeneration of fixed-point Chebyshev sieve chunks and stages -/

public section

namespace TernaryGoldbach.CertificateGeneration

private structure PrimeRecord where
  index : Nat
  data : String
  statement : String
  proposition : String

private structure PrimeBatch where
  kind : String
  indices : Array Nat

/-- Contiguous batches are specified by start and length. Noncontiguous
batches list their indices explicitly, leaving the expensive chunks separate. -/
private def batchLayout : String := r#"
180:16 196:16 212:16 228:12 240:16 256:16 272:16 288:16 304:16 320:16 336:16 352:8 360:16
376:16 392:16 408:16 424:16 440:16 456:16 472:8 480:16 496:16 512:16 528:16 544:16 560:16
576:16 592:8 600:16 616:16 632:16 648:16 664:16 680:16 696:16 712:8 720:16 736:16 752:16
768:16 784:16 800:16 816:16 832:8 840:10 850,851,852,853,856,873,878 879,892,894,914,916
934,950,951,952,953 954:4 960:5 965,968,969,970,971 972:5 977:5 982:5 987:5 992:5 997:5 1002:5
1007,1008,1009,1010,1014 1015,1016,1017,1018,1021 1022:5 1027:5 1032,1040,1041,1042,1043
1044:5 1049:5 1054:5 1059:5 1064:5 1069,1072,1073,1074,1076 1077:3 1080,1082,1083,1084,1085
1086:5 1091:5 1096:5 1101:5 1106:5 1111,1112,1114,1115,1116 1117:5 1122:5 1127:5 1132:5 1137:5
1142:5 1147:5 1152:5 1157:5 1162:5 1167:5 1172:5 1177,1178,1180,1181,1184 1185:5
1190,1191,1192,1193,1195 1202:5 1207:5 1212:5 1217:5 1222,1224,1225,1226,1227 1228:5 1233:5
1238:5 1243:5 1248,1249,1250,1259,1264 1265:5 1270,1271,1272,1289,1290 1291:5 1296:5 1301:5
1306:5 1311:5 1316:4 1320:5 1325:5 1330:5 1335:5 1340:5 1345:5 1350:5 1355:5 1360:5 1365:5
1370:5 1375:5 1380:5 1385:5 1390:5 1395:5 1400:5 1405:5 1410:5 1415:5 1420:5 1425:5 1430:5
1435:5 1440:5 1445:5 1450:5 1455:5 1460:5 1465:5 1470:5 1475:5 1480:5 1485:5 1490:5 1495:5
1500:5 1505:5 1510:5 1515:5 1520:5 1525:5 1530:5 1535:5 1540:5 1545:5 1550:5 1555:5 1560:5
1565:5 1570:5 1575:5 1580:5 1585:5 1590:5 1595:5 1600:5 1605:5 1610:5 1615:5
1620,1642,1643,1644,1645 1653,1665,1666,1667,1668 1669,1670,1671,1672,1675 1677:3
1680,1682,1683,1684,1685 1686:5 1691:5 1696:5 1701,1702,1711,1713,1715 1716:5 1721:5 1726:5
1731:5 1736:5 1741:5 1746:5 1751:5 1756:5 1761:5 1766:5 1771:5 1776:5 1781:5 1786:5 1791:5
1796:4 1800:5 1805:5 1810:5 1815:5 1820:5 1825:5 1830:5 1835:5 1840:5 1845:5 1850:5 1855:5
1860:5 1865:5 1870:5 1875:5 1880:5 1885:5 1890:5 1895:5 1900:5 1905:5 1910:5 1915:5 1920:5
1925:5 1930:5 1935:5 1940:5 1945:5 1950:5 1955:5 1960:5 1965:5 1970:5 1975:5 1980:5 1985:5
1990:5 1995:5 2000:5 2005:5 2010:5 2015:5
"#

private def natural (text : String) : IO Nat :=
  match text.toNat? with
  | some number => pure number
  | none => throw (IO.userError s!"Invalid prime batch index {text}")

private def batchIndices (text : String) : IO (Array Nat) :=
  match text.splitOn ":" with
  | [start, length] => do
    let start ← natural start
    let length ← natural length
    return (Array.range length).map (start + ·)
  | _ => do
    let indices ← (text.splitOn ",").mapM natural
    return indices.toArray

private def readPrimes (checkout : System.FilePath) : IO (Array PrimeRecord) := do
  let mut records := #[]
  for file in [1:283] do
    let name := s!"TernaryGoldbach/Prelim/PsiSieveData{file}.lean"
    let source ← readUpstream checkout name
    let definitions := declarations source "def gs"
    let checks := declarations source "theorem chunk"
    require (definitions.size == checks.size && !checks.isEmpty) s!"Invalid prime data in {name}"
    for ((index, data), (checked, statement)) in definitions.zip checks do
      require (index == records.size && checked == index) s!"Prime record out of order in {name}"
      let statement ← before " := by" statement
      let proposition := (statement.drop (s!"theorem chunk{index} : ").length).toString
      records := records.push ⟨index, data, statement, proposition⟩
  require (records.size == 2814) "Missing pinned prime sieve chunks"
  return records

private def primeData (record : PrimeRecord) : IO String := do
  let fields := (words record.proposition).toArray
  let start ← element fields 6 "prime sieve start"
  let finish ← element fields 12 "prime sieve finish"
  require ((!start.isEmpty && start.toNat?.isSome) && finish.toNat?.isSome)
    s!"Invalid endpoint in prime sieve record {record.index}"
  return s!"/-- Prime counts and logarithm checkpoints from `{start}` through `{finish}`. -/\n" ++
    wrapSource record.data

private def packedPrimeProof (records : Array PrimeRecord) : String := Id.run do
  let mut conjunction := #[]
  let mut checks := #[]
  let mut projections := #[]
  let mut witnesses := #[]
  for (record, i) in records.zipIdx do
    let last := i + 1 == records.size
    let proposition := String.intercalate " " (words record.proposition)
    let separator := if last then " := by" else " ∧"
    let witness := s!"checked{i}"
    let projection := String.join (List.replicate i ".2") ++ (if last then "" else ".1")
    let claim := wrap ("(" ++ proposition ++ ")" ++ separator) "    " "      " 98
    conjunction := conjunction.push claim
    let checked := wrap (proposition ++ " := by") "      " "        " 98
    checks := checks.push (s!"  have {witness} :\n" ++ checked ++ "\n    decide +kernel")
    projections := projections.push (s!"theorem chunk{record.index} :\n" ++
      wrap (proposition ++ " :=") "    " "      " 98 ++ "\n  checkedRange" ++ projection)
    witnesses := witnesses.push witness
  return "private theorem checkedRange :\n" ++ String.intercalate "\n" conjunction.toList ++ "\n" ++
    String.intercalate "\n" checks.toList ++ "\n" ++
    wrap ("exact ⟨" ++ String.intercalate ", " witnesses.toList ++ "⟩") "  " "    " 98 ++ "\n\n" ++
    String.intercalate "\n\n" projections.toList

private def ordinaryPrimeProof (record : PrimeRecord) : String :=
  wrapSource (record.statement ++ " := by") ++ "\n  decide +kernel"

private def renderPrimeBatch (output : System.FilePath) (records : Array PrimeRecord)
    (batch : PrimeBatch) : IO (Nat × String) := do
  let records ← batch.indices.mapM (element records · "prime sieve record")
  let first ← element records 0 "first prime sieve record"
  let path := "Prelim.PsiSieveChunks." ++ batch.kind ++ padded 4 first.index
  let text ← records.mapM primeData
  let description := if batch.kind == "Batch" then "adjacent segments"
    else if batch.kind == "Range" then "segments" else "a segment"
  let proof := if batch.kind == "Batch" then
      String.intercalate "\n\n" text.toList ++ "\n\n" ++ packedPrimeProof records
    else
      String.intercalate "\n\n" ((text.zip records).map fun (data, record) =>
        data ++ "\n\n" ++ ordinaryPrimeProof record).toList
  emit output (path.replace "." "/") (render ["Prelim.PsiSieveChecker"]
    s!"/-!\n# Kernel replay of {description} of the prime-counting sieve\n-/"
    "TernaryGoldbach.Prelim.SieveTab" proof)
  return (first.index, path)

private def primeBatches (records : Nat) : IO (Array PrimeBatch) := do
  let ranges := (Array.range 30).map fun i =>
    ({ kind := "Range", indices := (Array.range 6).map (6 * i + ·) } : PrimeBatch)
  let packedIndices ← (words batchLayout).mapM batchIndices
  let batches := ranges ++ (packedIndices.toArray.map (⟨"Batch", ·⟩))
  let mut used : Std.HashMap Nat Unit := {}
  for batch in batches do
    let start ← element batch.indices 0 "batch start"
    for index in batch.indices do
      require (index < records && start / 120 == index / 120 && !used.contains index)
        s!"Overlapping or out-of-range prime batch index {index}"
      used := used.insert index ()
  let singles := ((Array.range records).filter (!used.contains ·)).map (⟨"From", #[·]⟩)
  return batches ++ singles

private def emitPrimeStages (checkout output : System.FilePath)
    (batchNames : Array (Nat × String)) : IO Unit := do
  let source ← readUpstream checkout "TernaryGoldbach/Prelim/PsiSieveMain.lean"
  let stages := declarations source "theorem stg"
  require (stages.size == 2814) "Missing pinned prime sieve stages"
  for (group, i) in (blocks 120 stages).zipIdx do
    let (first, _) ← element group 0 "stage start"
    let (last, _) ← element group (group.size - 1) "stage finish"
    let name := "Prelim/PsiSieveStages/Stage" ++ padded 2 i
    let chunks := ((batchNames.filter fun (n, _) => n / 120 == i).map Prod.snd).toList
    let libraries := if i == 0 then ["Prelim.PsiSieve"] ++ chunks ++ ["Prelim.SmallPsiTableMain"]
      else (if i == 7 then ["Prelim.PsiSieve3"] else []) ++ chunks ++
        (if i == 3 then ["Prelim.PsiSieve2"] else []) ++
        ["Prelim.PsiSieveStages.Stage" ++ padded 2 (i - 1)]
    let proofs := (group.map fun (_, proof) => wrapSource proof).toList
    let description := s!"/-! Sieve estimates for checkpoints {first} through {last}. -/"
    emit output name (render libraries description "TernaryGoldbach.Prelim.SieveTab" (String.intercalate "\n\n" proofs))

/-- Rebuild the prime sieve modules from all pinned prime records, applying
the current resource-budget layout and preserving the original range proofs. -/
def generatePrime (checkout output : System.FilePath) : IO Unit := do
  let records ← readPrimes checkout
  let batches ← primeBatches records.size
  let modules ← batches.mapM (renderPrimeBatch output records)
  emitPrimeStages checkout output (modules.qsort (fun a b => a.1 < b.1))

private def renderSmallPrimeChunk (output : System.FilePath) (index : Nat)
    (data proof bound : String) : IO String := do
  let proposition ← before " := by" proof
  let fields := (words proposition).toArray
  let start ← element fields 9 "small prime sieve start"
  let finish ← element fields 17 "small prime sieve finish"
  require (start.toNat?.isSome && finish.toNat?.isSome)
    s!"Invalid endpoint in small prime sieve record {index}"
  let path := "Prelim.SmallPsiChunks.Chunk" ++ padded 3 index
  let description := s!"/-! Certified checkpoint {index} in the small-prime table. -/"
  let documentation := s!"/-- Window lengths and logarithm checkpoints from `{start}`" ++
    s!" through `{finish}`. -/\n"
  let body := documentation ++ wrapSource (data ++ "\n\n" ++ proof ++ "\n\n" ++ bound)
  emit output (path.replace "." "/") (render ["Prelim.SmallPsiChecker"] description
    "TernaryGoldbach.Prelim.SmallTab" body)
  return path

private def renderSmallPrimeFile (checkout output : System.FilePath) (file start : Nat) : IO Nat := do
  let path := s!"Prelim/SmallPsiData{file}"
  let source ← readUpstream checkout ("TernaryGoldbach/" ++ path ++ ".lean")
  let definitions := declarations source "def gs"
  let checks := declarations source "theorem chunk"
  let bounds := declarations source "theorem sum"
  require (!checks.isEmpty && definitions.size == checks.size && checks.size == bounds.size)
    s!"Incomplete small prime data in {path}"
  let mut next := start
  let mut imports := #[]
  for ((i, definition), (j, proof), (k, bound)) in definitions.zip (checks.zip bounds) do
    require (i == next && j == i && k == i) s!"Small prime records out of order in {path}"
    imports := imports.push (← renderSmallPrimeChunk output i definition proof bound)
    next := next + 1
  emit output path (renderImports imports.toList)
  return next

/-- Rebuild the lower-range prime sieve from the pinned data and proof source. -/
def generateSmallPrime (checkout output : System.FilePath) : IO Unit := do
  let mut next := 0
  for file in [1:7] do
    next ← renderSmallPrimeFile checkout output file next
  require (next == 118) "Missing pinned small prime sieve chunks"
  let path := "Prelim/SmallPsiTableMain"
  let source ← readUpstream checkout ("TernaryGoldbach/" ++ path ++ ".lean")
  let imports := "Prelim.SmallPsiTable" ::
    (List.range 6).map fun i => s!"Prelim.SmallPsiData{i + 1}"
  let body := String.intercalate "\n\n" ((source.splitOn "\n\n").drop 1)
  match body.splitOn "-/\n\n" with
  | description :: rest@(_ :: _) =>
    emit output path (renderImports imports ++ "\n" ++ description ++
      "-/\n\n@[expose] public section\n\n" ++ wrapSource (String.intercalate "-/\n\n" rest))
  | _ => throw (IO.userError "Malformed pinned small prime stage assembly")

end TernaryGoldbach.CertificateGeneration
