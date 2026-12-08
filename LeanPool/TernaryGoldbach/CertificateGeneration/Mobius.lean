/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/
module

public import LeanPool.TernaryGoldbach.CertificateGeneration.Format

/-! # Regeneration of the Möbius sieve and small Möbius walk certificates -/

public section

namespace TernaryGoldbach.CertificateGeneration

private structure MobiusRecord where
  index : Nat
  windows : Array (Nat × Nat)
  start : Nat
  initial : Int
  finish : Nat
  final : Int

private def numbers (source : String) : Array Int :=
  ((String.ofList (source.toList.map fun c =>
    if c.isDigit || c == '-' then c else ' ')).splitOn " ").filterMap String.toInt? |>.toArray

private def parseMobiusRecord (index : Nat) (windowText checkText : String) : IO MobiusRecord := do
  let parts := windowText.splitOn ":="
  let windowNumbers := numbers (parts[1]?.getD "")
  let fields := numbers (← before "=" checkText)
  require (fields.size == 6 && fields[0]? == some (Int.ofNat index) &&
    fields[1]? == some (Int.ofNat index)) s!"Malformed Möbius endpoints for record {index}"
  require (!windowNumbers.isEmpty && windowNumbers.size % 2 == 0)
    s!"Malformed Möbius windows for record {index}"
  let windows ← (blocks 2 windowNumbers).mapM fun pair => do
    let width ← element pair 0 "window width"
    let threshold ← element pair 1 "window threshold"
    require (width > 0 && threshold ≥ 0) s!"Invalid Möbius window for record {index}"
    pure (width.toNat, threshold.toNat)
  let start ← element fields 2 "Möbius start"
  let initial ← element fields 3 "Möbius initial state"
  let finish ← element fields 4 "Möbius finish"
  let final ← element fields 5 "Möbius final state"
  require (start ≥ 0 && finish == start + Int.ofNat (windows.foldl (· + ·.1) 0))
    s!"Wrong total width for Möbius record {index}"
  return ⟨index, windows, start.toNat, initial, finish.toNat, final⟩

private def primesThrough (limit : Nat) : Array Nat := Id.run do
  let mut primes := #[]
  for n in [2:limit + 1] do
    if primes.all (fun p => p * p > n || n % p != 0) then
      primes := primes.push n
  return primes

/-- Sieve only the current range. After dividing each small prime once, every
squarefree index retains at most one prime factor. The sign bytes encode
`0`, `1`, and `-1` as `0`, `1`, and `255`. -/
private def mobiusSigns (primes : Array Nat) (start finish : Nat) : ByteArray := Id.run do
  let width := finish - start
  let mut sign := ByteArray.mk (Array.replicate width 1)
  let mut residual := (Array.range width).map fun index => (start + 1 + index).toUInt32
  for p in primes do
    if p * p > finish then break
    let prime := p.toUInt32
    let mut index := p - 1 - start % p
    while index < width do
      sign := sign.set! index (0 - sign[index]!)
      residual := residual.modify index (· / prime)
      index := index + p
    let square := p * p
    let mut squareIndex := square - 1 - start % square
    while squareIndex < width do
      sign := sign.set! squareIndex 0
      squareIndex := squareIndex + square
  for index in [:width] do
    if residual[index]! > 1 then sign := sign.set! index (0 - sign[index]!)
  return sign

private def intArgument (value : Int) : String :=
  if value < 0 then s!"({value})" else toString value

private def mobiusWindow (record part start finish : Nat) (initial final : Int)
    (windows : Array (Nat × Nat)) : String :=
  let name := s!"windows{record}Part{part}"
  let contents := String.intercalate ", " (windows.toList.map fun (w, t) => s!"({w}, {t})")
  let proof :=
    s!"theorem witness{record}Part{part} : walkM {name} {start} {intArgument initial}" ++
    s!" = some ({finish}, {final}) := by"
  s!"/-- Window widths and logarithmic thresholds from `{start}` to `{finish}`. -/\n" ++
  s!"def {name} : List (ℕ × ℕ) :=\n  [" ++
  ((wrap contents "  " "  " 96).drop 2).toString ++ "]" ++
  "\n\n" ++ wrapLine proof ++ "\n  decide +kernel"

private def mobiusParts (record : MobiusRecord) (signs : ByteArray) (windowsPerPart : Nat) :
    IO (Array String) := do
  let mut start := record.start
  let mut initial := record.initial
  let mut parts := #[]
  for windows in blocks windowsPerPart record.windows do
    let finish := start + windows.foldl (· + ·.1) 0
    let mut final := initial
    for index in [start - record.start:finish - record.start] do
      let sign := signs[index]!
      if sign == 1 then final := final + 1
      if sign == 255 then final := final - 1
    parts := parts.push (mobiusWindow record.index parts.size start finish initial final windows)
    start := finish
    initial := final
  require (start == record.finish && initial == record.final)
    s!"Möbius record {record.index} did not reproduce the pinned endpoint"
  return parts

private def renderMobiusRecord (output : System.FilePath) (record : MobiusRecord)
    (primes : Array Nat) (windowsPerPart : Nat) : IO (List String × String) := do
  let parts ← mobiusParts record (mobiusSigns primes record.start record.finish) windowsPerPart
  let mut imports := #[]
  for group in blocks 2 parts do
    let path := s!"Prelim.MuSieveChunks.Part{padded 3 record.index}At{padded 2 (2 * imports.size)}"
    let description := s!"/-! # Kernel checks for packed Möbius sieve record {record.index} -/"
    emit output (path.replace "." "/") (render ["Prelim.MuSieveChecker"] description
      "TernaryGoldbach.Prelim.MuSieve" (String.intercalate "\n\n" group.toList))
    imports := imports.push path
  let signature := s!"theorem chunk{record.index} : RangeCertificate {record.start}" ++
    s!" {intArgument record.initial} {record.finish} {intArgument record.final} :="
  let proof := (Array.range parts.size).toList.map fun part =>
    let term := s!"rangeCertificate_of_walk witness{record.index}Part{part}"
    if part + 1 == parts.size then "  " ++ term else s!"  RangeCertificate.append ({term}) <|"
  return (imports.toList, String.intercalate "\n" (wrapLine signature :: proof))

private def renderMobiusFile (checkout output : System.FilePath) (file windowsPerPart : Nat)
    (primes : Array Nat) (start : Nat) : IO Nat := do
  let name := s!"Prelim/MuSieveData{file}"
  let source ← readUpstream checkout ("TernaryGoldbach/" ++ name ++ ".lean")
  let windows := declarations source "def ws"
  let checks := declarations source "theorem chunk"
  require (windows.size == checks.size && !checks.isEmpty) s!"Missing Möbius records in {name}"
  let mut imports := ["Prelim.MuSieveAssembly"]
  let mut statements := #[]
  let mut next := start
  for ((i, text), (j, proof)) in windows.zip checks do
    require (i == j && i == next) s!"Möbius records out of order in {name}"
    let record ← parseMobiusRecord i text proof
    let (dependencies, declaration) ← renderMobiusRecord output record primes windowsPerPart
    imports := imports ++ dependencies
    statements := statements.push declaration
    next := next + 1
  emit output name (render imports "/-! # Assembled Möbius sieve checkpoints -/"
    "TernaryGoldbach.Prelim.MuSieve" (String.intercalate "\n\n" statements.toList))
  return next

/-- Recompute all intermediate Möbius checkpoints from the original windows
and emit both the kernel checks and the range assemblies. -/
def generateMobius (checkout output : System.FilePath) (windowsPerPart : Nat := 20) : IO Unit := do
  require (windowsPerPart > 0) "The Möbius block length must be positive"
  let primes := primesThrough 10000
  let initial := (mobiusSigns primes 0 2160534).data.foldl
    (fun (sum : Int) sign => sum + (if sign == 255 then -1 else Int.ofNat sign.toNat)) 0
  require (initial == -498) "The Möbius sieve did not reproduce its initial checkpoint"
  let mut next := 0
  for file in [1:32] do
    next ← renderMobiusFile checkout output file windowsPerPart primes next
  require (next == 124) "Missing pinned Möbius records"

private def smallMobiusDescription : String :=
  "/-!\n# Kernel replay of a segment of the Möbius-sum certificate\n-/"

private def renderSmallMobiusGroup (output : System.FilePath)
    (checks : Array (Nat × String)) (logChecks : Std.HashMap Nat String) : IO String := do
  let (first, _) ← element checks 0 "small Möbius checkpoint"
  let path := "Prelim.SmallMuChunks.From" ++ padded 4 first
  let entries := checks.toList.flatMap fun (i, proof) =>
    match logChecks[i]? with
    | none => [proof]
    | some logProof => [proof, logProof.replace " := by decide +kernel" " := by\n  decide +kernel"]
  emit output (path.replace "." "/") (render ["Prelim.SmallMuWalk"] smallMobiusDescription
    "TernaryGoldbach.Prelim.SmallMu" (String.intercalate "\n\n" (entries.map wrapSource)))
  return path

/-- Repartition the pinned small Möbius walk and keep each logarithm check
with the walk step that uses it. -/
def generateSmallMobius (checkout output : System.FilePath) (width : Nat := 6) : IO Unit := do
  require (width > 0) "The small Möbius group length must be positive"
  let mut count := 0
  for file in [1:12] do
    let name := s!"Prelim/SmallMuData{file}"
    let source ← readUpstream checkout ("TernaryGoldbach/" ++ name ++ ".lean")
    let checks := declarations source "theorem w"
    let logChecks := Std.HashMap.ofList (declarations source "theorem c").toList
    let assembly := declarations source "theorem u"
    require (!checks.isEmpty && assembly.size == checks.size) s!"Malformed small Möbius file {name}"
    let groups := if file == 1 then #[checks.extract 0 (width + 3)] ++
      blocks width (checks.extract (width + 3) checks.size) else blocks width checks
    let imports ← groups.mapM (renderSmallMobiusGroup output · logChecks)
    let description ← before "-/" (source.splitOn "/-!")[1]!
    let previous := if file == 1 then "Prelim.SmallMuWalk" else s!"Prelim.SmallMuData{file - 1}"
    emit output name (render (previous :: imports.toList) ("/-!" ++ description ++ "-/")
      "TernaryGoldbach.Prelim.SmallMu" (wrapSource (String.intercalate "\n\n"
        (assembly.map Prod.snd).toList)))
    count := count + checks.size
  require (count == 1081) "Missing pinned small Möbius checkpoints"

end TernaryGoldbach.CertificateGeneration
