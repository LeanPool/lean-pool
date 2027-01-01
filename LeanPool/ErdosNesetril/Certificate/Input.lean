/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import Init.Data.Rat

/-! Only the rational certificate inputs of Claim 3.5 belong here. The Lean
checker computes the pattern universe, identities, flag products, and objective. -/

@[expose] public section

namespace EN.Certificate

/-- The canonical serialization of a reduced pattern in the certificate. -/
structure PatternKey where
  /-- The number of active vertices of the serialized pattern. -/
  activeSize : Nat
  /-- The encoded adjacency of the active vertices. -/
  mask : Nat
  /-- The number of the first distinguished edge in canonical order. -/
  firstMark : Nat
  /-- The number of the second distinguished edge in canonical order. -/
  secondMark : Nat
  /-- The leaf counts in the active vertex order. -/
  leaves : Array Nat
  deriving BEq, ReflBEq, LawfulBEq, Hashable, Repr

/- Compare the mask and marks first. When they agree, compare the leaf
   lists from the front, avoiding array indexing for each position.
   All five fields are checked, including for arbitrary input records. -/
/-- Compare the active size, mask, marked edge numbers and leaf counts of two pattern keys. -/
def samePattern (a b : PatternKey) : Bool :=
  a.mask == b.mask && a.firstMark == b.firstMark &&
  a.secondMark == b.secondMark && a.activeSize == b.activeSize &&
  decide (a.leaves.toList = b.leaves.toList)

theorem samePattern_iff (a b : PatternKey) : samePattern a b = true ↔ a = b := by
  cases a
  cases b
  simp only [samePattern, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    Array.toList_inj, PatternKey.mk.injEq]
  simp only [and_assoc, and_comm]

def instDecidableEqPatternKey.decEq (a b : PatternKey) : Decidable (a = b) :=
  if h : samePattern a b = true then isTrue ((samePattern_iff a b).mp h)
  else isFalse (fun eq => h ((samePattern_iff a b).mpr eq))

instance instDecidableEqPatternKey : DecidableEq PatternKey :=
  instDecidableEqPatternKey.decEq

/-- A multiplier and the sparse degree row to which it applies. -/
structure WeightedRow where
  /-- The rational multiplier of the complete degree identity row. -/
  weight : Rat
  /-- The canonical keys with their signed integer coefficients in the row. -/
  terms : Array (PatternKey × Int)
  deriving Repr

/-- A flag as serialized in the certificate. Its root occupies the first
positions, and its mark is an index in the unordered pairs of all positions. -/
structure FlagKey where
  /-- The number of extension vertices of the rooted flag. -/
  extensionSize : Nat
  /-- The encoded adjacency on the root and extension vertices. -/
  mask : Nat
  /-- The bit mask of the active root and extension positions. -/
  active : Nat
  /-- The encoded pair number of the flag's distinguished edge. -/
  mark : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Hashable, Repr

/-- A common weight for a list of sparse integer vectors. -/
structure WeightedSquares where
  /-- The rational scaling of these integer-vector squares. -/
  weight : Rat
  /-- The sparse integer vectors, with coordinate indices and values. -/
  vectors : Array (Array (Nat × Int))
  deriving Repr

/-- A list of flags over a common type, with its rational square decomposition. -/
structure CertificateBlock where
  /-- The number of shared root vertices. -/
  rootSize : Nat
  /-- The ordered flag keys used as the matrix basis. -/
  flags : Array FlagKey
  /-- The weighted sums of vector squares for this flag block. -/
  squares : Array WeightedSquares
  deriving Repr

/-- The full input for the exact arithmetic check. -/
structure CertificateInput where
  /-- The three coefficients of the potential polynomial in increasing degree order. -/
  potential : Nat × Nat × Nat
  /-- The rational margin asserted for the residual inequality. -/
  slack : Rat
  /-- The weighted degree identity rows supplied with the certificate. -/
  identities : Array WeightedRow
  /-- The square and gluing blocks used in the certificate. -/
  blocks : Array CertificateBlock
  deriving Repr

end EN.Certificate

/- A compact wire format keeps certificate input declarations small enough
for Lean elaboration. Only input values are serialized by the converter. -/

namespace EN.Certificate

/-- Input chunks for one flag list and its weighted squares. -/
structure PackedBlock where
  /-- The number of root vertices for the encoded block. -/
  rootSize : Nat
  /-- The packed description of the flag basis. -/
  flags : String
  /-- The packed descriptions of the weighted vector squares. -/
  squares : Array String

/-- Decimal input chunks produced by the standalone converter. -/
structure PackedCertificate where
  /-- The three potential coefficients encoded with the certificate. -/
  potential : Nat × Nat × Nat
  /-- The rational residual bound carried by the certificate. -/
  slack : Rat
  /-- The packed degree identity rows. -/
  identities : Array String
  /-- The packed square and gluing blocks. -/
  blocks : Array PackedBlock

/-- State for reading a sequence of integer certificate fields, with explicit parse errors. -/
abbrev ReadInts := StateT (List Int) (Except String)

/-- Read the next signed integer field from the certificate. -/
def readInt : ReadInts Int := do
  match ← get with
  | [] => throw "certificate record ended early"
  | x :: xs =>
    set xs
    return x

/-- Read the next field as a natural number, rejecting negative input. -/
def readNat : ReadInts Nat := do
  let z ← readInt
  if z < 0 then throw "negative natural number in certificate record"
  return z.toNat

/-- Read an exact rational from its stored numerator and denominator. -/
def readRational : ReadInts Rat := do
  let num ← readInt
  let den ← readNat
  if den == 0 then throw "zero rational denominator in certificate record"
  return mkRat num den

/-- Read the declared number of entries using the supplied element parser. -/
def readArray (item : ReadInts α) : ReadInts (Array α) := do
  let n ← readNat
  let mut items := #[]
  for _ in [:n] do
    items := items.push (← item)
  return items

/-- Parse the integer fields of one serialized pattern key. -/
def readPattern : ReadInts PatternKey := do
  return ⟨← readNat, ← readNat, ← readNat, ← readNat, ← readArray readNat⟩

/-- Read a rational row weight and its list of pattern coefficients. -/
def readRow : ReadInts WeightedRow := do
  let weight ← readRational
  let terms ← readArray do return (← readPattern, ← readInt)
  return ⟨weight, terms⟩

/-- Read the finite mask, status and mark data of a rooted flag. -/
def readFlag : ReadInts FlagKey := do
  return ⟨← readNat, ← readNat, ← readNat, ← readNat⟩

/-- Read the weight and integer vectors of one square certificate. -/
def readSquare : ReadInts WeightedSquares := do
  let weight ← readRational
  let vector ← readArray do return (← readNat, ← readInt)
  return ⟨weight, #[vector]⟩

/-- Read the stream of certificate records using their integer tags. -/
def readRecords (read : ReadInts α) (chunks : Array String) : Except String (Array α) := do
  let mut records := #[]
  for chunk in chunks do
    for line in chunk.splitOn "\n" do
      if line.isEmpty then continue
      let tokens ← (line.splitOn " ").mapM fun field =>
        match field.toInt? with
        | some value => pure value
        | none => throw "invalid decimal field in certificate record"
      let (value, rest) ← read.run tokens
      if !rest.isEmpty then throw "extra fields in certificate record"
      records := records.push value
  return records

/-- Decode the exact certificate inputs. The independent checker regenerates
all tables from their definitions after decoding. -/
def PackedCertificate.decode (packed : PackedCertificate) : Except String CertificateInput := do
  let identities ← readRecords readRow packed.identities
  let blocks ← packed.blocks.mapM fun block => do
    let flags ← readRecords readFlag #[block.flags]
    let squares ← readRecords readSquare block.squares
    return ⟨block.rootSize, flags, squares⟩
  return ⟨packed.potential, packed.slack, identities, blocks⟩

end EN.Certificate
