/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import Init.Data.Vector.OfFn
public import LeanPool.ConservedThermalRegister.C200ProtectedTapeModel
public import LeanPool.ConservedThermalRegister.C200VenueModel
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! # Native implementation and readout model -/

@[expose] public section

/-! ## Binary code and metered wire frontend -/
namespace C200.P6.Public
open Finset
/-- Reads the indexed vector entry and charges for its position and the vector width. The finite
index makes the default argument redundant. -/
def read {A : Type u} (w : ℕ) (v : Vector A n) (i : Fin n) (_default : A) : A × ℕ :=
  (v.get i, (i.val + 1) * (w + 2) + n * (w + 2) + i.val + 1)
/-- Collects the stored values, adding their incoming fees and the list storage charge. -/
def store {A : Type u} (w : ℕ) (xs : List (A × ℕ)) : List A × ℕ :=
  (xs.map Prod.fst, (xs.map Prod.snd).sum + xs.length * (w + 2) + 1)
/-- Builds a fixed-length vector from indexed values and fees, charging for list storage and
vector assembly. -/
def assemble {A : Type u} (w n : ℕ) (f : Fin n → A × ℕ) : Vector A n × ℕ :=
  (Vector.ofFn (fun i => (f i).1), (store w (List.ofFn f)).2 + n * (w + 2) + n * (n + 1))
/-- Scalar operations supplied to the metered elimination and polynomial routines, with no
algebraic laws imposed. -/
structure Ops (A : Type u) where
  /-- The designated zero scalar. -/
  zero : A
  /-- The designated unit scalar. -/
  one : A
  /-- The addition operation used in sums. -/
  add : A → A → A
  /-- The subtraction operation used in elimination and monic division. -/
  sub : A → A → A
  /-- The multiplication operation used in dot products and polynomial arithmetic. -/
  mul : A → A → A
  /-- The division operation used for pivot ratios and back substitution. -/
  div : A → A → A
  /-- The Boolean pivot eligibility test for a scalar. -/
  nonzero : A → Bool
/-- A linear equation given by its fixed-length coefficient vector and right-hand side. -/
structure Equation (A : Type u) (n : Nat) where
  /-- The coefficients in variable order, with the leading variable first. -/
  coeff : Vector A n
  /-- The scalar on the right side of the equation. -/
  rhs : A
/-- Eliminates the leading coefficient of a row by subtracting its pivot multiple and records the
charge for the reduced row. -/
def reduceWords (w : Nat) (op : Ops A) (p r : Equation A (n + 1)) : Equation A n × Nat :=
  let rp := read w r.coeff 0 op.zero;
  let pp := read w p.coeff 0 op.zero
  let c := op.div rp.1 pp.1
  let out :=
    assemble w n fun i =>
      let x := read w r.coeff i.succ op.zero;
      let y := read w p.coeff i.succ op.zero
      (op.sub x.1 (op.mul c y.1), x.2 + y.2)
  (⟨out.1, op.sub r.rhs (op.mul c p.rhs)⟩, out.2 + rp.2 + pp.2 + 4 * (w + 2))
/-- Drops the leading coefficient without altering the right-hand side and records the charge. -/
def dropWords (w : Nat) (op : Ops A) (r : Equation A (n + 1)) : Equation A n × Nat :=
  let out := assemble w n fun i => read w r.coeff i.succ op.zero
  (⟨out.1, r.rhs⟩, out.2 + 2 * (w + 2))
/-- The storage width charged for a row with `n` coefficients and a right-hand side. -/
def rowWidth (w n : Nat) :=
  (n + 1) * (w + 2)
/-- Forms the coordinatewise products and folds them with the supplied addition, returning the dot
product and its charge. -/
def dotWords (w : Nat) (op : Ops A) (v x : Vector A n) : A × Nat :=
  let products :=
    assemble w n fun i =>
      let a := read w v i op.zero;
      let b := read w x i op.zero
      (op.mul a.1 b.1, a.2 + b.2)
  (products.1.toList.foldr op.add op.zero, products.2 + 2 * rowWidth w n)
/-- Reads and assembles the coefficient vector after its first entry. -/
def tailWords (w : Nat) (op : Ops A) (v : Vector A (n + 1)) : Vector A n × Nat :=
  assemble w n (fun i => read w v i.succ op.zero)
/-- Assembles a longer vector with the supplied scalar before the old entries. -/
def prependWords (w : Nat) (op : Ops A) (head : A) (v : Vector A n) :
    Vector A (n + 1) × Nat :=
  assemble w (n + 1) (Fin.cases (head, 0) fun i => read w v i op.zero)
/-- Reduces all rows by the selected pivot. If the search failed, it drops the first column in
each row. -/
def nextRows (w : Nat) (op : Ops A) (pivot : Option (Equation A (n + 1)))
    (rows : List (Equation A (n + 1))) : List (Equation A n) × Nat :=
  store (rowWidth w n)
    (rows.map fun r =>
      match pivot with
      | some p => reduceWords w op p r
      | none => dropWords w op r)
/-- Computes the leading variable by subtracting the tail dot product from the pivot right-hand
side and dividing by the leading coefficient. -/
def backWords (w : Nat) (op : Ops A) (p : Equation A (n + 1)) (x : Vector A n) : A × Nat :=
  let tail := tailWords w op p.coeff;
  let d := dotWords w op tail.1 x
  let lead := read w p.coeff 0 op.zero
  (op.div (op.sub p.rhs d.1) lead.1, tail.2 + d.2 + lead.2 + 4 * (w + 2))
/-- A result with separate memory charges and a count of scalar operations. -/
structure Paid (A : Type u) where
  /-- The computed value. -/
  data : A
  /-- The accumulated memory charge. -/
  memory : Nat
  /-- The accumulated scalar-operation count to be priced separately. -/
  scalar : Nat
/-- Scans rows for the first leading coefficient accepted by `op.nonzero`, recording the reads and
tests performed. -/
def pivotBoth (w : Nat) (op : Ops A) :
    List (Equation A (n + 1)) → Paid (Option (Equation A (n + 1)))
  | [] => ⟨none, 1, 0⟩
  | r :: rs =>
    let a := read w r.coeff 0 op.zero;
    let mem := a.2 + rowWidth w (n + 1) + 1
    if op.nonzero a.1 then ⟨some r, mem, 1⟩
    else
      let tail := pivotBoth w op rs
      ⟨tail.data, tail.memory + mem, tail.scalar + 1⟩
/-- Counts the affine scalar operations for a reduction and back-substitution step with a pivot.
The count is zero when no pivot is found. -/
def affineScalars {A : Type u} (n rows : Nat) : Option (Equation A (n + 1)) → Nat
  | none => 0
  | some _ => rows * (2 * (n + 1) + 1) + (2 * n + 2)
/-- Eliminates one column at a time and back-substitutes the selected pivots, assigning the
designated zero to columns without pivots. -/
def solveBoth (w : Nat) (op : Ops A) : {n : Nat} → List (Equation A n) → Paid (Vector A n)
  | 0, _ => ⟨#v[], 0, 0⟩
  | n + 1, rows =>
    let p := pivotBoth w op rows;
    let down := nextRows w op p.data rows
    let x := solveBoth w op down.1
    let lead :=
      match p.data with
      | none => (op.zero, 0)
      | some q => backWords w op q x.data
    let answer := prependWords w op lead.1 x.data
    ⟨answer.1, p.memory + down.2 + x.memory + lead.2 + answer.2,
      p.scalar + x.scalar + affineScalars n rows.length p.data⟩
/-- Removes the highest coefficient and subtracts the appropriate shifted multiple of the divisor
tail, recording the metered reads and assembly. -/
def lowerWords (w : Nat) (op : Ops A) {k t : Nat} (lead : A) (e : Vector A t)
    (v : Vector A ((k + 1) + t)) : Vector A (k + t) × Nat :=
  assemble w (k + t) fun i =>
    let a :=
      read w v ⟨i.val, i.isLt.trans_le (Nat.add_le_add_right (Nat.le_succ k) t)⟩ op.zero
    if h : k ≤ i.val then
      let b := read w e ⟨i.val - k, Nat.sub_lt_left_of_lt_add h i.isLt⟩ op.zero
      (op.sub a.1 (op.mul lead b.1), a.2 + b.2 + 2 * (k + t + 1))
    else (a.1, a.2 + 2 * (k + t + 1))
/-- Appends a supplied highest coefficient after the existing vector entries. -/
def appendWords (w : Nat) (op : Ops A) (x : Vector A n) (lead : A) : Vector A (n + 1) × Nat :=
  assemble w (n + 1) fun i => if h : i.val < n then read w x ⟨i.val, h⟩ op.zero else (lead, 0)
/-- Extracts the monic polynomial quotient by removing one leading term at a time. It returns the
quotient coefficients and the accumulated charge. -/
def quotientWords (w : Nat) (op : Ops A) {t : Nat} (e : Vector A t) :
    (k : Nat) → Vector A (k + t) → Vector A k × Nat
  | 0, _ => (#v[], 0)
  | k + 1, v =>
    let lead := read w v ⟨k + t, Nat.add_lt_add_right (Nat.lt_succ_self k) t⟩ op.zero
    let low := lowerWords w op lead.1 e v;
    let c := quotientWords w op e k low.1
    let ans := appendWords w op c.1 lead.1
    (ans.1, lead.2 + low.2 + c.2 + ans.2)
/-- Builds the first `n` powers of a scalar from exponent zero, returning the vector, the next
power and the charge. -/
def powerWords (w : Nat) (op : Ops A) (x : A) : (n : Nat) → Vector A n × A × Nat
  | 0 => (#v[], op.one, 0)
  | n + 1 =>
    let old := powerWords w op x n;
    let out := appendWords w op old.1 old.2.1
    (out.1, op.mul old.2.1 x, old.2.2 + out.2 + 3 * (w + 2))
/-- Builds the interpolation equation from the first `b` node powers and the first `t` negative
sample-scaled powers, with the sample-scaled degree-`t` power on the right. -/
def makeWords (w : Nat) (op : Ops A) (b t : Nat) (x y : A) : Equation A (b + t) × Nat :=
  let a := powerWords w op x b
  let e := powerWords w op x t;
  let coeff :=
    assemble w (b + t)
      (Fin.addCases (fun i => read w a.1 i op.zero)
        (fun j =>
          let c := read w e.1 j op.zero
          (op.sub op.zero (op.mul y c.1), c.2 + 3 * (w + 2))))
  (⟨coeff.1, op.mul y e.2.1⟩, a.2.2 + e.2.2 + coeff.2 + 3 * (w + 2))
/-- Assembles a degree-`k + t` numerator and degree-`t` monic locator equation for each
node/sample pair, including the input and row storage charges. -/
def makeAllWords (w k t : Nat) {n : Nat} (op : Ops A) (nodes samples : Vector A n) :
    List (Equation A ((k + t) + t)) × Nat :=
  let src :=
    List.ofFn fun i : Fin n =>
      let a := read w nodes i op.zero;
      let y := read w samples i op.zero
      let r := makeWords w op (k + t) t a.1 y.1
      (r.1, r.2 + a.2 + y.2)
  let z := store (rowWidth w ((k + t) + t)) src
  (z.1, z.2 + n * (n + 1))
/-- The scalar-operation count assigned to building the interpolation matrix. -/
def matrixScalars (k t n : Nat) : Nat :=
  n * (k + 4 * t + 1)
/-- The scalar-operation count assigned to extracting the quotient by a monic divisor. -/
def monicScalars (k t : Nat) : Nat :=
  2 * k * t
/-- Runs interpolation, splits the solution into numerator and locator coefficients, and extracts
the degree-bounded quotient with both charge totals. -/
def outerBoth (w : Nat) (op : Ops A) (k t : Nat) (nodes samples : Vector A n) :
    Paid (Vector A k) :=
  let rows := makeAllWords w k t op nodes samples;
  let a := solveBoth w op rows.1
  let e := assemble w t (fun j => read w a.data (j.natAdd (k + t)) op.zero)
  let v := assemble w (k + t) (fun i => read w a.data (i.castAdd t) op.zero)
  let ans := quotientWords w op e.1 k v.1
  ⟨ans.1, rows.2 + a.memory + e.2 + v.2 + ans.2 + 2 * rowWidth w n,
    matrixScalars k t n + a.scalar + monicScalars k t⟩
/-- Adds the setup and memory charges to the scalar count multiplied by the primitive-operation
allowance. -/
def paidRuntime (setup primitive : Nat) (r : Paid A) : Nat :=
  r.memory + setup + r.scalar * primitive
/-- The scalar allowance for checking up to `2 ^ w` candidates in a width-`w` inverse search. -/
def binaryInversePrice (w : Nat) : Nat :=
  2 ^ w * (10 * w * w + w + 1)
/-- The width-dependent scalar allowance covering the binary word operations, including exhaustive
inversion. -/
def binaryPrimitivePrice (w : Nat) : Nat :=
  w + 1 + binaryInversePrice w + 10 * w * w + w + 1
/-- A binary coefficient in `ZMod 2`. -/
abbrev Bit :=
  ZMod 2
/-- A fixed-width word of binary coefficients in increasing degree order. -/
abbrev Word (w : ℕ) :=
  Vector Bit w
/-- Reads a coefficient by natural index, returning zero beyond the word width. -/
def atBit {w : ℕ} (a : Word w) (j : ℕ) : Bit :=
  if h : j < w then a[j]'h else 0
/-- Adds two binary words coordinatewise. -/
def plus {w : ℕ} (a b : Word w) : Word w :=
  Vector.ofFn fun i => a.get i + b.get i
/-- Cancels the highest binary coefficient using the shifted monic modulus whose tail is `e`. -/
def lowerRow {k t : ℕ} (e : Word t) (v : Word ((k + 1) + t)) : Word (k + t) :=
  Vector.ofFn fun i =>
    let base := v.get ⟨i.val, i.isLt.trans_le (Nat.add_le_add_right (Nat.le_succ k) t)⟩
    let lead := v.get ⟨k + t, Nat.add_lt_add_right (Nat.lt_succ_self k) t⟩
    if h : k ≤ i.val then base - lead * e.get ⟨i.val - k, Nat.sub_lt_left_of_lt_add h i.isLt⟩
    else base
/-- Reduces a binary polynomial to width `w` using the monic modulus with tail `g`, charging
`2 * w` per canceled degree. -/
def remain {w : ℕ} (g : Word w) : (n : ℕ) → Word (n + w) → Word w × ℕ
  | 0, v => (v.cast (Nat.zero_add w), 0)
  | n + 1, v =>
    let (a, c) := remain g n (lowerRow g v);
    (a, c + 2 * w)
/-- Computes the wide coefficient convolution before reduction by a modulus. -/
def productWide {w : ℕ} (a b : Word w) : Word (w + w) :=
  Vector.ofFn fun n => ∑ i ∈ range (n.val + 1), atBit a i * atBit b (n.val - i)
/-- Multiplies two binary words by convolution and monic reduction, returning the result and both
charges. -/
def multiply {w : ℕ} (g a b : Word w) : Word w × ℕ :=
  let (r, c) := remain g w (productWide a b)
  (r, (∑ i ∈ range (w + w), 2 * (i + 1)) + c)
/-- Enumerates all binary words recursively, listing the words with the new last bit zero before
those with it one. -/
def alphabet : (w : ℕ) → List (Word w)
  | 0 => [#v[]]
  | w + 1 =>
    let a := alphabet w;
    a.map (fun x => x.push 0) ++ a.map (fun x => x.push 1)
/-- The all-zero word of the requested width. -/
def zeroWord (w : ℕ) : Word w :=
  Vector.replicate w 0
/-- The word with a one in position zero when that position exists. Width zero gives the empty
word. -/
def oneWord (w : ℕ) : Word w :=
  Vector.ofFn fun i => if i.val = 0 then 1 else 0
/-- Scans until the first successful test, charging each visited test and one unit per visited
element. -/
def scan {α : Type*} (test : α → Bool × ℕ) : List α → Option α × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let b := test x
    if b.1 then (some x, b.2 + 1)
    else
      let s := scan test xs;
      (s.1, b.2 + 1 + s.2)
/-- Tests equality of two width-`w` words with the declared width charge. -/
def same {w : ℕ} (a b : Word w) : Bool × ℕ :=
  (decide (a = b), w)
/-- Tests whether the reduced product of two words equals `oneWord` and charges both operations. -/
def productTest {w : ℕ} (g a b : Word w) : Bool × ℕ :=
  let p := multiply g a b;
  let e := same p.1 (oneWord w);
  (e.1, p.2 + e.2)
/-- Returns the first enumerated word that passes the inverse test, with the search fee. -/
def seekMeter {w : ℕ} (g a : Word w) :=
  scan (productTest g a) (alphabet w)
/-- Flags a nonzero word with no inverse candidate and bills the zero test and search. -/
def detectFailure {w : ℕ} (g a : Word w) : Bool × ℕ :=
  let z := same a (zeroWord w)
  if z.1 then (false, z.2 + 1)
  else
    let s := seekMeter g a;
    (!s.1.isSome, z.2 + 1 + s.2)
/-- Checks whether every enumerated nonzero word passes the inverse search for this modulus tail. -/
def checkMeter {w : ℕ} (g : Word w) : Bool × ℕ :=
  let s := scan (detectFailure g) (alphabet w)
  (!s.1.isSome, s.2 + 1)
/-- Searches in word order for the first modulus tail passing the exhaustive inverse test,
returning the result and setup charge. -/
def setupMeter (w : ℕ) :=
  scan checkMeter (alphabet w)
/-- Returns the found inverse of a nonzero word, or the zero word for zero input or an
unsuccessful search. The result includes the search charge when incurred. -/
def reciprocal {w : ℕ} (g a : Word w) : Word w × ℕ :=
  let b := same a (zeroWord w)
  if b.1 then (zeroWord w, b.2 + 1)
  else
    let s := seekMeter g a;
    (s.1.getD (zeroWord w), b.2 + 1 + s.2)
/-- Negates a binary word coefficientwise in `ZMod 2`. -/
def negate {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun i => -a.get i
/-- Instantiates the generic scalar operations using binary word arithmetic modulo the chosen
monic polynomial, with the reciprocal search's zero fallback. -/
def wordOps {w : ℕ} (g : Word w) : Ops (Word w)
    where
  zero := zeroWord w
  one := oneWord w
  add := plus
  sub := fun a b => plus a (negate b)
  mul := fun a b => (multiply g a b).1
  div := fun a b => (multiply g a (reciprocal g b).1).1
  nonzero := fun a => decide (a ≠ zeroWord w)
/-- Searches for a modulus, uses the zero tail if the search fails, and runs the metered outer
readout with scalar operations priced at the width-dependent allowance. -/
def fusedOuterReadout {w n : ℕ} (k t : ℕ) (nodes samples : Vector (Word w) n) :
    Vector (Word w) k × ℕ :=
  let setup := setupMeter w;
  let modulus := setup.1.getD (zeroWord w)
  let result := outerBoth w (wordOps modulus) k t nodes samples
  (result.data, paidRuntime setup.2 (binaryPrimitivePrice w) result)
end C200.P6.Public
namespace C200.P6.Public.Routing
open Finset
/-- The cyclic group of width-`d` residues. -/
abbrev Cyclic (d : ℕ) :=
  ZMod (2 ^ d)
/-- A tuple of `k + 1` reports in the width-`d` cyclic group. -/
abbrev Reports (d k : ℕ) :=
  Fin (k + 1) → Cyclic d
/-- Returns the low `d` bits of a natural number in least-significant-first order. -/
def bitsOf : ℕ → ℕ → List Bool
  | 0, _ => []
  | d + 1, n => decide (n % 2 = 1) :: bitsOf d (n / 2)
/-- Interprets a least-significant-first list of bits as a natural number. -/
def value : List Bool → ℕ
  | [] => 0
  | a :: as => a.toNat + 2 * value as
/-- Truncates to width `w` and pads a short list with high zero bits. -/
def clip (w : ℕ) (xs : List Bool) : List Bool :=
  xs.take w ++ List.replicate (w - (xs.take w).length) false
/-- Adds two binary words and an incoming carry, producing one more bit than the longer input and
charging for that input width. -/
def add (a b : List Bool) (carry : Bool) : List Bool × ℕ :=
  let width := max a.length b.length
  (bitsOf (width + 1) (value a + value b + carry.toNat), 6 * width)
/-- Shifts a least-significant-first word left by `j` and adjusts the result to width `w`. -/
def shift (w j : ℕ) (xs : List Bool) : List Bool :=
  clip w (List.replicate j false ++ xs)
/-- Adds two words and clips the result to width `w`, with the addition and clipping charges. -/
def plusMod (w : ℕ) (xs ys : List Bool) : List Bool × ℕ :=
  let r := add xs ys false
  (clip w r.1, r.2 + 2 * w + 1)
/-- Adds the first word, the bitwise complement of the second word as supplied, and one, then
clips the result to width `w`. -/
def minusMod (w : ℕ) (xs ys : List Bool) : List Bool × ℕ :=
  let r := add xs (ys.map not) true
  (clip w r.1, r.2 + 3 * w + 1)
/-- Builds consecutive weights for the recurrence with initial pair `(0, 1)` and next weight equal
to the current weight minus four times the previous weight, modulo the chosen width. -/
def weights (w : ℕ) : ℕ → (List Bool × List Bool) × ℕ
  | 0 => ((clip w [], clip w [true]), 4 * w + 2)
  | j + 1 =>
    let a := weights w j;
    let b := minusMod w a.1.2 (shift w 2 a.1.1)
    ((a.1.2, b.1), a.2 + b.2 + 2 * w + 4)
/-- Packs bits recursively by doubling the previous residue and adding the depth weight when the
new last bit is set. -/
def pack (w : ℕ) : (d : ℕ) → (Fin d → Bool) → List Bool × ℕ
  | 0, _ => (clip w [], 2 * w + 1)
  | n + 1, bits =>
    let old := pack w n (fun i => bits i.castSucc)
    let a := weights w n;
    let x := shift w 1 old.1
    let r := if bits (Fin.last n) then plusMod w x a.1.2 else (x, 0)
    (r.1, old.2 + a.2 + r.2 + 2 * w + 4)
/-- Recovers the last bit from parity, subtracts its weight if set, and recurses after dropping
the low bit. The input is clipped to the current width at each step. -/
def invert : (d : ℕ) → List Bool → Vector Bool d × ℕ
  | 0, _ => (#v[], 0)
  | n + 1, bits =>
    let y := clip (n + 1) bits;
    let deep := y.headD false
    let a := weights (n + 1) n
    let r := if deep then minusMod (n + 1) y a.1.2 else (y, 0)
    let head := invert n r.1.tail
    (head.1.push deep, head.2 + a.2 + r.2 + 3 * (n + 1) + 3)
/-- Applies the inverse routing map to each raw report at width `d` and sums their charges. -/
def openExports (d : ℕ) {k : ℕ} (raw : Fin (k + 1) → List Bool) :
    Vector (Vector Bool d) (k + 1) × ℕ :=
  let rows := Vector.ofFn fun j : Fin (k + 1) => invert d (raw j)
  (rows.map Prod.fst, ∑ j : Fin (k + 1), (rows.get j).2)
/-- Repacks the shared length-`L` window beginning at `a` in every opened report, with the sum of
the packing fees. -/
def window {d k : ℕ} (ys : Vector (Vector Bool d) (k + 1)) (a L : ℕ) (fit : a + L ≤ d) :
    Reports L k × ℕ :=
  let rows :=
    Vector.ofFn fun j : Fin (k + 1) =>
      pack L L
        (fun i => (ys.get j).get ⟨a + i.val, (Nat.add_lt_add_left i.isLt a).trans_le fit⟩)
  (fun j => (value (rows.get j).1 : Cyclic L), ∑ j : Fin (k + 1), (rows.get j).2)
/-- Routes each center to a bit block, concatenates the blocks and appends `b` zero bits. -/
def place (b : ℕ) {n L : ℕ} (centers : Fin n → Cyclic L) : (Fin (n * L + b) → Bool) × ℕ :=
  let blocks := Vector.ofFn fun i : Fin n => invert L (bitsOf L (centers i).val)
  let head := fun p : Fin (n * L) =>
    let ij := finProdFinEquiv.symm p
    (blocks.get ij.1).1.get ij.2
  (Fin.append head (fun _ => false), (∑ i : Fin n, (blocks.get i).2) + n * (2 * L + 1) + b)
/-- The number of possible report tuples over the width-`L` alphabet. -/
def reportSize (L k : ℕ) :=
  (2 ^ L) ^ (k + 1)
/-- The finite tables used in the hard-decision readout. -/
structure ReadTable (L k m : ℕ) where
  /-- The carry tuples tested when matching a report against a candidate center. -/
  carry : List (Reports L k)
  /-- The Boolean fiber lookup indexed by report address. -/
  fibers : Vector Bool (reportSize L k)
  /-- The ordered list of candidate centers. -/
  centers : Vector (Cyclic L) (2 * m)
/-- Compares the numeric word values, using `tie` as the result on equality, and charges by the
longer list length. -/
def compareWords (a b : List Bool) (tie : Bool) : Bool × ℕ :=
  (decide (value a < value b ∨ (value a = value b ∧ tie = true)), 6 * max a.length b.length)
/-- Extends a list with high zeros to at least width `w`. -/
def padRight (w : ℕ) (a : List Bool) : List Bool :=
  a ++ List.replicate (w - a.length) false
/-- Returns the empty word when the first value is at most the second. Otherwise it complements
the width-padded subtrahend, adds with carry and takes the first `w` bits. -/
def clampTape (w : ℕ) (a b : List Bool) : List Bool × ℕ :=
  let c := compareWords a b true
  if c.1 then ([], c.2 + 2 * (w + 1))
  else
    let t := add a ((padRight w b).map (!·)) true
    (t.1.take w, c.2 + t.2 + 4 * (w + 1))
/-- Takes the numeric address modulo the size of a width-`h` address space. -/
def romAddress (h : ℕ) (address : List Bool) : Fin (2 ^ h) :=
  ⟨value address % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩
/-- The declared gate charge for a one-bit ROM with a width-`h` address. -/
def romFee (h : ℕ) :=
  4 * (2 ^ h - 1)
/-- Reads the indexed ROM bit at the reduced address and returns the declared ROM charge. -/
def wireRead (h : ℕ) (table : Fin (2 ^ h) → Bool) (address : List Bool) : Bool × ℕ :=
  (table (romAddress h address), romFee h)
/-- Concatenates the word limbs in increasing index order. -/
def limbs : (n : ℕ) → (Fin n → List Bool) → List Bool
  | 0, _ => []
  | n + 1, f => f 0 ++ limbs n (fun i => f i.succ)
/-- Subtracts the carry component and center from each report component modulo the block width,
then reads the fiber bit at the combined address. -/
def flagW {L k : ℕ} (tab : Vector Bool (reportSize L k)) (v h : Reports L k) (x : Cyclic L) :
    Bool × ℕ :=
  let rw := bitsOf L x.val
  let q :=
    Vector.ofFn fun i : Fin (k + 1) =>
      let a := minusMod L (bitsOf L (v i).val) (bitsOf L (h i).val)
      let b := minusMod L a.1 rw
      (b.1, a.2 + b.2 + 5 * L + 1)
  let address := limbs (k + 1) (fun i => (q.get i).1)
  let sizeEq : 2 ^ ((k + 1) * L) = reportSize L k :=
    (congrArg (fun m => (2 : ℕ) ^ m) (Nat.mul_comm (k + 1) L)).trans
      (pow_mul (2 : ℕ) L (k + 1))
  let cells := fun i : Fin (2 ^ ((k + 1) * L)) => tab.get (Fin.cast sizeEq i)
  let go := wireRead ((k + 1) * L) cells address
  (go.1, go.2 + ∑ i : Fin (k + 1), (q.get i).2)
/-- Reads a word through `H` one-bit ROM lookups, treating missing stored bits as zero. -/
def wideROM (a H : ℕ) (t : Fin (2 ^ a) → List Bool) (address : List Bool) : List Bool × ℕ :=
  let out :=
    Vector.ofFn fun j : Fin H => wireRead a (fun i => (t i)[j.val]?.getD false) address
  (List.ofFn fun j : Fin H => (out.get j).1, ∑ j : Fin H, (out.get j).2)
/-- The width-`L` bit representation of a cyclic residue. -/
def inWord {L : ℕ} (g : Cyclic L) :=
  bitsOf L g.val
/-- A word paired with the natural-number fee incurred to produce it. -/
structure EndpointWord where
  /-- The resulting least-significant-first word. -/
  bits : List Bool
  /-- The fee for producing the word. -/
  pay : ℕ
/-- Combines the results of all tests by disjunction, charging each test and combination. -/
def anyWire {X : Type*} (p : X → Bool × ℕ) : List X → Bool × ℕ
  | [] => (false, 0)
  | x :: xs =>
    let r := anyWire p xs;
    let z := p x;
    (z.1 || r.1, z.2 + r.2 + 1)
/-- Tests a candidate center against the fiber table for every supplied carry tuple and combines
the flags. -/
def candidateWire {L k : ℕ} (b : Vector Bool (reportSize L k)) (hs : List (Reports L k))
    (v : Reports L k) (c : Cyclic L) : Bool × ℕ :=
  anyWire (fun h => flagW b v h c) hs
/-- Returns the first entry accepted by a charged test, or `none` if the list is exhausted. -/
def firstWire {X : Type*} (p : X → Bool × ℕ) : List X → Option X × ℕ
  | [] => (none, 0)
  | x :: xs =>
    let z := p x;
    if z.1 then (some x, z.2 + 1)
    else
      let r := firstWire p xs;
      (r.1, z.2 + 1 + r.2)
/-- Finds the first center index whose carry-adjusted reports pass the fiber test, with the scan
charge. -/
def hardWire {L k m : ℕ} (t : ReadTable L k m) (v : Reports L k) :=
  firstWire (fun i : Fin (2 * m) => candidateWire t.fibers t.carry v (t.centers.get i))
    (List.finRange (2 * m))
/-- Compares two lists bit by bit, distinguishing unequal lengths and charging until one list
ends. -/
def eqBits : List Bool → List Bool → Bool × ℕ
  | [], [] => (true, 1)
  | [], _ :: _ | _ :: _, [] => (false, 1)
  | a :: as, b :: bs =>
    let r := eqBits as bs;
    (a == b && r.1, r.2 + 3)
/-- Counts flagged entries before the first entry satisfying both the flag and the supplied check,
taking at most `h` bits at each addition. If nothing matches, it continues to the end of the
list. -/
def rank {V : Type} (h : ℕ) (flag : V → Bool) (check : V → Bool × ℕ) : List V → EndpointWord
  | [] => ⟨[], 1⟩
  | i :: is =>
    let ck := check i
    if flag i && ck.1 then ⟨[], ck.2 + 3⟩
    else
      let r := rank h flag check is
      let a := add [flag i] r.bits false
      ⟨a.1.take h, ck.2 + r.pay + a.2 + 2 * h + 3⟩
/-- Selects the label at the supplied zero-based rank among flagged entries, with the given
fallback for an exhausted scan. -/
def select {V : Type} (h t : ℕ) (flag : V → Bool) (label : V → List Bool)
    (fallback : List Bool) : List V → List Bool → EndpointWord
  | [], _ => ⟨fallback, t + 1⟩
  | a :: as, k =>
    if flag a then
      let eq := compareWords k [] true
      if eq.1 then ⟨label a, eq.2 + t + 3⟩
      else
        let d := clampTape h k [true]
        let r := select h t flag label fallback as d.1
        ⟨r.bits, eq.2 + d.2 + r.pay + 2 * h + t + 4⟩
    else
      let r := select h t flag label fallback as k;
      ⟨r.bits, r.pay + 2⟩
/-- Converts binary coefficients to Boolean bits by testing equality to one. -/
def fieldBits {w : ℕ} (a : Word w) : List Bool :=
  a.toList.map (fun x => decide (x = 1))
/-- Encodes a center index as a width-`w + 2` address word. -/
def idBits {w : ℕ} (i : Fin (2 * 2 ^ w)) : List Bool :=
  bitsOf (w + 2) i.val
/-- Finds the rank of a raw field word in the enumerated alphabet. -/
def rawRank {w : ℕ} (a : Word w) : EndpointWord :=
  rank (w + 2) (fun _ => true) (fun v => eqBits (fieldBits v) (fieldBits a)) (alphabet w)
/-- Routes a word to the center address obtained by selecting its raw rank among retained centers.
A failed selection returns the empty address. -/
def writeMap {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (a : Word w) : EndpointWord :=
  let r := rawRank a
  let k := select (w + 2) (w + 2) keep.get idBits [] (List.finRange (2 * 2 ^ w)) r.bits
  ⟨k.bits, r.pay + k.pay⟩
/-- Counts retained centers before the matching index, then selects the field word at that rank.
The field selection falls back to zero. -/
def readMap {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (i : Fin (2 * 2 ^ w)) : EndpointWord :=
  let r :=
    rank (w + 2) keep.get (fun a => eqBits (idBits a) (idBits i)) (List.finRange (2 * 2 ^ w))
  let y :=
    select (w + 2) w (fun _ => true) fieldBits (fieldBits (zeroWord w)) (alphabet w) r.bits
  ⟨y.bits, r.pay + y.pay⟩
/-- Builds the Boolean labels of all binary words in alphabet order, accumulating the list
construction charge. -/
def wordLabels : (w : ℕ) → List (List Bool) × ℕ
  | 0 => ([[]], 1)
  | w + 1 =>
    let r := wordLabels w
    let a := r.1.map (fun xs => xs ++ [false]);
    let b := r.1.map (fun xs => xs ++ [true])
    (a ++ b, r.2 + r.1.length * (4 * (w + 1) + 4) + 1)
/-- Selects a node label in alphabet order using the width-`w + 2` encoding of the index, with the
zero word as fallback. -/
def nodeMap {n : ℕ} (w : ℕ) (j : Fin n) : EndpointWord :=
  select (w + 2) w (fun _ => true) fieldBits (fieldBits (zeroWord w)) (alphabet w)
    (bitsOf (w + 2) j.val)
/-- Converts a list of bits to a fixed-width binary word by ignoring extra bits and filling
missing positions with zeros. -/
def fromBits (w : ℕ) (x : List Bool) : Word w :=
  Vector.ofFn fun i : Fin w => if x[i.val]?.getD false then 1 else 0
/-- Returns the metered node label as a field word, including the conversion charge. -/
def nodeOut {n : ℕ} (w : ℕ) (i : Fin n) : Word w × ℕ :=
  let a := nodeMap w i;
  (fromBits w a.bits, a.pay + w)
/-- Uses the write address for a word to read its center from the wide ROM, with the total routing
and lookup charge. -/
def centerRead {k L w : ℕ} (tab : ReadTable L k (2 ^ w)) (keep : Vector Bool (2 * 2 ^ w))
    (a : Word w) : Cyclic L × ℕ :=
  let q := writeMap keep a
  let g := fun i : Fin (2 ^ (w + 1)) =>
    inWord (tab.centers.get (Fin.cast ((Nat.pow_succ 2 w).trans (Nat.mul_comm _ _)) i))
  let s := wideROM (w + 1) L g q.bits
  ((value s.1 : Cyclic L), q.pay + s.2 + L)
/-- Converts a center index to its decoded field word and adds the bit conversion charge. -/
def decOut {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) (i : Fin (2 * 2 ^ w)) : Word w × ℕ :=
  let y := readMap keep i;
  (fromBits w y.bits, y.pay + w)
/-- Decodes the selected center, returning an all-zero word with its width charge when the hard
decision found no center. -/
def hardSymbol {w : ℕ} (keep : Vector Bool (2 * 2 ^ w)) :
    Option (Fin (2 * 2 ^ w)) → Word w × ℕ
  | none => (zeroWord w, w)
  | some i => decOut keep i
theorem blockFits {n : ℕ} (L b : ℕ) (i : Fin n) : L * i.val + L ≤ n * L + b :=
  calc
    L*i.val+L = L*(i.val+1) := (Nat.mul_succ L i.val).symm
    _ ≤ L*n := Nat.mul_le_mul_left L i.isLt
    _ = n*L := Nat.mul_comm L n
    _ ≤ n*L+b := Nat.le_add_right (n*L) b
/-- Opens the raw reports, makes a hard decision in each block, and runs fused outer readout on
the resulting node and symbol words with their declared charges. -/
def readReports {L k w n m b : ℕ} (tab : ReadTable L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (z : ℕ) (raw : Fin (k + 1) → List Bool) :
    Vector (Word w) m × ℕ :=
  let nodes := Vector.ofFn (nodeOut (n := n) w)
  let opened := openExports (n * L + b) raw
  let block := fun i : Fin n => window opened.1 (L * i.val) L (blockFits L b i)
  let hit := fun i : Fin n => hardWire tab (block i).1
  let words := Vector.ofFn fun i : Fin n => hardSymbol keep (hit i).1
  let decoded := fusedOuterReadout m z (nodes.map Prod.fst) (words.map Prod.fst)
  (decoded.1,
    opened.2 + (∑ i : Fin n, ((block i).2 + (hit i).2)) + decoded.2 +
      ∑ i : Fin n, ((nodes.get i).2 + (words.get i).2))
/-- Evaluates the coefficient list by Horner's rule with binary word multiplication reduced by
`g`, counting two scalar operations per coefficient. -/
def horner {w : ℕ} (g : Word w) : (m : ℕ) → (Fin m → Word w) → Word w → Word w × ℕ
  | 0, _, _ => (zeroWord w, 0)
  | m + 1, a, x =>
    let r := horner g m (fun i => a i.succ) x
    (Public.plus (a 0) (Public.multiply g x r.1).1, r.2 + 2)
/-- Chooses the modulus and nodes, evaluates the message, reads the corresponding centers and
places their routed bits, including setup, routing and scalar allowances. -/
def writeCommand {L k w n m b : ℕ} (tab : ReadTable L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (msg : Fin m → Word w) : (Fin (n * L + b) → Bool) × ℕ :=
  let setup := setupMeter w;
  let modulus := setup.1.getD (zeroWord w)
  let nodes := Vector.ofFn (nodeOut (n := n) w)
  let ev := Vector.ofFn fun i : Fin n => horner modulus m msg (nodes.get i).1
  let centers := Vector.ofFn fun i : Fin n => centerRead tab keep (ev.get i).1
  let out := place b (fun i : Fin n => (centers.get i).1)
  (out.1,
    out.2 + (∑ i : Fin n, (ev.get i).2) * binaryPrimitivePrice w + setup.2 +
      ∑ i : Fin n, ((nodes.get i).2 + (centers.get i).2))
/-! ## Charged fixed-word division -/
/-- Returns the fixed-width quotient and remainder of the two numeric words with the declared
division charge. A zero denominator gives the all-ones quotient and the width-clipped natural
remainder. -/
def divide (b a : List Bool) : List Bool × List Bool × Nat :=
  let denominator := value b
  let numerator := value a
  let q :=
    if denominator = 0 then List.replicate a.length true
    else bitsOf a.length (numerator / denominator)
  let r := bitsOf b.length (numerator % denominator)
  (q, r, b.length + (a.length + q.count true) * (8 * b.length + 10))
end C200.P6.Public.Routing
/-! ## Paid scalar helpers -/
namespace C200.P6.Denotation
/-- The routing conversion from a natural number to low-order bits, as used in the charged scalar
helpers. -/
abbrev bits :=
  C200.P6.Public.Routing.bitsOf
/-- The routing interpretation of a least-significant-first bit word as a natural number. -/
abbrev value :=
  C200.P6.Public.Routing.value
/-- The one-bit ROM gate charge used in the convolution table. -/
abbrev romFee :=
  C200.P6.Public.Routing.romFee
/-! ## Executed convolution table -/
/-- A convolution site, represented as zero or a positive or negative index offset by one. -/
abbrev DPSite (b : ℕ) :=
  Option (Fin b × Bool)
/-- The number of report states in a convolution bank. -/
abbrev DPSize (L k : ℕ) :=
  (2 ^ L) ^ (k + 1)
/-- Interprets a convolution site as zero or the signed integer `i + 1`. -/
def dpDigit : DPSite b → ℤ
  | none => 0
  | some (i, positive) => if positive then (i.val : ℤ) + 1 else -((i.val : ℤ) + 1)
/-- Lists the convolution sites in order: zero, positive sites, then negative sites. -/
def dpSites (b : ℕ) : List (DPSite b) :=
  none :: (List.ofFn (fun i => some (i, true)) ++ List.ofFn (fun i => some (i, false)))
/-- Tracks the intermediate width and the declared charge of shift-and-add multiplication from the
multiplier bits and the other operand's width. -/
def productMeter (a : List Bool) (width : ℕ) : ℕ × ℕ :=
  a.foldr
    (fun bit state =>
      let sumWidth := max width (state.1 + 1)
      if bit then (sumWidth + 1, state.2 + 6 * sumWidth + 1) else (state.1 + 1, state.2 + 1))
    (0, 0)
/-- Computes a product plus an accumulated value, keeping the low bits up to the width cap `H` and
recording the multiply and add charges. -/
def cappedAccumulate (H : ℕ) (a b s : List Bool) : List Bool × ℕ :=
  let prod := productMeter a b.length
  let width := max prod.1 s.length
  (bits (min H (width + 1)) (value a * value b + value s), prod.2 + 6 * width + H + 1)
/-- The routing recurrence's depth-`i` weight multiplied by its remaining power of two, as a
width-`L` cyclic residue. -/
def dpWeight (L : ℕ) (i : ℕ) : ZMod (2 ^ L) :=
  2 ^ (L - (i + 1)) *
    ((fun (s : ZMod (2 ^ L) × ZMod (2 ^ L)) => (s.2, s.2 - 4 * s.1))^[i] (0, 1)).2
/-- Reads a predecessor bank entry after adjusting each report digit for the blank and read
positions, capping the fetched word at width `H`. Its fee includes address arithmetic and ROM
access. -/
def dpFetch (L H i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R) (j : Fin R)
    (x : DPSite b) (bank : Vector (List Bool) (DPSize L k)) (s : Fin (DPSize L k)) :
    List Bool × ℕ :=
  let weight := dpWeight L i;
  let move := weight * (dpDigit x : ZMod (2 ^ L))
  let address :=
    ∑ r : Fin (k + 1),
      (((s.val / (2 ^ L) ^ r.val % 2 ^ L : ℕ) : ZMod (2 ^ L)) -
              (if j = blank then move else 0) +
            (if j = read r then move else 0)).val *
        (2 ^ L) ^ r.val
  let accessWidth := (k + 1) * L
  let siteFee := if dpDigit x < 0 then 13 * L + 3 else 2 * L + 1
  let weightFee := 6 * L + 3 + i * (11 * L + 5) + (L - (i + 1));
  let mulFee := (productMeter (bits L weight.val) L).2 + 2 * L + 1
  (bank[address % DPSize L k]'(Nat.mod_lt _ (Nat.pow_pos (Nat.two_pow_pos L))) |>.take H,
    weightFee + siteFee + mulFee + 2 * L + 1 + 2 * (k + 1) * (9 * L + 1) + 4 * accessWidth +
            1 +
          H * (2 * romFee accessWidth + 2) +
        3 * H +
      1)
/-- Updates every report state by accumulating over the signed sites with capped product sums, and
totals the transition charges. -/
def paidConvolution (L H i : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R) (j : Fin R)
    (a : DPSite b → List Bool) (bank : Vector (List Bool) (DPSize L k)) :
    Vector (List Bool) (DPSize L k) × ℕ :=
  let cells :=
    Vector.ofFn fun s =>
      let fetch := fun x : DPSite b => dpFetch L H i blank read j x bank s
      (dpSites b).foldr
        (fun x rest =>
          let z := fetch x;
          let v := cappedAccumulate H (a x) z.1 rest.1
          (v.1, rest.2 + v.2 + z.2 + 2 * H + 1))
        ([], H + 1)
  (cells.map Prod.fst, ∑ s : Fin (DPSize L k), (cells.get s).2)
/-- Starts the convolution bank at the zero report state and folds the charged updates over every
step and source row. -/
def executeDP (L H : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (row : Fin R → DPSite b → List Bool) (steps : ℕ) : Vector (List Bool) (DPSize L k) × ℕ :=
  let start :=
    (Vector.ofFn (fun s : Fin (DPSize L k) => if s.val = 0 then [true] else []),
      DPSize L k * (2 * ((k + 1) * L) + H + 1))
  (List.range steps).foldl
    (fun state i =>
      (List.finRange R).foldl
        (fun prior j =>
          let step := paidConvolution L H i blank read j (row j) prior.1
          (step.1, prior.2 + step.2))
        state)
    start
/-- Runs the routed convolution with the same source row for every input position, choosing the
word-width cap from the dimensions and charging for the padded source tables. -/
def sourceDP (L : ℕ) (blank : Fin R) (read : Fin (k + 1) → Fin R)
    (row : DPSite b → List Bool) : Vector (List Bool) (DPSize L k) × ℕ :=
  let H := b + L * (R * b) + 1
  let q :=
    executeDP L H blank read
      (fun _ x => (row x).take H ++ List.replicate (H - ((row x).take H).length) false) L
  (q.1, R * ((2 * b + 1) * (2 * H + 1)) + q.2)
end C200.P6.Denotation
/-! ## Executed Gaussian row core -/
namespace C200.P6.Public.Gaussian
open Routing (EndpointWord add bitsOf clampTape compareWords divide value)
/-- The width and multiplication charge assigned by the shift-and-add profile to a Boolean
multiplier and an operand of width `w`. -/
abbrev productLayout (w : Nat) (a : List Bool) :=
  Denotation.productMeter a w
/-- Returns the low product bits at the width selected by the multiplication profile, together
with its charge. -/
def product (a b : List Bool) : List Bool × Nat :=
  let (w, c) := productLayout b.length a
  (bitsOf w (value a * value b), c)
/-- Forms the clamped difference of the positive and negative Taylor words and divides at
fixed-point precision `g`. The upper branch caps the difference word at the denominator before
dividing and rounds a nonzero remainder up. -/
def project (w g : Nat) (up : Bool) (p m d : List Bool) : EndpointWord :=
  let (u, c) := clampTape w p m
  let a := if up && !(compareWords u d true).1 then d else u
  let (q, r, f) := divide d (List.replicate g false ++ a)
  let (v, s) := add q (if up && decide (value r ≠ 0) then [true] else []) false
  ⟨v.take (g + 1), c + 6 * max u.length d.length + f + 6 * d.length + s + 8 * (w + g + 2)⟩
/-- Squares a fixed-point endpoint and keeps `g + 1` bits after shifting down by `g`. For the
upper endpoint, it first adds `2 ^ g - 1` to round upward. -/
def square (g : Nat) (up : Bool) (z : EndpointWord) : EndpointWord :=
  let (p, c) := product z.bits z.bits
  let (t, f) := if up then add p (List.replicate g true) false else (p, 0)
  ⟨(t.drop g).take (g + 1), z.pay + c + f + (if up then 5 else 3) * (g + 2)⟩
/-- Returns up to `w` low product bits and includes the clipping charge. -/
def mulClip (w : Nat) (a b : List Bool) : List Bool × Nat :=
  let (v, c) := product a b;
  (v.take w, c + w)
/-- Returns up to `w` low sum bits and includes the clipping charge. -/
def addClip (w : Nat) (a b : List Bool) : List Bool × Nat :=
  let (v, c) := add a b false;
  (v.take w, c + w)
/-- The finite-word state of the alternating Taylor recurrence, with a common denominator and
separate positive and negative sums. -/
structure Taylor where
  /-- The current term numerator before its sign is applied. -/
  term : List Bool
  /-- The common denominator after the current recurrence step. -/
  den : List Bool
  /-- The numerator of the sum of the even-order terms. -/
  pos : List Bool
  /-- The numerator of the sum of the odd-order terms taken with positive sign. -/
  neg : List Bool
  /-- The accumulated multiplication, addition and word-handling charge. -/
  pay : Nat
/-- Builds the truncated alternating Taylor state by rescaling the partial sums to each new
denominator and adding the next term on its parity side. Each arithmetic result uses the
specified word cap. -/
def taylor (w : Nat) (a b : List Bool) : Nat → Taylor
  | 0 => ⟨[true], [true], [true], [], 0⟩
  | n + 1 =>
    let v := taylor w a b n;
    let (l, lc) := mulClip w b (bitsOf w (n + 1))
    let (t, tc) := mulClip w v.term a;
    let (d, dc) := mulClip w v.den l
    let (p, pc) := mulClip w v.pos l;
    let (m, mc) := mulClip w v.neg l
    let (x, xc) := addClip w p (if n % 2 = 0 then [] else t)
    let (y, yc) := addClip w m (if n % 2 = 0 then t else [])
    ⟨t, d, x, y, v.pay + lc + tc + dc + pc + mc + xc + yc + 3 * (w + 1)⟩
/-- Forms the selected finite Taylor endpoint for the scaled exponent and iterates fixed-point
squaring `r` times in the same rounding direction. -/
def kernel (A B H g r : Nat) (up : Bool) : EndpointWord :=
  let S := 2 * g + 2
  let w := H + S * (H + S) + (S + 2);
  let t := taylor w (bitsOf w A) (bitsOf w B) (2 * g + 1 + up.toNat)
  let z := project w g up t.pos t.neg t.den
  (square g up)^[r] ⟨z.bits, t.pay + z.pay⟩
/-- Builds the raw lower or upper exponential word. When the word comparison finds `p * D ≤ A` at
the chosen input widths, it uses the small-tail branch instead of the Taylor kernel. -/
def raw (h p A D : Nat) (up : Bool) : EndpointWord :=
  let w := h + p + 2
  let (m, c) := product (bitsOf w p) (bitsOf w D);
  let (cut, cost) := compareWords m (bitsOf w A) true
  let r := p + 1;
  let g := p + r + 4
  let out :=
    if cut then ⟨bitsOf (g + 1) (if up then 2 ^ (r + 4) else 0), 0⟩
    else kernel A (D * 2 ^ r) (h + r) g r up
  ⟨out.bits, c + cost + 3 * w + 2 * (g + 1) + out.pay⟩
/-! ## Gaussian row and normalization -/
open Finset
/-- An address word with its accumulated fee and the width allowance used to size subsequent
operations. -/
abbrev AddressWord :=
  List Bool × Nat × Nat
/-- Combines two address words using the supplied paid operation at width
`2 * aWidth + bWidth + 2` and includes both input fees. -/
def combine (op : Nat → List Bool → List Bool → List Bool × Nat) (a b : AddressWord) :
    AddressWord :=
  let w := 2 * a.2.2 + b.2.2 + 2;
  let (r, f) := op w a.1 b.1
  (r, a.2.1 + b.2.1 + f, w)
/-- Adds address word values and includes the address-width charge. -/
def addAddress :=
  combine fun w a b =>
    let (r, c) := add a b false;
    (r, c + 2 * w)
/-- Multiplies address word values using the multiplication profile and includes the address-width
charge. -/
def mulAddress :=
  combine fun w a b =>
    let (r, c) := product a b;
    (r, c + 2 * w)
/-- Applies the paid clamped subtraction to two address words. -/
def subAddress :=
  combine clampTape
/-- Chooses the address word with larger value, preferring the second on a tie, and records the
comparison charge with both input fees. -/
def maxAddress :=
  combine fun w a b =>
    let (keepB, c) := compareWords a b true
    (if keepB then b else a, c + 2 * w)
/-- Builds the numerator and denominator words for a Gaussian exponent using fixed-width rational
inputs. The far branch uses absolute deviations, while the near branch uses the two clamped
directional deviations. -/
def address (x y t : Rat) (z : Int) (h : Nat) (far : Bool) : AddressWord × AddressWord :=
  let pin := fun n => (bitsOf h n, h, h)
  let scale := mulAddress (pin x.den) (pin y.den)
  let arms := fun (u : Rat) (den : Nat) =>
    (addAddress (mulAddress (pin u.num.toNat) (pin den)) (mulAddress (pin (-z).toNat) scale),
      addAddress (mulAddress (pin (-u.num).toNat) (pin den)) (mulAddress (pin z.toNat) scale))
  let dist := fun u d rev =>
    let (a, b) := arms u d
    if far then addAddress (subAddress a b) (subAddress b a)
    else if rev then subAddress b a else subAddress a b
  let m := maxAddress (dist x y.den false) (dist y x.den true);
  let one : AddressWord := ([true], 1, 1)
  (mulAddress (mulAddress m m) (pin t.den),
    mulAddress (addAddress one one) (mulAddress (mulAddress scale scale) (pin t.num.natAbs)))
/-- Uses the paid rational address to produce the selected lower or upper raw Gaussian endpoint
for site `z`. -/
def endpoint (x y t : Rat) (z : Int) (h p : Nat) (far up : Bool) : EndpointWord :=
  let (a, d) := address x y t z h far
  let w := (if far then 3565 else 1189) * (h + 1)
  let r := raw w p (value a.1) (value d.1) up
  ⟨r.bits, a.2.1 + d.2.1 + 2 * (w + 1) + r.pay⟩
/-- A Gaussian row site, represented as zero or a signed offset of magnitude at most `b`. -/
abbrev Sites (b : Nat) :=
  Option (Fin b × Bool)
/-- Converts a Gaussian row site to its integer coordinate. -/
def site {b : Nat} : Sites b → Int
  | none => 0
  | some (i, s) => if s then i.val + 1 else -((i.val : Int) + 1)
/-- Folds word addition over the list, taking at most `w` bits at each step and accumulating the
fees. -/
def sumWords (w : Nat) (xs : List (List Bool)) : EndpointWord :=
  xs.foldr
    (fun a old =>
      let (r, f) := add a old.bits false
      ⟨r.take w, old.pay + f + 2 * (w + 1)⟩)
    ⟨[], 0⟩
/-- Divides scaled lower endpoint words by the upper sum with its tail allowance. Adds the clamped
residual relative to `2 ^ b` to the zero site and returns the row with its fee. -/
def normalize (b : Nat) (c : Sites b → EndpointWord × EndpointWord) :
    (Sites b → List Bool) × Nat :=
  let w := 6 * b + 20
  let sites :=
    none ::
      (List.ofFn (fun i : Fin b => some (i, true)) ++
        List.ofFn (fun i : Fin b => some (i, false)))
  let t := sumWords w (bitsOf w (2 * 2 ^ (b + 1 + 4)) :: sites.map (fun i => (c i).2.bits))
  let q := fun i => divide t.bits (List.replicate b false ++ (c i).1.bits)
  let z := sumWords w (sites.map (fun i => (q i).1))
  let (r, rc) := clampTape w (bitsOf w (2 ^ b)) z.bits;
  let (v, vc) := add (q none).1 r false
  (fun i => if i = none then v else (q i).1,
    (∑ i, ((c i).1.pay + (c i).2.pay + (q i).2.2)) + t.pay + z.pay + rc + vc +
      40 * (2 * b + 2) ^ 2 * (w + 1))
/-- Builds the finite Gaussian row from the protected shift and temperature endpoints by computing
paid site bounds and applying `normalize`. -/
def row (low high cold hot : Rat) (b H : Nat) : (Sites b → List Bool) × Nat :=
  normalize b fun i =>
    (endpoint low high cold (site i) (H + b + 1) b true false,
      endpoint low high hot (site i) (H + b + 1) b false true)
end C200.P6.Public.Gaussian
/-! ## Frame guards -/
namespace C200.P6.Public.NameGuard
open Routing (EndpointWord add bitsOf clampTape)
open C200.Protected.Tape
/-- An address word carrying the bits, fee and width allowance for a protected endpoint guard. -/
abbrev GuardWord :=
  Gaussian.AddressWord
/-- The paid address addition used to construct the guard arms. -/
abbrev addWord :=
  Gaussian.addAddress
/-- The paid clamped subtraction used to separate the two guard arms. -/
abbrev subWord :=
  Gaussian.subAddress
/-- Builds one nonnegative guard numerator arm from doubled signed tape magnitudes, adding three
on the side selected by `up`. -/
def arm (z : Int) (h : Nat) (up pos : Bool) : GuardWord :=
  let pin := fun b => (bitsOf h (if b then z.toNat else (-z).toNat), h, h)
  let one : GuardWord := ([true], 1, 1);
  let three := addWord (addWord one one) one
  let widened := fun b =>
    addWord (addWord (pin b) (pin b)) (if b = up then three else ([], 1, 1))
  subWord (widened pos) (widened (!pos))
/-- The two signed numerator arms and common denominator word of a protected guard. -/
structure Ends where
  /-- The word and fee for the nonnegative numerator arm. -/
  positive : EndpointWord
  /-- The word and fee for the magnitude of the nonpositive numerator arm. -/
  negative : EndpointWord
  /-- The least-significant-first bits of the common power-of-two denominator. -/
  denominator : List Bool
/-- Builds both guard numerator arms and the word for denominator `2 ^ (p + 3)`. -/
def guards (z : Int) (h p : Nat) (up : Bool) : Ends :=
  let a := arm z h up true;
  let b := arm z h up false
  ⟨⟨a.1, a.2.1⟩, ⟨b.1, b.2.1⟩, List.replicate (p + 3) false ++ [true]⟩
/-- Sums the two numerator fees and the denominator word length. -/
def guardFee (e : Ends) : Nat :=
  e.positive.pay + e.negative.pay + e.denominator.length
/-- Adds the endpoint input fee of the finite tape name and both guard fees computed from its
signed emission at precision `p + 2`. -/
def frameFee (P : Name x) (p : Nat) : Nat :=
  let z := signed (emission P (p + 2));
  let h := gas P (p + 2) + 1
  endpointInputFee P p + guardFee (guards z h p false) + guardFee (guards z h p true)
end C200.P6.Public.NameGuard
/-! ## Exact native table and codebook generation -/
namespace C200.P6.Public.Post
open Finset
open C200.P6.Denotation
/-- The shift-and-add width and fee profile used for products in table generation. -/
abbrev mulProfile :=
  Denotation.productMeter
/-- Tracks width and fees for a capped dot-product sum with the given multiplier words and other
operand widths. -/
def dotProfile {A : Type*} (W : ℕ) (a : A → List Bool) (bWidth : A → ℕ) (xs : List A) :
    ℕ × ℕ :=
  xs.foldr
    (fun i (w, c) =>
      let p := mulProfile (a i) (bWidth i);
      let width := max p.1 w
      (min (width + 1) W, c + p.2 + 6 * width + W + 1))
    (0, 0)
/-- Sums the values of the enabled words modulo `2 ^ W`, pairing the result with the dot-product
profile and all input gate fees. -/
def gatedSum (W n : ℕ) (a : Fin n → List Bool) (g : Fin n → Bool × ℕ) : List Bool × ℕ :=
  (bits W (∑ i, if (g i).1 then value (a i) else 0),
    (dotProfile W a (fun _ => 1) (List.finRange n)).2 + (∑ i, (g i).2) + 2 * W + 1)
/-- The width-`L` cyclic group used in the postprocessor. -/
abbrev Cyclic (L : ℕ) :=
  ZMod (2 ^ L)
/-- Enumerates the width-`L` residues in increasing representative order. -/
def residues (L : ℕ) : List (Cyclic L) :=
  (List.range (2 ^ L)).map fun i : ℕ => i
/-- The declared address arithmetic and ROM charge for one width-`H` rival lookup. -/
def riskFee (L H : ℕ) :=
  9 * L + 1 + H * romFee L
/-- Reads a rival-table word at the representative of a cyclic residue. -/
def rivalAt {L : ℕ} (t : Fin (2 ^ L) → List Bool) (x : Cyclic L) : List Bool :=
  t ⟨x.val, x.val_lt⟩
/-- Sums all of the supplied paid words at width `W` using always-enabled gates. -/
def wideTotal (W n : ℕ) (f : Fin n → List Bool × ℕ) : List Bool × ℕ :=
  gatedSum W n (fun i => (f i).1) (fun i => (true, (f i).2))
/-- Adds rival weights in both cyclic directions between the candidate and each existing center,
using fixed-width sums and the declared lookups. -/
def score {L j : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) (centers : Vector (Cyclic L) j)
    (x : Cyclic L) : List Bool × ℕ :=
  wideTotal W j fun i =>
    (bits W (value (rivalAt t (x - centers.get i)) + value (rivalAt t (centers.get i - x))),
      2 * riskFee L H + 10 * W + 1)
/-- Selects a center of minimum numeric score by scanning residues, keeping the earlier candidate
on a tie. -/
def chooseCenter {L : ℕ} (f : Cyclic L → List Bool × ℕ) : Cyclic L :=
  (residues L).foldl (fun a b => if value (f a).1 ≤ value (f b).1 then a else b) 0
/-- Builds a greedy ordered center book by appending a minimum-score center at each step and
charging the scans and writes. -/
def book {L : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool) : (j : ℕ) → Vector (Cyclic L) j × ℕ
  | 0 => (#v[], 0)
  | j + 1 =>
    let old := book H W t j;
    let f := score H W t old.1
    let next := chooseCenter f
    let scans := ((residues L).map (fun x => (f x).2 + 6 * W + (W + L) + 1)).sum
    (old.1.push next, old.2 + (f 0).2 + scans + L * (j + 1) + 1)
/-- Computes each center's retain flag by comparing its off-diagonal directed rival sum against
the scaled total rival weight, using the specified width-`W` words and factors. -/
def kept {L m : ℕ} (H W : ℕ) (t : Fin (2 ^ L) → List Bool)
    (centers : Vector (Cyclic L) (2 * m)) : Vector Bool (2 * m) × ℕ :=
  let total := wideTotal W (2 ^ L) fun i => (t i, (t i).length)
  let factor := 2 * (2 * m - 1);
  let rhs := mulProfile (bits W factor) W
  let rows := fun i : Fin (2 * m) =>
    let row :=
      gatedSum W (2 * m) (fun j => rivalAt t (centers.get j - centers.get i))
        (fun j => (decide (i ≠ j), riskFee L H))
    let lhs := mulProfile (bits W (2 ^ L)) W
    (decide (((2 ^ L) % 2 ^ W) * value row.1 ≤ (factor % 2 ^ W) * value total.1),
      row.2 + lhs.2 + 6 * max lhs.1 rhs.1 + W + 1)
  (Vector.ofFn fun i => (rows i).1, total.2 + rhs.2 + W + 1 + ∑ i, (rows i).2)
/-! ## Ranked fibers, signed carries and rivals -/
/-- The number of report tuples over the postprocessor's cyclic alphabet. -/
def reportCount (L k : ℕ) :=
  (2 ^ L) ^ (k + 1)
/-- A width-`L` cyclic tuple with one base component and `k` further reports. -/
abbrev Reports (L k : ℕ) :=
  Fin (k + 1) → Cyclic L
/-- Encodes a report tuple as an index using the finite-function enumeration. -/
def reportIndex {L k : ℕ} (v : Reports L k) : Fin (reportCount L k) :=
  finFunctionFinEquiv (fun i => ⟨(v i).val, (v i).val_lt⟩)
/-- Recovers the cyclic report tuple at an index in the finite-function enumeration. -/
def reportLabel {L k : ℕ} (i : Fin (reportCount L k)) : Reports L k := fun j =>
  (finFunctionFinEquiv.symm i j).val
/-- Merges two lists by the supplied comparison, taking the left head when it passes and counting
one comparison per paired step. -/
def merge {A : Type*} (le : A → A → Bool) : List A → List A → List A × ℕ
  | [], ys => (ys, 0)
  | xs, [] => (xs, 0)
  | x :: xs, y :: ys =>
    if le x y then
      let r := merge le xs (y :: ys);
      (x :: r.1, r.2 + 1)
    else
      let r := merge le (x :: xs) ys;
      (y :: r.1, r.2 + 1)
theorem splitLeftShort (n : ℕ) : (n + 2 + 1) / 2 < n + 2 :=
  (Nat.div_lt_iff_lt_mul (Nat.zero_lt_succ 1)).2
    (calc
      n + 2 + 1 < (n + 2) + (n + 2) :=
        Nat.add_lt_add_left (Nat.succ_lt_succ (Nat.zero_lt_succ n)) (n + 2)
      _ = (n + 2) * 2 := (Nat.mul_two (n + 2)).symm)
/-- Recursively splits and merges a list using the supplied comparison and left-first merge rule,
returning the merged list and the number of comparisons. -/
def mergeSort {A : Type*} (le : A → A → Bool) (xs : List A) : List A × ℕ :=
  match xs with
  | [] => ([], 0)
  | [x] => ([x], 0)
  | a :: b :: l =>
    let split := List.MergeSort.Internal.splitInTwo ⟨a :: b :: l, rfl⟩
    have _leftShort : split.1.val.length < (a :: b :: l).length :=
      Eq.mpr (congrArg (fun len => len < l.length + 2) split.1.2) (splitLeftShort l.length)
    have _rightShort : split.2.val.length < (a :: b :: l).length :=
      Eq.mpr (congrArg (fun len => len < l.length + 2) split.2.2)
        (Nat.div_lt_self (Nat.zero_lt_succ (l.length + 1)) (Nat.lt_succ_self 1))
    let left := mergeSort le split.1;
    let right := mergeSort le split.2
    let out := merge le left.1 right.1
    (out.1, left.2 + right.2 + out.2)
termination_by xs.length
decreasing_by
  all_goals
    first
    | exact _leftShort
    | exact _rightShort
/-- Ranks the possible base components by table mass with the report differences held fixed. Flags
the original base component if it appears in the first `cap` entries and charges the ranking
and membership test. -/
def rankCell {L k : ℕ} (H cap : ℕ) (t : Fin (reportCount L k) → List Bool) (v : Reports L k) :
    Bool × ℕ :=
  let pack := fun x => Fin.cons x (fun j : Fin k => x + (v j.succ - v 0))
  let mass := fun x => value (t (reportIndex (pack x)))
  let ranked := mergeSort (fun a b => decide (mass b ≤ mass a)) (residues L)
  let took := ranked.1.take cap;
  let full := (k + 1) * L
  let compareFee :=
    2 * (k * (8 * L + 1)) + 2 * (H * (4 * reportCount L k) + 2 * full + 1) + 6 * H
  (took.any (fun x => decide (x = v 0)),
    k * (9 * L + 1) + ranked.2 * (compareFee + 2 * L + 2) + took.length * (12 * L + 2))
/-- Builds the ranked-fiber flag table by testing every report tuple and sums the cell fees. -/
def fibers {L k : ℕ} (H cap : ℕ) (t : Fin (reportCount L k) → List Bool) :
    Vector Bool (reportCount L k) × ℕ :=
  let row := fun i => rankCell H cap t (reportLabel i)
  (Vector.ofFn fun i => (row i).1, ∑ i, (row i).2)
/-- Enumerates tuples whose every component is a signed combination of `g` and `h` with
coefficients between `-J` and `J`. Returns the retained carry table and the declared trial
charge. -/
def carryTable {L : ℕ} (k J : ℕ) (g h : Cyclic L) : List (Reports L k) × ℕ :=
  let coeff := List.range (2 * J + 1)
  let offset := fun i : ℕ => (i : Cyclic L) - (J : Cyclic L)
  let signed := fun x =>
    coeff.any (fun i => coeff.any (fun j => decide (offset i * g + offset j * h = x)))
  let valid := fun v : Reports L k => (List.finRange (k + 1)).all (fun i => signed (v i))
  let price := fun i => (mulProfile (bits L (offset i).val) L).2
  let trial := fun i j =>
    2 * (9 * L + 1) + price i + price j + 2 * (2 * L + 1) + (8 * L + 1) + (12 * L + 1)
  let scalar := (coeff.map (fun i => (coeff.map (fun j => trial i j + 1)).sum + 1)).sum
  (((List.finRange (reportCount L k)).map reportLabel).filter valid,
    reportCount L k * ((k + 1) * (scalar + 1) + 2 * ((k + 1) * L) + 1))
/-- For each candidate shift, sums the mass of reports admitted by the fiber after subtracting
that shift and some pairwise carry difference, with capped widths and lookup charges. -/
def rivals {L k : ℕ} (H : ℕ) (t : Fin (reportCount L k) → List Bool)
    (fiber : Vector Bool (reportCount L k)) (carry : List (Reports L k)) :
    Vector (List Bool) (2 ^ L) × ℕ :=
  let differences := carry.flatMap (fun a => carry.map fun b => b - a)
  let candidateFee := differences.length * (romFee ((k + 1) * L) + (k + 1) * (23 * L + 3) + 1)
  let row := fun i : Fin (2 ^ L) =>
    gatedSum H (reportCount L k) t fun v =>
      (differences.any
          (fun h =>
            fiber.get (reportIndex (fun j => reportLabel v j - h j - (i.val : Cyclic L)))),
        candidateFee)
  (Vector.ofFn fun i => (row i).1,
    carry.length ^ 2 * ((k + 1) * (9 * L + 1)) + ∑ i, (row i).2)
/-- Bisects the threshold interval by comparing the target to the midpoint's power modulo `2 ^ H`.
Returns the upper endpoint when the fuel runs out or the interval is at most one wide. -/
def thresholdSearch (H den target : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, _, high => (high, 0)
  | fuel + 1, low, high =>
    let terminalFee := 6 * H + 6 * (H + 1) + 1
    if high ≤ low + 1 then (high, terminalFee)
    else
      let mid := (low + high) / 2;
      let powFee := 2 * H + 1 + den * ((mulProfile (bits H mid) H).2 + 4 * H + 2)
      let next :=
        if target ≤ mid ^ den % 2 ^ H then thresholdSearch H den target fuel low mid
        else thresholdSearch H den target fuel mid high
      (next.1, next.2 + terminalFee + 6 * H + (2 * H + 1) + powFee + 6 * H + 1)
/-- Runs the fixed-width threshold search for target `2 ^ (num * L)` and exponent `den`, returning
the cap and its charge. -/
def threshold (num den L : ℕ) : ℕ × ℕ :=
  let a := num * L
  let H := a * (den + 1) + 1;
  let out := thresholdSearch H den (2 ^ a) a 0 (2 ^ a)
  (out.1, out.2 + 6 * H + 3)
/-! ## Table, flags and fee -/
/-- The generated read table, retain flags and setup fee at the stated dimensions. -/
structure Generated (L k w : ℕ) where
  /-- The carry table, ranked-fiber flags and center book used by the decoder. -/
  table : Routing.ReadTable L k (2 ^ w)
  /-- The retain flag for each generated center. -/
  flags : Vector Bool (2 * 2 ^ w)
  /-- The total fee for constructing the read table and retain flags. -/
  fee : ℕ
/-- Clips the convolution words, computes the threshold, fibers, carry and rival tables, and
builds the center book and its retain flags with the accumulated fee. -/
def generate {L k : ℕ} (w H num den d : ℕ) (raw : Vector (List Bool) (reportCount L k))
    (g h : Cyclic L) : Generated L k w :=
  let wide := H + L + w + 5
  let mass := raw.map (fun x => bits H (value x))
  let cap := threshold num den L
  let fiber := fibers H cap.1 mass.get
  let carry := carryTable k (d ^ 2) g h
  let risk := rivals H mass.get fiber.1 carry.1
  let centers := book H wide risk.1.get (2 * 2 ^ w)
  let fixed := kept H wide risk.1.get centers.1
  ⟨⟨carry.1, fiber.1, centers.1⟩, fixed.1,
    2 * H * reportCount L k + cap.2 + fiber.2 + carry.2 + risk.2 + centers.2 + fixed.2⟩
end C200.P6.Public.Post
/-! ## Same paid setup as the native stream -/
namespace C200.P6.Public.Setup
open C200.Protected.Tape
/-- The block length `M` times the binary digit length of `D + 1`. -/
def blockLength (M D : ℕ) : ℕ :=
  ((D + 1).log2 + 1) * M
/-- The floor of the product of the absolute rational rate and the supplied length. -/
def schedule (r : ℚ) (n : ℕ) : ℕ :=
  r.num.natAbs * n / r.den
/-- The row precision parameter, twice the product of the precision multiplier and block length. -/
def precision (prec L : ℕ) : ℕ :=
  2 * (prec * L)
/-- Returns the carry weight for a one-based depth, with zero at depth zero. -/
def carryWeight (L : ℕ) : ℕ → Routing.Cyclic L
  | 0 => 0
  | j + 1 => Denotation.dpWeight L j
/-- The outputs of the paid setup at the given block, report, scalar and row dimensions. -/
structure Prepared (L k w p : ℕ) where
  /-- The normalized finite Gaussian row represented by its site words. -/
  row : Gaussian.Sites p → List Bool
  /-- The readout table and retain flags generated from the row's convolution. -/
  post : Post.Generated L k w
  /-- The ordered Boolean labels for the binary scalar alphabet. -/
  labels : List (List Bool)
  /-- The complete setup fee, including the tape endpoint guards. -/
  fee : ℕ
/-- Runs the protected-endpoint row construction, routed convolution, table generation and
word-label enumeration at the scheduled dimensions. The returned fee accounts for all those
stages and both tape guards. -/
def setupPipeline (U : Name u) (Temp : Name T) (k : ℕ) (ri : ℚ) (M prec num den A D : ℕ) :
    Prepared (blockLength M D) k (schedule ri (blockLength M D))
      (precision prec (blockLength M D)) :=
  let L := blockLength M D;
  let d := (D / L) * L + D % L
  let w := schedule ri L;
  let p := precision prec L
  let row :=
    Gaussian.row (endpoint U p false) (endpoint U p true) (endpoint Temp p false)
      (endpoint Temp p true) p (A * (p + 1))
  let dp := Denotation.sourceDP (k := k) L (0 : Fin (k + 2)) Fin.succ row.1
  let post :=
    Post.generate w (p + L * ((k + 2) * p) + 1) num den d dp.1 (carryWeight L L)
      (carryWeight L (L - 1))
  let labels := Routing.wordLabels w
  ⟨row.1, post, labels.1,
    (k + 2) * row.2 + post.fee + dp.2 + labels.2 + NameGuard.frameFee U p +
      NameGuard.frameFee Temp p⟩
end C200.P6.Public.Setup
/-! ## Native sparse marked read and counter -/
noncomputable section
namespace C200.P6Physical
open C200.RegistrySurface MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal
/-- A register state of `d + 2` integer sites, including the two leading contact sites. -/
abbrev State (d : ℕ) :=
  Fin (d + 2) → ℤ
/-- An extended nonnegative real-valued row kernel on pairs of states. -/
abbrev Kernel (X : Type*) :=
  X → X → ℝ≥0∞
/-- Forms the proposal displacement mass by splitting each label's weight equally between its move
and its negative. -/
def signedProposal {I X : Type*} [AddCommGroup X] (weight : I → ℝ≥0∞) (move : I → X) (z : X) :
    ℝ≥0∞ :=
  ∑' i, weight i * (2⁻¹ * PMF.pure (move i) z + 2⁻¹ * PMF.pure (-move i) z)
/-- Builds the Metropolis row by multiplying each displacement mass by the clipped
target-to-source mass ratio and placing the leftover mass on the starting state. -/
def metropolis {X : Type*} [AddCommGroup X] (mass displacement : X → ℝ≥0∞) (x y : X) : ℝ≥0∞ :=
  let accepted z := displacement (z - x) * min 1 (mass z / mass x)
  accepted y + (1 - ∑' z, accepted z) * PMF.pure x y
/-- The `n`-tick kernel obtained by summing over intermediate states, with the identity kernel at
zero ticks. -/
def tickPower {X : Type*} (row : Kernel X) : ℕ → Kernel X
  | 0, x, y => PMF.pure x y
  | n + 1, x, y => ∑' z, tickPower row n x z * row z y
/-- Poissonizes the tick powers at mean `clock * time` to obtain the elapsed-time kernel. -/
def heat {X : Type*} (row : Kernel X) (clock time : ℝ≥0) (x y : X) : ℝ≥0∞ :=
  ∑' n : ℕ, (poissonMeasure (clock * time)).toPMF n * tickPower row n x y
/-- The product of the thermal site masses on the integer register. -/
def gibbs {N : ℕ} (u T : ℝ) (x : Fin N → ℤ) : ℝ≥0∞ :=
  rawIntegerMass (thermalSite u T) x
/-- The integer coordinate indicator of equality between the two site indices. -/
def delta (site target : ℕ) : ℤ :=
  if target = site then 1 else 0
/-- The move with coefficients `2, -1, 2` at the three successive coordinates starting at `start`,
restricted to the register. -/
def triple (N start : ℕ) (i : Fin N) : ℤ :=
  2 * delta i.val start - delta i.val (start + 1) + 2 * delta i.val (start + 2)
/-- The unit move at the specified site, restricted to the register. -/
def unit (N site : ℕ) (i : Fin N) : ℤ :=
  delta i.val site
/-- The old hold's move labels, one per triple and two for the original contacts. -/
abbrev OldLabel (d : ℕ) :=
  Fin d ⊕ Fin 2
/-- Interprets an old-hold label as a triple move or an original-contact unit move. -/
def oldMove (d : ℕ) : OldLabel d → State d :=
  Sum.elim (fun j => triple (d + 2) j.val) (fun i => unit (d + 2) i.val)
/-- The common old-hold proposal weight `1 / (d + 2)` before splitting by sign. -/
def oldWeight {d : ℕ} (_ : OldLabel d) : ℝ≥0∞ :=
  ((d + 2 : ℕ) : ℝ≥0∞)⁻¹
/-- The old-hold kernel, Poissonizing the Metropolis row of the old moves at rate `2 * (d + 2)`. -/
def oldHold {d : ℕ} (u T : ℝ) (t : ℝ≥0) : Kernel (State d) :=
  heat (metropolis (gibbs u T) (signedProposal oldWeight (oldMove d)))
    ((2 * (d + 2 : ℕ) : ℕ) : ℝ≥0) t
/-- Forms the list of patch lengths minus three using quotient and remainder of the register size
by the requested patch count. -/
def patches (d m : ℕ) : List ℕ :=
  let N := d + 2
  let count := (m + 2) / 3
  List.replicate (N % count) (N / count + 1 - 3) ++
    List.replicate (count - N % count) (N / count - 3)
/-- The type of contact labels for a patch list, with three labels per patch. -/
def Contact : List ℕ → Type
  | [] => Fin 0
  | _ :: tail => Fin 3 ⊕ Contact tail
/-- Locates a contact at one of the first two sites or the last site of its patch, offset by the
lengths of preceding patches. -/
def contactSite : (patches : List ℕ) → Contact patches → ℕ
  | [], i => Fin.elim0 i
  | n :: _, .inl i => if i = 0 then 0 else if i = 1 then 1 else n + 2
  | n :: tail, .inr i => n + 3 + contactSite tail i
/-- The read move labels, consisting of triples and the contacts of the generated patch list. -/
abbrev ReadLabel (d m : ℕ) :=
  Fin d ⊕ Contact (patches d m)
/-- The number of patch contact labels beyond the original two, computed in natural-number
arithmetic. -/
def extraSites (d m : ℕ) : ℕ :=
  3 * (patches d m).length - 2
/-- The read clock's base rate, adding `η` times the extra-site count to `d + 2`. -/
def clockBase (d m : ℕ) (η : ℝ) : ℝ :=
  d + 2 + η * (extraSites d m : ℝ)
/-- Twice the base rate, converted to a nonnegative real Poisson clock rate. -/
def readClock (d m : ℕ) (η : ℝ) : ℝ≥0 :=
  (2 * clockBase d m η).toNNReal
/-- Assigns intensity one to triples and the original contacts and intensity `η` to the other
contacts. -/
def readIntensity {d m : ℕ} (η : ℝ) : ReadLabel d m → ℝ :=
  Sum.elim (fun _ => 1) (fun c => if contactSite (patches d m) c < 2 then 1 else η)
/-- The read label's intensity divided by the clock base, converted to extended nonnegative mass. -/
def readWeight {d m : ℕ} (η : ℝ) (label : ReadLabel d m) : ℝ≥0∞ :=
  ENNReal.ofReal (readIntensity η label / clockBase d m η)
/-- Interprets a read label as its actual triple or patch-contact unit move. -/
def readMove (d m : ℕ) : ReadLabel d m → State d :=
  Sum.elim (fun j => triple (d + 2) j.val)
    (fun c => unit (d + 2) (contactSite (patches d m) c))
/-- The explicit rational Hardy factor in the tail ratio used in the read gap formula. -/
def hardyFactor (q : ℝ) : ℝ :=
  (1 + 1 / ((1 - q) / (2 * q))) / (1 - q * (1 + (1 - q) / (2 * q)))
/-- The thermal tail ratio `exp (-1 / T)`. -/
def tailRatio (T : ℝ) : ℝ :=
  Real.exp (-1 / T)
/-- The rate-bound prefactor given by the maximum of one and four times the thermal Hardy factor. -/
def rateScale (T : ℝ) : ℝ :=
  max 1 (4 * hardyFactor (tailRatio T))
/-- The cost exponent contribution combining `log 15872` with the thermal term `225 / (2 * T)`. -/
def costSlope (T : ℝ) : ℝ :=
  Real.log 15872 + 225 / (2 * T)
/-- The nonnegative gap parameter used by the read clock, with patch length `5 * (1 + d / m)` and
the bound clipped at one. -/
def readGap (d m : ℕ) (T η : ℝ) : ℝ≥0 :=
  let L := 5 * (1 + d / m)
  let w := ENNReal.ofReal (η / clockBase d m η)
  (min 1
      (((4 * ENNReal.ofReal (hardyFactor (tailRatio T))) * (15872 : ℝ≥0∞) ^ L)⁻¹ *
        (w * 2⁻¹ * ENNReal.ofReal (Real.exp (-(225 * L) / (2 * T)))))).toNNReal
/-- The explicit read-time exponent built from the thermal partition sums, the shell energy and
the two atom bounds. -/
def readExponent (u T a : ℝ) : ℝ :=
  let Z t := ∑' n, boltzmann u t n
  let shell := 4 * T * (a + Real.log (Z (2 * T) / Z T))
  let atom A := A / (2 * T) + Real.log (Z T)
  2 * a + |atom shell| + |atom (2 * shell + 2)| + 1
/-- The real elapsed-time expression using the read exponent and half the clock rate times the gap
parameter. -/
def readElapsed (d m : ℕ) (u T η : ℝ) : ℝ :=
  let γ := (2 * clockBase d m η) * (readGap d m T η : ℝ) / 2
  readExponent u T 1 * (d + 2 : ℕ) / (2 * γ)
/-- The elapsed-time expression converted to a nonnegative duration for the marked read kernel. -/
def readTime (d m : ℕ) (u T η : ℝ) : ℝ≥0 :=
  (readElapsed d m u T η).toNNReal
/-- The paper's marked read kernel, Poissonizing the sparse Metropolis row at the prescribed rate
and duration. -/
def paperRead (d m : ℕ) (u T η : ℝ) : Kernel (State d) :=
  heat (metropolis (gibbs u T) (signedProposal (readWeight η) (readMove d m)))
    (readClock d m η) (readTime d m u T η)
/-- The integer contact budget given by the natural ceiling of `d / log (d + 2)`. -/
def logBudget (d : ℕ) : ℕ :=
  ⌈(d : ℝ) / Real.log ((d : ℝ) + 2)⌉₊
/-- Flags a move label exactly when it is a contact at a site beyond the original two. -/
def dryMark {d m : ℕ} : ReadLabel d m → Bool
  | .inl _ => false
  | .inr c => decide (2 ≤ contactSite (patches d m) c)
/-- The expected number of extra-contact proposals. It averages the tick count times the
extra-contact mark mass over the Poisson clock. -/
def extraAttempts (d m : ℕ) (η : ℝ) (t : ℝ≥0) : ℝ≥0∞ :=
  let dryMass := ∑' mark : ReadLabel d m, if dryMark mark then readWeight η mark else 0
  ∑' n : ℕ, (poissonMeasure (readClock d m η * t)).toPMF n * ((n : ℝ≥0∞) * dryMass)
/-- The cyclic charge of the register coordinates after the two leading sites. -/
def charge {d : ℕ} (x : State d) : G d :=
  Q (fun i => x i.succ.succ)
/-- Launches a Boolean command by adding one at each selected data site and leaving the leading
two sites as they were. -/
def launch {d : ℕ} (cmd : Fin d → Bool) (x : State d) : State d := fun i =>
  x i + if (Fin.cons false (Fin.cons false cmd) : Fin (d + 2) → Bool) i then 1 else 0
/-- Integrates a report test over successive kernel transitions, adding each charge increment to
the same counter and reporting the negative updated counter after each read. -/
def counterTest {d : ℕ} (P : Kernel (State d)) :
    (K : ℕ) → State d → G d → ((Fin K → G d) → ℝ≥0∞) → ℝ≥0∞
  | 0, _, _, f => f (fun i => i.elim0)
  | K + 1, x, J, f =>
    ∑' y,
      P x y *
        (let J' := J + (charge y - charge x)
        counterTest P K y J' (fun os => f (Fin.cons (-J') os)))
/-- Averages the readout test over the thermal starting state, command launch and old hold, then
starts a single accumulating counter at zero for the `K` reads. -/
def streamExperiment {d : ℕ} (u T : ℝ) (holdTime : ℝ≥0) (P : Kernel (State d)) (K : ℕ)
    (cmd : Fin d → Bool) (f : (Fin K → G d) → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' x, gibbs u T x * (∑' h, oldHold u T holdTime (launch cmd x) h * counterTest P K h 0 f)
/-- States the finite report cardinality, the logarithmic contact budget inequalities and the
polynomial elapsed-time bound at positive intensities bounded below by a power. -/
def SparseOperatingAt (K D : ℕ) (u T : ℝ) : Prop :=
  (0 < logBudget D ∧ logBudget D ≤ D ∧ (logBudget D : ℝ) < D / Real.log ((D : ℝ) + 2) + 1) ∧
    Fintype.card (Fin K → G D) = 2 ^ (K * D) ∧
      ∀ η p : ℝ,
        0 < η →
          η ≤ 1 →
            ((D : ℝ) + 2) ^ (-p) ≤ η →
              K * readElapsed D (logBudget D) u T η ≤
                (K * readExponent u T 1 * rateScale T) *
                  ((D : ℝ) + 2) ^ (p + 10 * costSlope T + 1)
/-- Requires the old hold at every duration to be normalized, preserve the Gibbs mass and conserve
charge on every transition of nonzero mass. -/
def ClosedHoldAt (D : ℕ) (u T : ℝ) : Prop :=
  ∀ t : ℝ≥0,
    (∀ x : State D, ∑' y, oldHold u T t x y = 1) ∧
      (∀ y : State D, ∑' x, gibbs u T x * oldHold u T t x y = gibbs u T y) ∧
        ∀ x y : State D, oldHold u T t x y ≠ 0 → charge y = charge x
/-- States the extra-site budget and the exact expected extra-attempt count for `K` read durations
at a positive intensity at most one, with the real elapsed time agreeing with the nonnegative
clock duration. -/
def ExtraAttemptsAt (K D : ℕ) (u T : ℝ) : Prop :=
  ∀ (_ : 0 < D) {η : ℝ},
    0 < η →
      η ≤ 1 →
        let m := logBudget D
        let τ := readTime D m u T η
        let s := extraSites D m
        s ≤ m ∧
          (τ : ℝ) = readElapsed D m u T η ∧
            extraAttempts D m η (K * τ) = ENNReal.ofReal (2 * (s : ℝ) * η * K * (τ : ℝ))
end C200.P6Physical
/-! ## Held-origin and optimal commanded comparisons -/
noncomputable section
namespace C200.P6Ideal
open C200.RegistrySurface Finset
open scoped ENNReal
/-- Maps a Boolean word to its cyclic charge by treating its bits as zero or one integer
coordinates. -/
def address {d : ℕ} (b : Fin d → Bool) : G d :=
  Q (fun i => if b i then 1 else 0)
/-- Computes the first `n` terms of the geometric sum in `1 - a`, used as a truncated inverse for
the predecessor map. -/
def inverseApprox (a : ℤ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => 1 + (1 - a) * inverseApprox a n
/-- Reduces the higher-width charge modulo `2 ^ d` and rescales it by the recurrence coefficient
and truncated inverse. -/
def predecessor (d : ℕ) (z : G (d + 1)) : G d :=
  (F d * inverseApprox (F (d + 1)) d : ℤ) *
    ZMod.castHom (show 2 ^ d ∣ 2 ^ (d + 1) by simp [pow_succ]) (G d) z
/-- Decodes the address through the designated inverse function and prepends the proposed bit
before taking the new charge. -/
def lift (d : ℕ) (a : G d) (b : Bool) : G (d + 1) :=
  address (Fin.cons b (Function.invFun (@address d) a))
/-- Pushes a real-valued mass on a finite type forward by summing over the fiber above the output
point. -/
def pushMass {A B : Type*} [Fintype A] (p : A → ℝ) (f : A → B) (y : B) : ℝ := by
  classical exact ∑ x, if f x = y then p x else 0
/-- Multiplies the individual report likelihood factors. -/
def likelihood {A : Type*} {K : ℕ} (p : A → ℝ) (x : Fin K → A) : ℝ :=
  ∏ j, p (x j)
/-- Evaluates the ideal experiment with uniform held charge and conditionally independent additive
noise reports. Each report is the held charge minus its noise sample. -/
def experiment (K d : ℕ) (p : G d → ℝ) (s : G d → (Fin K → G d) → ℝ) : ℝ :=
  (∑ θ, ∑ z : Fin K → G d, likelihood p z * s θ (fun i => θ - z i)) / Fintype.card (G d)
/-- The zero-one loss for a guess of the full held charge. -/
def loss {d : ℕ} (g h : G d) : ℝ :=
  if g = h then 0 else 1
/-- Compares the two lift likelihoods for the full report tuple, choosing the false-bit lift on a
tie. -/
def liftTest (d : ℕ) (p : G (d + 1) → ℝ) {K : ℕ} (a : G d) (y : Fin K → G (d + 1)) :
    G (d + 1) :=
  if
      likelihood (fun z => p (lift d a true - z)) y ≤
        likelihood (fun z => p (lift d a false - z)) y then
    lift d a false
  else lift d a true
/-- Recursively estimates the held charge by decoding the projected reports under the
pushed-forward noise mass, then comparing the two lifted likelihoods. -/
def originDecoder (K : ℕ) : (d : ℕ) → (G d → ℝ) → (Fin K → G d) → G d
  | 0, _, _ => 0
  | d + 1, p, y =>
    liftTest d p (originDecoder K d (pushMass p (predecessor d)) (predecessor d ∘ y)) y
/-- The supremum of twice the total matching weight over nonnegative functions whose adjacent
weights along the simultaneous unit shift are bounded by the product site mass. -/
def rho (w : ℤ → ℝ≥0∞) (K : ℕ) : ℝ :=
  sSup
    {x |
      ∃ t : (Fin K → ℤ) → ℝ≥0∞,
        (∀ v, t (v - 1) + t v ≤ ∏ j, w (v j)) ∧ x = 2 * (∑' v, t v).toReal}
/-- Half the total overlap of the thermal site mass with its unit translate, used in the origin
lower bound. -/
def originBase (u T : ℝ) : ℝ :=
  (∑' n : ℤ, min (thermalSite u T n) (thermalSite u T (n + 1))).toReal / 2
/-- The base in the lift sample bound, obtained by averaging one with the square root of one minus
the squared integer capacity. -/
def liftBase (u T : ℝ) : ℝ :=
  (1 + Real.sqrt (1 - (integerCapacity (thermalSite u T)) ^ 2)) / 2
/-- States both logarithmic sample bounds for fair held-origin recovery, the necessary bound for
any subprobability decoder and the sufficient bound for the recursive lift decoder. -/
def FairOriginAt (D : ℕ) (u T : ℝ) : Prop :=
  ∀ {ε : ℝ},
    0 < ε →
      ε ≤ 1 / 2 →
        ∀ K : ℕ,
          (∀ dec : (Fin K → G D) → G D → ℝ≥0∞,
              (∀ y, ∑ g, dec y g ≤ 1) →
                1 - ε ≤
                    experiment K D (chargeMass (thermalSite u T) D)
                      (fun g y => (dec y g).toReal) →
                  Real.log ((D : ℝ) / (4 * ε)) / (-Real.log (originBase u T)) ≤ K) ∧
            (Real.log ((D : ℝ) / (2 * ε)) / (-Real.log (liftBase u T)) ≤ K →
              experiment K D (chargeMass (thermalSite u T) D)
                  (fun g y => loss g (originDecoder K D (chargeMass (thermalSite u T) D) y)) ≤
                ε)
/-- States the finite-sample origin bounds: a success upper bound from the matching weight and a
recursive-decoder error upper bound from integer capacity. -/
def PrintedOriginBounds (D : ℕ) (u T : ℝ) : Prop :=
  let p := thermalSite u T
  ∀ K : ℕ,
    ∀ dec : (Fin K → G D) → G D → ℝ≥0∞,
      (∀ y, ∑ g, dec y g ≤ 1) →
        experiment K D (chargeMass p D) (fun g y => (dec y g).toReal) ≤
            (1 - rho p K / 2) ^ D ∧
          experiment K D (chargeMass p D)
              (fun g y => loss g (originDecoder K D (chargeMass p D) y)) ≤
            D * (Real.sqrt (1 - (integerCapacity p) ^ 2) ^ K / 2)
/-- The average success of a decoder for a uniform uncoded cyclic command observed once with
additive integer-charge noise. -/
def uncodedFair {d : ℕ} (w : ℤ → ℝ≥0∞) (dec : G d → G d → ℝ≥0∞) : ℝ≥0∞ :=
  ((2 : ℝ≥0∞) ^ d)⁻¹ * ∑ g, ∑ z, integerCharge w d z * dec (g + z) g
/-- The deterministic decoder that guesses the observed charge minus the proposed noise shift. -/
def guessShift {d : ℕ} (z y g : G d) : ℝ≥0∞ :=
  if y - z = g then 1 else 0
/-- The larger of the even and odd masses of the integer site law. -/
def parityPeak (w : ℤ → ℝ≥0∞) : ℝ≥0∞ :=
  max (epush w (fun n => (n : ZMod 2)) 0) (epush w (fun n => (n : ZMod 2)) 1)
/-- States that some fixed shift attains the best uncoded success among subprobability decoders
and that the attained success is bounded by the parity peak to the `D`th power. -/
def PrintedCommandBounds (D : ℕ) (u T : ℝ) : Prop :=
  let p := thermalSite u T
  ∃ z : G D,
    (∀ y, ∑ g, guessShift z y g = 1) ∧
      uncodedFair p (guessShift z) = integerCharge p D z ∧
        integerCharge p D z ≤ parityPeak p ^ D ∧
          ∀ dec : G D → G D → ℝ≥0∞,
            (∀ y, ∑ g, dec y g ≤ 1) → uncodedFair p dec ≤ integerCharge p D z
end C200.P6Ideal
/-! ## Metered operating contract -/
noncomputable section
namespace C200.P6.Public
open C200.RegistrySurface
open Routing
open scoped ENNReal NNReal
/-- States the channel contract for the supplied read table and flags. It requires the specified
message size and rate, a uniform fee bound for setup, writing and reading raw reports, and the
physical stream error bound for every message and admissible read and hold. -/
def MeteredChannelAt {L k w n q b : ℕ} (tab : ReadTable L k (2 ^ w))
    (keep : Vector Bool (2 * 2 ^ w)) (setupFee : ℕ) (cap : Polynomial ℕ) (u T target c : ℝ)
    (D : ℕ) : Prop :=
  n * L + b = D ∧
    Nat.card (Fin q → Word w) = 2 ^ (w * q) ∧
      target * D ≤ (w : ℝ) * q ∧
        0 < w ∧
          (∀ msg : Fin q → Word w,
              ∀ raw : Fin (k + 1) → List Bool,
                setupFee + (writeCommand (n := n) (b := b) tab keep msg).2 +
                    (readReports (n := n) (m := q) (b := b) tab keep ((n - q) / 2) raw).2 ≤
                  cap.eval D) ∧
            let enc := fun msg : Fin q → Word w =>
              (writeCommand (n := n) (b := b) tab keep msg).1
            let dec :=
              fun (os : Fin (k + 1) → C200.RegistrySurface.G (n * L + b)) (j : Fin q) =>
              (readReports (n := n) (m := q) (b := b) tab keep ((n - q) / 2)
                      (fun i => bitsOf (n * L + b) (os i).val)).1.get
                j
            ∀ msg : Fin q → Word w,
              ∀ m : ℕ,
                0 < m →
                  m ≤ n * L + b →
                    ∀ η : ℝ,
                      0 < η →
                        η ≤ 1 →
                          ∀ hold : ℝ≥0,
                            C200.P6Physical.streamExperiment u T hold
                                (C200.P6Physical.paperRead (n * L + b) m u T η) (k + 1)
                                (enc msg) (fun os => if dec os ≠ msg then 1 else 0) ≤
                              ENNReal.ofReal (Real.exp (-(D : ℝ))) +
                                  ENNReal.ofReal (Real.exp (-c * D)) +
                                2 * ((k : ℝ≥0∞) + 1) *
                                  ENNReal.ofReal (Real.exp (-((n * L + b + 2 : ℕ) : ℝ)))
/-- Combines sparse read operation, fair origin sample bounds, closed-hold properties and the
expected extra-attempt identity. -/
def OperatingAt (K D : ℕ) (u T : ℝ) : Prop :=
  C200.P6Physical.SparseOperatingAt K D u T ∧
    C200.P6Ideal.FairOriginAt D u T ∧
      C200.P6Physical.ClosedHoldAt D u T ∧ C200.P6Physical.ExtraAttemptsAt K D u T
/-- The natural-floor log ratio used for the additional report count from capacity `C` and rate
`r`. -/
def additionalReports (C r : ℝ) : ℕ :=
  ⌊Real.log (1 / (C - r)) / (-Real.log (Real.sqrt (1 - C ^ 2)))⌋₊
end C200.P6.Public
