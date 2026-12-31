/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Integral block coordinates for a signed six-state join

Statement only. The ground set is the ordered type Fin n, including n = 0.
The source has eight local words, six of them legal. A target coordinate
consists of a mask D and a triple (E,B,C). All identities below compare
integer arrays on their full ambient domains. Clean and Admissible constrain
only net coefficients. The two direct source products do not use the block
transform, and the inverse is an explicit inclusion-exclusion sum.

The final proposition is BlockTransformSpec. Its individual conjuncts are
available separately for proofs against other implementations.
-/

@[expose] public section
namespace ClosureBlockSpec

/-- A three-bit word encoded by an integer from zero through seven. -/
abbrev Word := Fin 8
/-- The Boolean indicator of a subset of the n ordered positions. -/
abbrev Mask (n : Nat) := Fin n → Bool
/-- An assignment of a three-bit word to each of the n positions. -/
abbrev Bag (n : Nat) := Fin n → Word
/-- Integer coefficients on all bags, including those with illegal words. -/
abbrev Table (n : Nat) := Bag n → Int

/-- A triple of masks E, B and C with validity tested separately for each domain D. -/
structure Block (n : Nat) where
  /-- The exterior mask E, disjoint from D whenever the block is valid. -/
  e : Mask n
  /-- The mask B for row P inside D, allowed to overlap C in a valid block. -/
  b : Mask n
  /-- The mask C for row Q inside D, allowed to overlap B in a valid block. -/
  c : Mask n

/-- Integer coefficients for every domain mask and block, including invalid pairs. -/
abbrev Family (n : Nat) := Mask n → Block n → Int

variable {n : Nat}

/-! ## Finite summation domains -/

/-- Test whether a Boolean predicate holds at every position. -/
def every (p : Fin n → Bool) := (List.finRange n).all p
/-- Sum a natural-number-valued function over all n positions. -/
def total (p : Fin n → Nat) := ((List.finRange n).map p).sum
/-- Sum an integer-valued function over a list, counting repeated entries. -/
def isum {α : Type} (xs : List α) (f : α → Int) := (xs.map f).sum
/-- Encode true as one and false as zero. -/
def bit (b : Bool) : Nat := if b then 1 else 0
/-- The number of positions selected by a mask. -/
def card (X : Mask n) := total (fun i => bit (X i))
/-- The mask of the union of two subsets. -/
def cup (X Y : Mask n) : Mask n := fun i => X i || Y i

/-- Place a word at position zero and shift each old word one position to the right. -/
def prepend (a : Word) (x : Bag n) : Fin (n+1) → Word
  | ⟨0, _⟩ => a
  | ⟨i+1, hi⟩ => x ⟨i, Nat.lt_of_succ_lt_succ hi⟩

/-- List all bags of length m exactly once, including the empty bag when m is zero. -/
def bags : (m : Nat) → List (Bag m)
  | 0 => [fun _ => 0]
  | m+1 => (List.finRange 8).flatMap (fun a => (bags m).map (prepend a))

/-- Clear position i of a mask and leave the other bits unchanged. -/
def off (i : Fin n) (X : Mask n) : Mask n := fun j => if j = i then false else X j

/-- Each direction either retains the bit or clears a present bit. -/
def down : List (Fin n) → Mask n → List (Mask n)
  | [], X => [X]
  | i :: dirs, X => if X i then down dirs X ++ down dirs (off i X) else down dirs X

/-- List each submask of X exactly once, including the empty mask and X itself. -/
def subsets (X : Mask n) := down (List.finRange n) X

/-! ## The two source products, with words in the order (A,P,Q) -/

/-- Read the high bit of a word as the source bit A. -/
def A (w : Word) : Bool := decide (4 ≤ w.val)
/-- Read the middle bit of a word as the source row bit P. -/
def B (w : Word) : Bool := decide (w.val / 2 % 2 = 1)
/-- Read the low bit of a word as the source row bit Q. -/
def C (w : Word) : Bool := decide (w.val % 2 = 1)

/-- Encode three Boolean values as a word in order from high bit to low bit. -/
def word (a b c : Bool) : Word :=
  if a then
    if b then (if c then 7 else 6) else (if c then 5 else 4)
  else
    if b then (if c then 3 else 2) else (if c then 1 else 0)

/-- Pack the masks U, P and Q into the high, middle and low bits at each position. -/
def pack (U P Q : Mask n) : Bag n := fun i => word (U i) (P i) (Q i)
/-- Extract the first source mask A from the high bits of a bag. -/
def rowsA (x : Bag n) : Mask n := fun i => A (x i)
/-- Extract the source row P from the middle bits of a bag. -/
def rowsP (x : Bag n) : Mask n := fun i => B (x i)
/-- Extract the source row Q from the low bits of a bag. -/
def rowsQ (x : Bag n) : Mask n := fun i => C (x i)
/-- Test that no position has word 001 or 110. -/
def legal (x : Bag n) := every (fun i => (x i != 1) && (x i != 6))
/-- A table is clean if its net coefficient vanishes at every illegal bag. -/
def Clean (f : Table n) : Prop := ∀ x, f x ≠ 0 → legal x = true
/-- Test whether two bags agree at every position. -/
def hit (x y : Bag n) := every (fun i => x i == y i)

/-- Take the bitwise union of two bags without testing legality or folding. -/
def joined (x y : Bag n) : Bag n := fun i =>
  word (A (x i) || A (y i)) (B (x i) || B (y i)) (C (x i) || C (y i))

/-- Test disjointness of the two P masks and of the two Q masks, with no test on A. -/
def compatible (x y : Bag n) :=
  every (fun i => !((B (x i) && B (y i)) || (C (x i) && C (y i))))

/-- Test whether the two first source masks are disjoint. -/
def disjointA (x y : Bag n) := every (fun i => !(A (x i) && A (y i)))

/-- A pair is inverted when its left position is strictly larger. -/
def I (X Y : Mask n) : Int :=
  (-1 : Int) ^ total (fun i : Fin n => total (fun j : Fin n =>
    if j.val < i.val then bit (X i && Y j) else 0))

/-- Multiply the inversion signs of the P masks and the Q masks in operand order. -/
def sourceSign (x y : Bag n) := I (rowsP x) (rowsP y) * I (rowsQ x) (rowsQ y)

/-- Fold every occurrence of 110 into 010. -/
def rho (x : Bag n) : Bag n := fun i => if x i = 6 then 2 else x i

/-- Ordinary union in the first set, followed by the fold. Every pair
that lands at u contributes, including pairs from distinct preimages. -/
def star (f g : Table n) : Table n := fun u =>
  isum (bags n) (fun x => isum (bags n) (fun y =>
    if compatible x y && hit (rho (joined x y)) u
    then f x * g y * sourceSign x y else 0))

/-- The requested disjoint union tests legality before any folding. -/
def want (f g : Table n) : Table n := fun u =>
  isum (bags n) (fun x => isum (bags n) (fun y =>
    if (compatible x y && (disjointA x y && legal (joined x y))) && hit (joined x y) u
    then f x * g y * sourceSign x y else 0))

/-! ## Valid blocks, the direct transform and the target product -/

/-- E lies outside D. Both B and C lie inside D and may overlap. -/
def valid (D : Mask n) (p : Block n) : Bool :=
  every (fun i => !((D i && p.e i) || (!(D i) && p.b i) || (!(D i) && p.c i)))

/-- A family is admissible if every invalid coordinate has net coefficient zero. -/
def Admissible (F : Family n) : Prop := ∀ D p, F D p ≠ 0 → valid D p = true

/-- The three bits here encode E,B,C. The source legality test does not apply. -/
def unpack (x : Bag n) : Block n := ⟨rowsA x, rowsP x, rowsQ x⟩
/-- List all triples of masks exactly once, without restricting them to a domain. -/
def blocks (m : Nat) : List (Block m) := (bags m).map unpack
/-- Test whether two blocks have equal E, B and C masks. -/
def blockHit (p q : Block n) := hit (pack p.e p.b p.c) (pack q.e q.b q.c)
/-- Multiply the inversion signs for the ordered mask pairs (B, E) and (C, E). -/
def phase (p : Block n) := I p.b p.e * I p.c p.e

/-- At a valid coordinate the first mask ranges over all
subsets of D. On clean inputs the illegal source terms vanish. -/
def transform (f : Table n) : Family n := fun D p =>
  if valid D p then
    phase p * isum (subsets D) (fun U => f (pack U (cup p.b p.e) (cup p.c p.e)))
  else 0

/-- Take the union of corresponding masks in two blocks. -/
def merge (p q : Block n) : Block n := ⟨cup p.e q.e, cup p.b q.b, cup p.c q.c⟩

/-- Test disjointness separately for each of the three pairs of corresponding masks. -/
def can (p q : Block n) := every (fun i =>
  !((p.e i && q.e i) || (p.b i && q.b i) || (p.c i && q.c i)))

/-- The crossing exponent is required without a parity hypothesis. -/
def blockSign (p q : Block n) : Int :=
  I p.b q.b * I p.c q.c * (-1 : Int) ^ (card p.e * (card q.b + card q.c))

/-- The direct product acts independently at each D. For admissible
families only valid factors have nonzero coefficients. -/
def blockMul (F G : Family n) : Family n := fun D u =>
  isum (blocks n) (fun p => isum (blocks n) (fun q =>
    if can p q && blockHit (merge p q) u
    then F D p * G D q * blockSign p q else 0))

/-- The table with coefficient one at the all-zero bag and zero elsewhere. -/
def oneTable (m : Nat) : Table m := fun x => if hit (fun _ => 0) x then 1 else 0

/-- At each domain, the coefficient is one for three empty masks and zero otherwise. -/
def oneFamily (m : Nat) : Family m := fun _ u =>
  if blockHit ⟨fun _ => false, fun _ => false, fun _ => false⟩ u then 1 else 0

/-! ## The explicit integer inverse -/

/-- A can vary only where the two full rows agree. -/
def freePart (P Q U : Mask n) : Mask n := fun i => (P i == Q i) && U i

/-- D_X is the union of the row symmetric difference and X. -/
def domain (P Q X : Mask n) : Mask n := fun i => !(P i == Q i) || X i

/-- Outside D_X the full rows coincide, so the exterior can be read from P. -/
def projectRows (D P Q : Mask n) : Block n :=
  ⟨fun i => !(D i) && P i, fun i => D i && P i, fun i => D i && Q i⟩

/-- The number of positions in Y but not in X. -/
def gap (Y X : Mask n) : Nat :=
  ((List.finRange n).filter (fun i => Y i && !(X i))).length

/-- For each X contained in the free part Y, remove the
phase and use the sign with exponent |Y ∖ X|. Extend by zero off H. -/
def inverse (F : Family n) : Table n := fun x =>
  if legal x then
    let P := rowsP x
    let Q := rowsQ x
    let Y := freePart P Q (rowsA x)
    isum (subsets Y) (fun X =>
      let D := domain P Q X
      let p := projectRows D P Q
      (-1 : Int) ^ gap Y X * (phase p * F D p))
  else 0

/-! ## Reconstruction, including the cut after each inverse -/

/-- Retain only coefficients whose first mask A has cardinality d. -/
def cut (d : Nat) (f : Table n) : Table n := fun x =>
  if card (rowsA x) = d then f x else 0

/-- Transform the tables, multiply the resulting families and apply the inverse. -/
def viaBlocks (f g : Table n) : Table n := inverse (blockMul (transform f) (transform g))

/-- After inverting the block product of rank i and rank j slices, keep only rank i plus j. -/
def layer (i j : Nat) (f g : Table n) : Table n :=
  cut (i+j) (viaBlocks (cut i f) (cut j g))

/-- Sum the reconstructed layers over all ordered input rank pairs from zero to n. -/
def rankedViaBlocks (f g : Table n) : Table n := fun u =>
  isum (List.finRange (n+1)) (fun i =>
    isum (List.finRange (n+1)) (fun j => layer i.val j.val f g u))

/-! ## Independent statements -/

/-- Certify the domains of all nontrivial sums, including the empty bag. -/
def Domains : Prop :=
  ∀ n : Nat,
    ((bags n).Nodup ∧ ∀ x, x ∈ bags n) ∧
    ((blocks n).Nodup ∧ ∀ p, p ∈ blocks n) ∧
    (∀ X : Mask n, (subsets X).Nodup ∧
      ∀ Y : Mask n, Y ∈ subsets X ↔ ∀ i, Y i = true → X i = true)

/-- The two inverse identities compare full arrays with their prescribed
zero extensions. The right inverse quantifies over every admissible family. -/
def TwoSided : Prop :=
  ∀ n : Nat,
    (∀ f : Table n, Clean f → Admissible (transform f) ∧ inverse (transform f) = f) ∧
    (∀ F : Family n, Admissible F → Clean (inverse F) ∧ transform (inverse F) = F)

/-- Integer linearity, both units, closure and associativity. -/
def AlgebraLaws : Prop :=
  ∀ n : Nat,
    (∀ (a : Int) (f g : Table n), Clean f → Clean g →
      transform (fun x => a * f x + g x) = (fun D p => a * transform f D p + transform g D p)) ∧
    Clean (oneTable n) ∧ Admissible (oneFamily n) ∧ transform (oneTable n) = oneFamily n ∧
    (∀ F : Family n, Admissible F →
      blockMul (oneFamily n) F = F ∧ blockMul F (oneFamily n) = F) ∧
    (∀ f : Table n, Clean f → star (oneTable n) f = f ∧ star f (oneTable n) = f) ∧
    (∀ F G : Family n, Admissible F → Admissible G → Admissible (blockMul F G)) ∧
    (∀ f g : Table n, Clean f → Clean g → Clean (star f g)) ∧
    (∀ F G H : Family n, Admissible F → Admissible G → Admissible H →
      blockMul (blockMul F G) H = blockMul F (blockMul G H)) ∧
    (∀ f g h : Table n, Clean f → Clean g → Clean h →
      star (star f g) h = star f (star g h))

/-- The product without rank extraction recovers the folded union. -/
def ProductRecovery : Prop :=
  ∀ n : Nat, ∀ f g : Table n, Clean f → Clean g →
    transform (star f g) = blockMul (transform f) (transform g) ∧
    viaBlocks f g = star f g

/-- The layer identity and its sum over all rank pairs, on every ambient coefficient. -/
def RankRecovery : Prop :=
  ∀ n : Nat, ∀ f g : Table n, Clean f → Clean g →
    (∀ i j : Nat, layer i j f g = want (cut i f) (cut j g)) ∧
    rankedViaBlocks f g = want f g

/-- The domain, inverse, algebra and two product recovery laws of the block transform. -/
def BlockTransformSpec : Prop :=
  Domains ∧ TwoSided ∧ AlgebraLaws ∧ ProductRecovery ∧ RankRecovery

end ClosureBlockSpec
end
