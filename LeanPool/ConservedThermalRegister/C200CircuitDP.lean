/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200BitMAC

/-! # Gate-metered dense convolution on the actual finite physical report grid -/

@[expose] public section

namespace C200.Coding.InnerBits
open Finset
variable {G X : Type*} [AddCommGroup G] [Fintype X]

/-- A register bank implements an existing integer DP table, coordinatewise
modulo the chosen wide power of two, with an actual per-register storage limit. -/
def Represents (h : ℕ) {N : ℕ} (v : Vector (List Bool) N) (q : Vector ℕ N) : Prop :=
  ∀ i : Fin N, Nat.ModEq (2 ^ h) (value v[i]) q[i] ∧ v[i].length ≤ h

/-- Convolve one specific raw-site digit using only bounded Boolean
multiply-accumulates: every state receives its own computed register. -/
def bitStep (A : Alphabet G) (h : ℕ) (xs : List X) (a : X → List Bool) (s : X → G)
    (v : Vector (List Bool) A.size) : Vector (List Bool) A.size × ℕ :=
  let cells :=
    Vector.ofFn fun i : Fin A.size => dotBits h a (fun x => v[A.index (A.label i - s x)]) xs
  (cells.map Prod.fst, ∑ i : Fin A.size, cells[i].2)

/-- Actual row/table equality and a bit bound for the scalar convolution;
address generation is separate, so not billed here as a Boolean product. -/
theorem bitStep_spec (A : Alphabet G) (h : ℕ) (xs : List X)
    (enum : ∀ f : X → ℕ, (xs.map f).sum = ∑ x, f x) (a : X → List Bool) (av : X → ℕ)
    (ha : ∀ x, Nat.ModEq (2 ^ h) (value (a x)) (av x) ∧ (a x).length ≤ h) (s : X → G)
    (v : Vector (List Bool) A.size) (q : Vector ℕ A.size) (rel : Represents h v q) :
    Represents h (bitStep A h xs a s v).1 (numStep A av s q) ∧
      (bitStep A h xs a s v).2 ≤ A.size * (xs.length * macPrice h) :=
  by
  let B := fun (i : Fin A.size) x => v[A.index (A.label i - s x)]
  have one (i : Fin A.size) :=
    dotBits_spec h a (B i) (fun x => (ha x).2) (fun x => (rel (A.index (A.label i - s x))).2)
      xs
  constructor
  · intro i
    have E :
      Nat.ModEq (2 ^ h) ((xs.map fun x => value (a x) * value (B i x)).sum)
        ((xs.map fun x => av x * q[A.index (A.label i - s x)]).sum) :=
      by
      clear one enum
      induction xs with
      | nil => rfl
      | cons x l ih =>
        simp only [List.map_cons, List.sum_cons]
        exact ((ha x).1.mul (rel _).1).add ih
    rw [enum (fun x => av x * q[A.index (A.label i - s x)])] at E
    simpa [bitStep, numStep, B] using And.intro ((one i).1.trans E) (one i).2.1
  · have cc := sum_le_sum (s := univ) (fun (i : Fin A.size) _ => (one i).2.2)
    simpa [bitStep, B] using cc

/-- A site has R independently tabulated signed scalar coordinates; advance
their bounded register banks in the same order as the physical loop. -/
def bitBatch (A : Alphabet G) (h : ℕ) (xs : List X) :
    (R : ℕ) →
      (Fin R → X → List Bool) →
        (Fin R → X → G) → (Vector (List Bool) A.size × ℕ) → (Vector (List Bool) A.size × ℕ)
  | 0, _, _, v => v
  | m + 1, a, s, v =>
    let p := bitBatch A h xs m (a ∘ Fin.castSucc) (s ∘ Fin.castSucc) v
    let q := bitStep A h xs (a (Fin.last m)) (s (Fin.last m)) p.1
    (q.1, p.2 + q.2)

/-- A complete site consumes at most R full bit-arithmetic rows. -/
theorem bitBatch_spec (A : Alphabet G) (h : ℕ) (xs : List X)
    (enum : ∀ f : X → ℕ, (xs.map f).sum = ∑ x, f x) (R : ℕ) (a : Fin R → X → List Bool)
    (av : Fin R → X → ℕ)
    (ha : ∀ j x, Nat.ModEq (2 ^ h) (value (a j x)) (av j x) ∧ (a j x).length ≤ h)
    (s : Fin R → X → G) (v : Vector (List Bool) A.size × ℕ) (q : Vector ℕ A.size)
    (rr : Represents h v.1 q) :
    Represents h (bitBatch A h xs R a s v).1 (numBatch A R av s q) ∧
      (bitBatch A h xs R a s v).2 ≤ v.2 + R * (A.size * (xs.length * macPrice h)) :=
  by
  induction R with
  | zero => simpa [bitBatch, numBatch] using rr
  | succ R
    ih =>
    obtain ⟨rel, work⟩ :=
      ih (a ∘ Fin.castSucc) (av ∘ Fin.castSucc) (fun j => ha j.castSucc) (s ∘ Fin.castSucc)
    obtain ⟨next, more⟩ :=
      bitStep_spec A h xs enum (a (Fin.last R)) (av (Fin.last R)) (ha (Fin.last R)) _ _ _ rel
    refine ⟨next, ?_⟩
    simp only [bitBatch, Nat.add_mul, one_mul]; omega

/-- Eager L-site dyadic table of bit registers; the cost accumulates actual
operand-dependent traversal work rather than charging unit-cost arithmetic. -/
def bitDP [DecidableEq G] (A : Alphabet G) (h : ℕ) (xs : List X) (R : ℕ)
    (a : Fin R → X → List Bool) (s : ℕ → Fin R → X → G) : ℕ → Vector (List Bool) A.size × ℕ
  | 0 => (Vector.ofFn (fun i => if A.label i = 0 then [true] else []), 0)
  | t + 1 => bitBatch A h xs R a (s t) (bitDP A h xs R a s t)

/-- Native numerator semantics, per-register width and total Boolean
multiply-accumulate work for the entire multi-dimensional DP. -/
theorem bitDP_spec [DecidableEq G] (A : Alphabet G) {h : ℕ} (pos : 0 < h) (xs : List X)
    (enum : ∀ f : X → ℕ, (xs.map f).sum = ∑ x, f x) (R : ℕ) (a : Fin R → X → List Bool)
    (av : Fin R → X → ℕ)
    (ha : ∀ j x, Nat.ModEq (2 ^ h) (value (a j x)) (av j x) ∧ (a j x).length ≤ h)
    (s : ℕ → Fin R → X → G) (L : ℕ) :
    Represents h (bitDP A h xs R a s L).1 (numDP A R av s L) ∧
      (bitDP A h xs R a s L).2 ≤ L * (R * (A.size * (xs.length * macPrice h))) :=
  by
  induction L with
  | zero =>
    refine ⟨fun i => ?_, by simp [bitDP]⟩
    by_cases e : A.label i = 0 <;> simp [bitDP, numDP, e, value, Nat.ModEq]; omega
  | succ L ih =>
    obtain ⟨r, c⟩ := bitBatch_spec A h xs enum R a av ha (s L) _ _ ih.1
    refine ⟨r, ?_⟩
    change (bitBatch A h xs R a (s L) (bitDP A h xs R a s L)).2 ≤ _
    rw [Nat.add_mul, one_mul]; omega

end C200.Coding.InnerBits
