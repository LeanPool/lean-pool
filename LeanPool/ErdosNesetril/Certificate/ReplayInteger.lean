/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayBlock

/-! Accumulate each square block over integers with one common denominator. -/

@[expose] public section

namespace EN.Certificate

/-- Convert the rational square weight to an integer at the specified denominator. -/
def scaledWeight (den : ℕ) (sq : WeightedSquares) : ℤ :=
  sq.weight.num * ((den / sq.weight.den : ℕ) : ℤ)

private theorem scaledWeight_eq (den : ℕ) (sq : WeightedSquares) (h : sq.weight.den ∣ den) :
    (scaledWeight den sq : ℚ) = sq.weight * (den : ℚ) := by
  obtain ⟨k, hk⟩ := h
  simp only [scaledWeight, hk, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero sq.weight.den_nz),
    Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
  have hn : (sq.weight.den : ℚ) ≠ 0 := by exact_mod_cast sq.weight.den_nz
  calc
    _ = ((sq.weight.num : ℚ) / sq.weight.den) * ((sq.weight.den : ℚ) * k) := by field_simp
    _ = _ := by rw [Rat.num_div_den]

/-- The integer numerator of a matrix entry in the common scale of a block. -/
def replaySquareNumerator (block : CertificateBlock) (den i j : ℕ) : ℤ :=
  (block.squares.toList.map fun sq =>
    (sq.vectors.toList.map fun v => scaledWeight den sq * sparseCoefficient i v.toList *
      sparseCoefficient j v.toList).sum).sum

private theorem cast_int_list_sum {A : Type*} (xs : List A) (f : A → ℤ) :
    (((xs.map f).sum : ℤ) : ℚ) = (xs.map fun x => (f x : ℚ)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_list_mul {A : Type*} (xs : List A) (f : A → ℚ) (z : ℚ) :
    (xs.map f).sum * z = (xs.map fun x => f x * z).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, add_mul]

theorem replaySquareNumerator_eq (block : CertificateBlock) (den i j : ℕ)
    (hden : ∀ sq ∈ block.squares.toList, sq.weight.den ∣ den) :
    (replaySquareNumerator block den i j : ℚ) = replaySquareCoefficient block i j * (den : ℚ) := by
  rw [replaySquareNumerator, replaySquareCoefficient, cast_int_list_sum, sum_list_mul]
  congr 1
  apply List.map_congr_left
  intro sq hsq
  rw [cast_int_list_sum, sum_list_mul]
  congr 1
  apply List.map_congr_left
  intro v _
  rw [Int.cast_mul, Int.cast_mul, scaledWeight_eq _ _ (hden sq hsq)]
  ring

/-- Expand sparse integer coordinates into a dense vector starting at the given index. -/
def expandVectorFrom (offset : ℕ) : ℕ → List (ℕ × ℤ) → List ℤ
  | 0, _ => []
  | n + 1, [] => List.replicate (n + 1) 0
  | n + 1, (j, c) :: terms =>
    if offset = j then c :: expandVectorFrom (offset + 1) n terms
    else 0 :: expandVectorFrom (offset + 1) n ((j, c) :: terms)

/-- Expand an increasing list of nonzero entries in one pass. -/
def expandVector (n : ℕ) (v : List (ℕ × ℤ)) : List ℤ := expandVectorFrom 0 n v

private theorem expandVectorFrom_get {offset n k : ℕ} (v : List (ℕ × ℤ))
    (hv : v.Pairwise (fun a b => a.1 < b.1)) (hoffset : ∀ a ∈ v, offset ≤ a.1)
    (hk : k < n) :
    (expandVectorFrom offset n v)[k]? = some (sparseCoefficient (offset + k) v) := by
  induction n generalizing offset k v with
  | zero => omega
  | succ n ih =>
    cases v with
    | nil => simp [expandVectorFrom, hk, sparseCoefficient]
    | cons a v =>
      obtain ⟨j, c⟩ := a
      obtain ⟨ht, hs⟩ := List.pairwise_cons.mp hv
      have hhead := hoffset (j, c) (List.mem_cons_self ..)
      by_cases h : offset = j
      · subst j
        have htail : ∀ a ∈ v, offset + 1 ≤ a.1 := fun a ha => ht a ha
        simp only [expandVectorFrom, ↓reduceIte]
        cases k with
        | zero =>
          have hz : sparseCoefficient offset v = 0 := by
            unfold sparseCoefficient
            apply List.sum_eq_zero
            intro x hx
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            simp [ne_of_gt (ht a ha)]
          unfold sparseCoefficient at hz ⊢
          simp [hz]
        | succ k =>
          rw [List.getElem?_cons_succ, ih v hs htail (by omega)]
          simp [sparseCoefficient, Nat.add_right_comm, Nat.add_assoc]
      · have hnext : ∀ a ∈ (j, c) :: v, offset + 1 ≤ a.1 := by
          intro a ha
          rcases List.mem_cons.mp ha with rfl | ha
          · simp at hhead ⊢
            omega
          · have hh := ht a ha
            simp at hhead hh
            omega
        simp only [expandVectorFrom, ite_eq_right h]
        cases k with
        | zero =>
          have hz : sparseCoefficient offset ((j, c) :: v) = 0 := by
            unfold sparseCoefficient
            apply List.sum_eq_zero
            intro x hx
            obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
            have hlt := hnext a ha
            simp [show a.1 ≠ offset by omega]
          simp [hz]
        | succ k =>
          rw [List.getElem?_cons_succ, ih ((j, c) :: v) hv hnext (by omega)]
          rw [Nat.add_right_comm, Nat.add_assoc]

theorem expandVector_get (n : ℕ) (v : List (ℕ × ℤ))
    (hv : v.Pairwise (fun a b => a.1 < b.1)) (k : ℕ) (hk : k < n) :
    (expandVector n v)[k]? = some (sparseCoefficient k v) := by
  simpa [expandVector] using expandVectorFrom_get v hv (fun _ _ => Nat.zero_le _) hk

end EN.Certificate
