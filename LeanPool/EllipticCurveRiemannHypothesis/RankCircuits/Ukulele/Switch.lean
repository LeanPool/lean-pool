/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Square.RowHt

/-! # Products and powers of switch matrices -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Uke

open Matrix
variable (K : Type) [Field K] (n : ℕ)

open scoped Classical in
/-- Truncated shift. -/
def switch (k : ℕ) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if i.val = j.val + k then 1 else 0

open scoped Classical in
theorem switch_mul [Fintype (Fin n)] (k l : ℕ) :
    switch K n k * switch K n l = switch K n (l+k) := by
  ext i j
  simp only [Matrix.mul_apply, switch, of_apply]
  split
  next e =>
    let a : Fin n := ⟨j.val + l, by omega⟩
    rw [Finset.sum_eq_single a]
    · simp [e,a,Nat.add_assoc]
    · intro b _ h
      have : b.val ≠ j.val + l := fun q => h (Fin.ext q)
      simp [this]
    · simp
  · apply Finset.sum_eq_zero
    intro a _
    split_ifs <;> simp; omega

open scoped Classical in
theorem switch_pow [Fintype (Fin n)] [DecidableEq (Fin n)] (k : ℕ) :
    (switch K n 1)^k = switch K n k := by
  induction k with
  | zero =>
    ext; simp [switch,Matrix.one_apply,Fin.ext_iff]
  | succ k ih =>
    rw [pow_succ',ih,switch_mul]

open scoped Classical in
theorem switch_vanish :
    switch K n n = 0 := by
  ext; simp [switch]; omega

open scoped Classical in
theorem switch_reverse [Fintype (Fin n)] [DecidableEq (Fin n)] (k : ℕ) (i j : Fin n)
    (h : j.val + k < n) :
    ((switch K n k)ᵀ * switch K n k) i j = (1 : Matrix (Fin n) (Fin n) K) i j := by
  simp only [Matrix.mul_apply,switch,transpose_apply,of_apply]
  rw [Finset.sum_eq_single ⟨_,h⟩]
  · simp [Matrix.one_apply,Fin.ext_iff,eq_comm]
  · intro a _ e
    simp [show a.val ≠ j.val+k from fun q => e (Fin.ext q)]
  · simp

variable [NumberField K]

open scoped Classical in
private theorem guarded (A : Matrix (Fin n) (Fin n) K)
    (p : Fin n → Fin n → Prop)
    (u : ∀ i j l, p i j → p i l → j = l)
    (r : ∀ i j, A i j = if p i j then 1 else 0) :
    Integral A ∧ rowHt A ≤ 0 := by
  constructor
  · intro i j
    rw [r]
    split
    · exact isIntegral_one
    · exact isIntegral_zero
  refine rowHt_le.mpr ⟨le_rfl,fun σ i => ?_⟩
  simp only [Real.exp_zero]
  by_cases h : ∃ j, p i j
  · obtain ⟨j,h⟩ := h
    rw [Finset.sum_eq_single j]
    · simp [r,h]
    · intro l _ e
      simp [r,show ¬p i l from fun g => e (u i l j g h)]
    · simp
  · push Not at h; simp [r,h]

open scoped Classical in
theorem switch_ok (k : ℕ) : Integral (switch K n k) ∧ rowHt (switch K n k) ≤ 0 :=
  guarded K n _ (fun i j => i.val = j.val+k) (by intros; omega) (by intros; simp [switch])

open scoped Classical in
theorem reverse_ok (k : ℕ) : Integral (switch K n k)ᵀ ∧ rowHt (switch K n k)ᵀ ≤ 0 :=
  guarded K n _ (fun i j => j.val = i.val+k) (by intros; omega) (by intros; simp [switch])

end OAI.NumberTheory.RankCircuits.Square.Uke
