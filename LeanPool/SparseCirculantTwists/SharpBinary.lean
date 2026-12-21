/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.SharpHamming

/-! The binary example attains the abelian bound at equality. -/

@[expose] public section

noncomputable section
namespace Twist.Sharp
variable {k m : ℕ} [NeZero m]

theorem jumps_binary (k : ℕ) :
    jumps 2 k = Finset.univ.image (fun i : Fin k => axis i (1 : ZMod 2)) := by
  ext u
  rw [mem_jumps, Finset.mem_image]
  constructor
  · rintro ⟨i, a, ha, rfl⟩
    have e : a = 1 := (show ∀ a : ZMod 2, a ≠ 0 → a = 1 by decide) a ha
    exact ⟨i, Finset.mem_univ _, by rw [e]⟩
  · rintro ⟨i, _, rfl⟩
    exact ⟨i, 1, one_ne_zero, rfl⟩

/-- The real Walsh mode supported on coordinate i. -/
def signMode (i : Fin k) (u : Cube 2 k) : ℝ := if u i = 0 then 1 else - 1

theorem signMode_ne_zero (i : Fin k) : signMode i ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [signMode] at this

theorem signMode_flip (i : Fin k) (u : Cube 2 k) :
    signMode i (u - axis i 1) = -signMode i u := by
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) (u i) with h | h <;>
    simp [signMode, h]

theorem signMode_sum (i : Fin k) : ∑ u, signMode i u = 0 := by
  have he : ∑ u, signMode i u = -∑ u, signMode i u := by
    rw [← Finset.sum_neg_distrib]
    symm
    refine Fintype.sum_equiv (Equiv.subRight (axis i 1)) _ _ fun u => ?_
    exact (signMode_flip _ _).symm
  linarith

private theorem binary_cos {χ : Cube 2 k →+ ZMod m} {i : Fin k}
    (hi : χ (axis i 1) ≠ 0) : Real.cos (charAngle χ (axis i 1)) = -1 := by
  let a := χ (axis i 1)
  have e : -a = a := by
    unfold a
    rw [← map_neg, ← axis_neg, show - (1 : ZMod 2) = 1 by decide]
  have he := ZMod.neg_val a
  rw [e, ite_eq_right hi] at he
  have ht : a.val < m := a.val_lt
  have hv : 2 * (a.val : ℝ) = m := by exact_mod_cast (show 2 * a.val = m by omega)
  have hm : (m : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have h : charAngle χ (axis i 1) = Real.pi := by
    change 2 * Real.pi * (a.val : ℝ) / m = _
    rw [div_eq_iff hm, ← hv]
    ring
  rw [h, Real.cos_pi]

/-- Pointwise weighted-Laplacian eigenvalue, in the energy sign convention. -/
theorem binary_eigenvalue {χ : Cube 2 k →+ ZMod m} {i : Fin k}
    (hi : χ (axis i 1) ≠ 0) (u : Cube 2 k) :
    (∑ v ∈ (cayley (jumps 2 k)).neighborFinset u,
      Real.cos (charAngle χ u - charAngle χ v) * (signMode i u - signMode i v)) =
      -2 * signMode i u := by
  rw [neighbor_sum, Finset.sum_eq_single (axis i 1)]
  · rw [signMode_flip]
    have h : Real.cos (charAngle χ u - charAngle χ (u - axis i 1)) = -1 := by
      unfold charAngle
      rw [periodic_sub _ Real.cos_add_two_pi, ← map_sub, sub_sub_cancel]
      exact binary_cos hi
    rw [h]
    ring
  · intro a ha hne
    rw [jumps_binary] at ha
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ha
    have hji : i ≠ j := fun e => hne (by rw [e])
    simp [signMode, axis_ne hji]
  · exact fun h => (h (mem_jumps.mpr ⟨i, 1, one_ne_zero, rfl⟩)).elim

omit [NeZero m] in
theorem binary_active {χ : Cube 2 k →+ ZMod m} (hχ : χ ≠ 0) :
    ∃ i, χ (axis i 1) ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_active hχ
  refine ⟨i, fun h => hi ?_⟩
  apply AddMonoidHom.ext
  intro a
  change χ (axis i a) = 0
  rcases (show ∀ a : ZMod 2, a = 0 ∨ a = 1 by decide) a with ha | ha
  · simp [ha]
  · rwa [ha]

/-- At equality in the abelian size bound there need not be a stable
nontrivial character. Here every nontrivial character has a negative mode. -/
theorem hypercube (k : ℕ) :
    (cayley (jumps 2 k)).Connected ∧ (cayley (jumps 2 k)).degree 0 = k ∧
      Fintype.card (Cube 2 k) = 2 ^ k ∧
      ((cayley (jumps 2 k)).degree 0 : ℝ) = Real.logb 2 (Fintype.card (Cube 2 k)) ∧
      ∀ χ : Cube 2 k →+ ZMod (Fintype.card (Cube 2 k)), χ ≠ 0 →
        field (cayley (jumps 2 k)) (charAngle χ) = 0 ∧ ¬CharStable (jumps 2 k) χ := by
  refine ⟨connected, by simp [degree], card, ?_,
    fun χ hχ => ⟨char_equilibrium _ _, hamming_no_stable hχ⟩⟩
  rw [degree, card, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one
    (by norm_num : (1 : ℝ) < 2)]
  norm_num

end Twist.Sharp
