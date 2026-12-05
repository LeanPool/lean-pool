/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187SimpleTopBranch

/-! Separating a positive compact simple top eigenvalue from its complement. -/

@[expose] public section

open scoped InnerProductSpace

namespace C187.PassB.SimpleTop

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On the orthogonal complement of its simple top ray, the norm of a
positive compact symmetric operator is strictly smaller. -/
theorem exists_complement_norm_bound {R : H →L[ℝ] H} (hc : IsCompactOperator R)
    (hs : R.IsSymmetric) (hp : ∀ x : H, 0 ≤ ⟪R x, x⟫_ℝ) (hn : 0 < ‖R‖)
    {u : H} (hu : ‖u‖ = 1) (he : R u = ‖R‖ • u)
    (hSimple : ∀ x : H, R x = ‖R‖ • x → ∃ c : ℝ, x = c • u) :
    ∃ b : ℝ, 0 < b ∧ b < ‖R‖ ∧ ∀ x : H, ⟪u, x⟫_ℝ = 0 → ‖R x‖ ≤ b * ‖x‖ := by
  have hu_ne : u ≠ 0 := by intro h; simp [h] at hu
  let : Nontrivial H := ⟨⟨u, 0, hu_ne⟩⟩
  let Q := transverse u
  let S := Q.comp (R.comp Q)
  have hQsym : Q.IsSymmetric := by
    intro x y
    change ⟪transverse u x, y⟫_ℝ = ⟪x, transverse u y⟫_ℝ
    rw [transverse_apply, transverse_apply, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, ← real_inner_comm u x,
      mul_comm ⟪x, u⟫_ℝ]
  have hSsym : S.IsSymmetric := by
    intro x y
    change ⟪Q (R (Q x)), y⟫_ℝ = ⟪x, Q (R (Q y))⟫_ℝ
    rw [hQsym.apply_clm, hs.apply_clm, hQsym.apply_clm]
  have hSpositive (x : H) : 0 ≤ ⟪S x, x⟫_ℝ := by
    change 0 ≤ ⟪Q (R (Q x)), x⟫_ℝ
    rw [hQsym.apply_clm]
    exact hp (Q x)
  have hSc : IsCompactOperator S := (hc.comp_clm Q).clm_comp Q
  have hSle : ‖S‖ ≤ ‖R‖ := by
    apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
    intro x
    change ‖Q (R (Q x))‖ ≤ ‖R‖ * ‖x‖
    exact (transverse_le hu _).trans
      ((R.le_opNorm _).trans (mul_le_mul_of_nonneg_left (transverse_le hu x) (norm_nonneg _)))
  have hQfixed (x : H) (hx : ⟪u, x⟫_ℝ = 0) : Q x = x := by
    simp only [Q, transverse_apply, hx, zero_smul, sub_zero]
  have hSfixed (x : H) (hx : ⟪u, x⟫_ℝ = 0) : S x = R x := by
    change Q (R (Q x)) = R x
    rw [hQfixed x hx]
    apply hQfixed
    rw [← hs.apply_clm, he, real_inner_smul_left, hx, mul_zero]
  have hSlt : ‖S‖ < ‖R‖ := by
    refine lt_of_le_of_ne hSle ?_
    intro heq
    have hSn : 0 < ‖S‖ := by rwa [heq]
    obtain ⟨x, hx, hEig⟩ := exists_unit_top S hSc hSsym hSpositive hSn
    have hperp : ⟪u, x⟫_ℝ = 0 := by
      have h := inner_transverse hu (R (Q x))
      change ⟪u, S x⟫_ℝ = 0 at h
      rw [hEig, real_inner_smul_right] at h
      exact (mul_eq_zero.mp h).resolve_left hSn.ne'
    have hR : R x = ‖R‖ • x := by rwa [hSfixed x hperp, heq] at hEig
    obtain ⟨c, hc⟩ := hSimple x hR
    have hc0 : c = 0 := by
      simpa only [hc, real_inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
        using hperp
    simp only [hc, hc0, zero_smul, norm_zero, zero_ne_one] at hx
  refine ⟨(‖S‖ + ‖R‖) / 2, by linarith [norm_nonneg S], by linarith, ?_⟩
  intro x hx
  rw [← hSfixed x hx]
  exact (S.le_opNorm x).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))

end C187.PassB.SimpleTop
