/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! An operator with range in a closed sector inherits its spectral gap on the ambient space. -/

@[expose] public section

open scoped InnerProductSpace

namespace C187

/-- The sector bounds extend to the ambient Hilbert space by orthogonal projection. -/
theorem ambient_norm_and_gap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (S : Submodule ℝ H) [S.HasOrthogonalProjection] {R : H →L[ℝ] H}
    {u : H} (huS : u ∈ S) (hu : ‖u‖ = 1) {lam b : ℝ} (hlam : 0 ≤ lam) (hb : 0 ≤ b)
    (hR : R.IsSymmetric) (hRange : ∀ x, R x ∈ S) (hEigen : R u = lam • u)
    (hNorm : ∀ x ∈ S, ‖R x‖ ≤ lam * ‖x‖)
    (hGap : ∀ x ∈ S, ⟪u, x⟫_ℝ = 0 → ‖R x‖ ≤ b * ‖x‖) :
    ‖R‖ = lam ∧ ∀ x : H, ⟪u, x⟫_ℝ = 0 → ‖R x‖ ≤ b * ‖x‖ := by
  let P (x : H) : H := S.starProjection x
  have hPS (x : H) : P x ∈ S := (S.orthogonalProjectionOnto x).property
  have hPP (x : H) : ‖P x‖ ≤ ‖x‖ := S.norm_starProjection_apply_le x
  have hIP (v : H) (hv : v ∈ S) (x : H) : ⟪P x, v⟫_ℝ = ⟪x, v⟫_ℝ := by
    change ⟪(S.orthogonalProjectionOnto x : H), v⟫_ℝ = ⟪x, v⟫_ℝ
    exact S.inner_orthogonalProjectionOnto_eq_of_mem_right (⟨v, hv⟩ : S) x
  have hRP (x : H) : R (P x) = R x := by
    apply ext_inner_right (𝕜 := ℝ)
    intro y
    calc
      _ = ⟪P x, R y⟫_ℝ := hR _ _
      _ = ⟪x, R y⟫_ℝ := hIP _ (hRange y) _
      _ = _ := (hR _ _).symm
  have hUpper : ‖R‖ ≤ lam := by
    apply ContinuousLinearMap.opNorm_le_bound _ hlam
    intro x
    rw [← hRP x]
    exact (hNorm _ (hPS x)).trans (mul_le_mul_of_nonneg_left (hPP x) hlam)
  have hLower : lam ≤ ‖R‖ := by
    calc
      lam = ‖lam • u‖ := by rw [norm_smul, hu, Real.norm_eq_abs, abs_of_nonneg hlam, mul_one]
      _ = ‖R u‖ := congrArg norm hEigen.symm
      _ ≤ ‖R‖ * ‖u‖ := R.le_opNorm u
      _ = ‖R‖ := by rw [hu, mul_one]
  refine ⟨le_antisymm hUpper hLower, fun x hx ↦ ?_⟩
  have hPx : ⟪u, P x⟫_ℝ = 0 := by
    calc
      _ = ⟪P x, u⟫_ℝ := real_inner_comm (P x) u
      _ = ⟪x, u⟫_ℝ := hIP u huS x
      _ = ⟪u, x⟫_ℝ := real_inner_comm u x
      _ = 0 := hx
  rw [← hRP x]
  exact (hGap _ (hPS x) hPx).trans (mul_le_mul_of_nonneg_left (hPP x) hb)

end C187
