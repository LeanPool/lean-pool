/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187CompactResolventHeat

/-! The exact positive spectral gap controls heat on the ground-ray complement. -/

@[expose] public section

open Module.End
open scoped ENNReal InnerProductSpace NNReal lp

namespace C187.PassB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On the complement of an actual resolvent eigenvector, the physical heat
decays at the lower energy bound of the remaining positive eigenspaces. -/
theorem compactResolventHeat_norm_le_of_complement_energy (R : H →L[ℝ] H)
    (hc : IsCompactOperator R) (hs : R.IsSymmetric) (s : ℝ) (t : ℝ≥0)
    {r₀ : ℝ} {u : H} (hu : R u = r₀ • u) (E : ℝ)
    (hGap : ∀ (r : ℝ) (v : H), 0 < r → v ≠ 0 → R v = r • v → ⟪v, u⟫_ℝ = 0 → E ≤ r⁻¹ - s)
    {x : H} (hx : ⟪x, u⟫_ℝ = 0) :
    ‖compactResolventHeat R hc hs s t x‖ ≤ Real.exp (-(t : ℝ) * E) * ‖x‖ := by
  classical
  let hsum := compactResolvent_isHilbertSum R hc hs
  let e := hsum.linearIsometryEquiv
  let C := Real.exp (-(t : ℝ) * E)
  have hC : 0 ≤ C := (Real.exp_pos _).le
  let S := compactResolventHeat R hc hs s t
  let g : resolventEigenspace R r₀ := ⟨u, mem_eigenspace_iff.2 hu⟩
  have heu : e u = lp.single 2 r₀ g :=
    e.eq_symm_apply.mp (hsum.linearIsometryEquiv_symm_apply_single g).symm
  have hEig (r : ℝ) : R (e x r : H) = r • (e x r : H) := mem_eigenspace_iff.mp (e x r).property
  have hOrth (r : ℝ) : ⟪(e x r : H), u⟫_ℝ = 0 := by
    by_cases hr : r = r₀
    · subst r
      have hInner := e.inner_map_map x u
      rw [heu, lp.inner_single_right] at hInner
      exact hInner.trans hx
    · have h := hs (e x r : H) u
      change ⟪R (e x r : H), u⟫_ℝ = ⟪(e x r : H), R u⟫_ℝ at h
      rw [hEig r, hu, real_inner_smul_left, real_inner_smul_right] at h
      exact (mul_eq_zero.mp (show (r - r₀) * ⟪(e x r : H), u⟫_ℝ = 0 by rw [sub_mul,
          h, sub_self])).resolve_left
        (sub_ne_zero.mpr hr)
  let f (r : ℝ) := resolventHeatWeight s t r • e x r
  have hPart (r : ℝ) : ‖f r‖ ≤ C * ‖e x r‖ := by
    by_cases hz : e x r = 0
    · simp [f, hz]
    by_cases hr : 0 < r
    · have hNZ : (e x r : H) ≠ 0 := fun h => hz (Subtype.ext h)
      have hExp : Real.exp (-((t : ℝ) * (r⁻¹ - s))) ≤ C := by
        apply Real.exp_le_exp.mpr
        rw [neg_mul]
        exact neg_le_neg (mul_le_mul_of_nonneg_left (hGap r _ hr hNZ (hEig r) (hOrth
            r)) t.coe_nonneg)
      change ‖resolventHeatWeight s t r • e x r‖ ≤ _
      rw [norm_smul, resolventHeatWeight, ite_eq_left hr, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_mul_of_nonneg_right hExp (norm_nonneg _)
    · simpa [f, resolventHeatWeight, hr] using mul_nonneg hC (norm_nonneg (e x r))
  let y : lp (fun r : ℝ => resolventEigenspace R r) 2 :=
    ⟨f, ((lp.memℓp (e x)).norm.const_smul C).mono hPart⟩
  have hSumX := hsum.hasSum_linearIsometryEquiv_symm (e x)
  rw [show hsum.linearIsometryEquiv.symm (e x) = x from e.symm_apply_apply x] at hSumX
  have hMap := hSumX.map S.toLinearMap.toAddMonoidHom S.continuous
  have hSumY := hsum.hasSum_linearIsometryEquiv_symm y
  have hSame : S x = e.symm y := by
    refine (hMap.congr_fun (fun r => ?_)).unique hSumY
    change (f r : H) = S (e x r : H)
    exact (compactResolventHeat_apply_eigenvector R hc hs s t (hEig r)).symm
  have hy : ‖y‖ ≤ ‖C • e x‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro r
    change ‖f r‖ ≤ ‖C • e x r‖
    exact (hPart r).trans_eq ((norm_smul C (e x r)).trans
      (congrArg (· * ‖e x r‖) (Real.norm_of_nonneg hC))).symm
  change ‖S x‖ ≤ C * ‖x‖
  rw [hSame, e.symm.norm_map]
  exact hy.trans_eq (by rw [norm_smul, Real.norm_of_nonneg hC, e.norm_map])

end C187.PassB
