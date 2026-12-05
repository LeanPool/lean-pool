/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187ProjectedHeatModeIntegral
public import LeanPool.C187.C187CompactResolventHeatSymmetry

/-! Modal readback for the weak reduced inverse, including the zero
eigenspace of the ambient shifted resolvent. -/

@[expose] public section

open InnerProductSpace Module.End
open scoped InnerProductSpace NNReal

namespace C187.PassB

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem eq_of_inner_resolvent_modes (R : H →L[ℝ] H)
    (hc : IsCompactOperator R) (hs : R.IsSymmetric) {x y : H}
    (h : ∀ (r : ℝ) (v : H), R v = r • v → ⟪x, v⟫_ℝ = ⟪y, v⟫_ℝ) : x = y := by
  have hx : x - y ∈ (⨅ r : ℝ, (resolventEigenspace R r)ᗮ) := by
    rw [Submodule.mem_iInf]
    intro r
    rw [Submodule.mem_orthogonal']
    intro v hv
    rw [inner_sub_left, h r v (mem_eigenspace_iff.mp hv), sub_self]
  rw [Submodule.iInf_orthogonal,
    ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hc hs] at hx
  simpa only [Submodule.mem_bot, sub_eq_zero] using hx

theorem graph_dual_projected_heat_mode_of_weak
    (J : F →L[ℝ] H) (hJ : Function.Injective J) (T : H →L[ℝ] F)
    (R : H →L[ℝ] H) (hc : IsCompactOperator R) (hs : R.IsSymmetric) (hR : R = J.comp T)
    (s E : ℝ) (hES : 0 < E + s) (g u : H) (hg : R g = (E + s)⁻¹ • g)
    (f : StrongDual ℝ F) (c : ℝ)
    (hWeak : ∀ v : H,
      f (T v) - c * ⟪g, R v⟫_ℝ = ⟪u, v⟫_ℝ - (E + s) * ⟪u, R v⟫_ℝ)
    (t : ℝ≥0) (L : H →L[ℝ] F) (D : StrongDual ℝ F →L[ℝ] H)
    (hL : J.comp L = compactResolventHeat R hc hs s t)
    (hD : ∀ f' v, ⟪D f', v⟫_ℝ = f' (L v))
    (r : ℝ) (v : H) (hv : R v = r • v) :
    ⟪Real.exp ((t : ℝ) * E) • D f - c • g, v⟫_ℝ =
      if 0 < r then (r⁻¹ - s - E) * Real.exp (-((t : ℝ) * (r⁻¹ - s - E))) * ⟪u, v⟫_ℝ
      else 0 := by
  let S := compactResolventHeat R hc hs s t
  have hSg : S g = Real.exp (-((t : ℝ) * E)) • g := by
    have ht := compactResolventHeat_apply_positive_eigenvector R hc hs s t (inv_pos.mpr hES) hg
    simpa only [inv_inv, add_sub_cancel_right] using ht
  have hSsym := compactResolventHeat_isSymmetric R hc hs s t
  have hExpCancel : Real.exp ((t : ℝ) * E) * Real.exp (-((t : ℝ) * E)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hCommon : ⟪Real.exp ((t : ℝ) * E) • D f - c • g, v⟫_ℝ =
      Real.exp ((t : ℝ) * E) * (f (L v) - c * ⟪g, S v⟫_ℝ) := by
    have heq : ⟪g, S v⟫_ℝ = Real.exp (-((t : ℝ) * E)) * ⟪g, v⟫_ℝ := by
      have he := hSsym g v
      change ⟪S g, v⟫_ℝ = ⟪g, S v⟫_ℝ at he
      rw [← he, hSg, real_inner_smul_left]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hD, heq]
    calc
      _ = Real.exp ((t : ℝ) * E) * f (L v) -
          c * ((Real.exp ((t : ℝ) * E) * Real.exp (-((t : ℝ) * E))) * ⟪g, v⟫_ℝ) := by
        rw [hExpCancel, one_mul]
      _ = _ := by ring
  rw [hCommon]
  by_cases hr : 0 < r
  · simp only [hr, ite_true]
    let e := r⁻¹ - s
    let m := Real.exp (-((t : ℝ) * e))
    have hSv : S v = m • v := compactResolventHeat_apply_positive_eigenvector R hc hs s t hr hv
    have hJL : J (L v) = S v := by exact congrArg (fun P : H →L[ℝ] H => P v) hL
    have hJT : J (T v) = r • v := by
      have h := congrArg (fun P : H →L[ℝ] H => P v) hR
      exact h.symm.trans hv
    have hLv : L v = (m * r⁻¹) • T v := hJ (by
      rw [hJL, hSv, J.map_smul, hJT, smul_smul, mul_assoc, inv_mul_cancel₀ hr.ne', mul_one])
    have hv' := hWeak v
    rw [hv, real_inner_smul_right, real_inner_smul_right] at hv'
    have hF : r⁻¹ * f (T v) - c * ⟪g, v⟫_ℝ = (e - E) * ⟪u, v⟫_ℝ := by
      calc
        _ = r⁻¹ * (f (T v) - c * (r * ⟪g, v⟫_ℝ)) := by field_simp [hr.ne']
        _ = r⁻¹ * (⟪u, v⟫_ℝ - (E + s) * (r * ⟪u, v⟫_ℝ)) := congrArg (r⁻¹ * ·) hv'
        _ = _ := by dsimp [e]; field_simp [hr.ne']; ring
    have hScalar : Real.exp ((t : ℝ) * E) * m = Real.exp (-((t : ℝ) * (e - E))) := by
      dsimp [m]
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hLv, map_smul, hSv, real_inner_smul_right, smul_eq_mul]
    calc
      _ = (Real.exp ((t : ℝ) * E) * m) * (r⁻¹ * f (T v) - c * ⟪g, v⟫_ℝ) := by ring
      _ = _ := by rw [hScalar, hF]; change _ = (e - E) * Real.exp (-((t : ℝ) * (e - E))) * _; ring
  · simp only [hr, ite_false]
    have hSv : S v = 0 := by
      simpa only [S, resolventHeatWeight, hr, ite_false, zero_smul] using
        compactResolventHeat_apply_eigenvector R hc hs s t hv
    have hComp : J (L v) = S v := congrArg (fun P : H →L[ℝ] H => P v) hL
    have hLv : L v = 0 := hJ (by rw [map_zero, hComp, hSv])
    rw [hLv, hSv, map_zero, inner_zero_right, mul_zero, sub_zero, mul_zero]

end C187.PassB
