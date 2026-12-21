/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Interval.Energy
public import LeanPool.LiYau.Interval.HeatEquation
public import LeanPool.LiYau.Interval.Positive

/-! # Logarithmic energy and integration by parts for Neumann kernel rows -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal

namespace LiYau.Interval

variable {t : ℝ}

/-- Restrict a classical derivative to the interval. No differentiability outside
the closed interval is needed. -/
theorem slopeD_classical {p q : ℝ → ℝ}
    (hd : ∀ z ∈ Icc (0 : ℝ) 1, HasDerivAt p (q z) z)
    (hc : ContinuousOn q (Icc 0 1)) :
    (∃ u : F, ∀ᵐ (y : X) ∂volume, form.j u y = p y) ∧
    ∀ᵐ (y : X) ∂volume, slopeD (fun z : X => p z) y = q y := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hl : LipschitzOnWith C.toNNReal p (Icc 0 1) :=
    (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le (f' := q)
      (fun z hz => (hd z hz).hasDerivWithinAt)
      (fun z hz => show ‖q z‖ ≤ (C.toNNReal:ℝ) from (hC z hz).trans (Real.le_coe_toNNReal _))
  have hr : LipschitzWith C.toNNReal (fun y : X => p y) :=
    fun a b => hl a.property b.property
  obtain ⟨u,hu⟩ := lipschitz_lift hr
  refine ⟨⟨u,hu⟩,?_⟩
  have he := slopeD_patch (p := p) isOpen_univ
    (show OnPatch univ (fun y : X => p y) from ⟨u,ae_restrict_of_ae hu⟩)
    hr.continuous (ae_of_all _ fun _ => rfl)
  rw [Measure.restrict_univ] at he
  exact he.mono fun y hy => hy.trans (hd y y.property).deriv

theorem kernel_slope (ht : 0 < t) (x : X) :
    ∀ᵐ y ∂volume, slopeD (kernel t x) y = rowFlux t x y :=
  (slopeD_classical (fun y _ => row_deriv ht x y)
    (fun y _ => (rowFlux_deriv ht x y).continuousAt.continuousWithinAt)).2

theorem log_kernel_slope (ht : 0 < t) (x : X) :
    (∃ u : F, ∀ᵐ (y : X) ∂volume, form.j u y = Real.log (kernel t x y)) ∧
    ∀ᵐ y ∂volume, slopeD (fun z => Real.log (kernel t x z)) y = rowFlux t x y / kernel t x y := by
  have hn : ∀ z ∈ Icc (0:ℝ) 1, row t x z ≠ 0 :=
    fun z hz => (kernel_pos ht x ⟨z,hz⟩).ne'
  exact slopeD_classical (p := fun z => Real.log (row t x z))
    (q := fun z => rowFlux t x z / row t x z)
    (fun z hz => (row_deriv ht x z).log (hn z hz))
    (fun z hz => ((rowFlux_deriv ht x z).continuousAt.div
      (row_deriv ht x z).continuousAt (hn z hz)).continuousWithinAt)

theorem chain_log (ht : 0 < t) (x : X) :
    ∀ᵐ y ∂volume, gamma (kernel t x) y =
      kernel t x y ^ 2 * gamma (fun z => Real.log (kernel t x z)) y := by
  filter_upwards [kernel_slope ht x,(log_kernel_slope ht x).2] with y hy hz
  rw [gamma,gamma,hy,hz,← mul_pow,mul_div_cancel₀ _ (kernel_pos ht x y).ne']

/-- Integration by parts for every form-domain test, including all Lipschitz tests. -/
theorem ibp_form {h : X → ℝ} {v : F} (hv : ⇑(form.j v) =ᵐ[volume] h)
    (x : X) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ z, kernel s x z * h z) (-∫ z, cross (kernel t x) h z) t := by
  obtain ⟨u,b,hu,hb,hp⟩ := kernel_poisson ht x
  have hi := ((Lp.memLp (form.j v)).integrable (by norm_num)).congr hv
  have hd := timeSeries_integral_deriv 0 ht x hi
  simp only [timeSeries_zero] at hd
  rw [← (cross_energy (u := u) (f := kernel t x) hu hv).2,← eq_neg_of_add_eq_zero_left (hp v)]
  have he : (∫ y, timeSeries 1 t x y * h y) = ∫ y, b y * form.j v y := by
    apply integral_congr_ae
    filter_upwards [hb,hv] with y hy hz
    rw [hy,hz,(kernel_hasDerivAt ht x y).deriv]
  rw [← he]
  exact hd

theorem ibp (h : X → ℝ) (hl : ∃ k, LipschitzWith k h) (x : X) (ht : 0 < t) :
    HasDerivAt (fun s => ∫ z, kernel s x z * h z) (-∫ z, cross (kernel t x) h z) t := by
  obtain ⟨_,hk⟩ := hl
  obtain ⟨_,hv⟩ := lipschitz_lift hk
  exact ibp_form hv x ht

end LiYau.Interval
