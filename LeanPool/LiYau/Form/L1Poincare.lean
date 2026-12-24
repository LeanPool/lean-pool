/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.IntrinsicAP
public import LeanPool.LiYau.Form.CoreRate

/-! # Real integral (1,1)-Poincaré inequality on a single ball -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {a : F} {C : ℝ}
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t : ℝ} {f : X → ℝ}

open Real Metric


namespace Kernel
variable {v : Lp ℝ 2 μ} {r α β : ℝ} {o : X}
include K



omit K in
theorem slope_integrable_on {U : Set X} (l : D.LocalDomain U f) :
    LocallyIntegrableOn (fun x => √(h.localGamma d f x)) U μ := by
  intro x hx
  obtain ⟨V,o,i,a,e⟩ := l x hx
  obtain ⟨W,j,k⟩ := (Lp.memLp (h.formSlope d a)).locallyIntegrable (by norm_num) x
  refine ⟨V ∩ W,mem_nhdsWithin_of_mem_nhds (inter_mem (o.mem_nhds i) j),
    (IntegrableOn.mono_set k.abs inter_subset_right).congr_fun_ae ?_⟩
  apply ae_restrict_of_ae_restrict_of_subset inter_subset_left
  filter_upwards [h.localGamma_rep d o e] with y hy
  rw [hy,formGamma,sqrt_sq_eq_abs]

variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
include m

theorem poincare_one {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) (hr : 0 < r)
    (hf : D.LocalDomain (closure (ball o r)) f) :
    let C := ballConstant A δ (thetaA A)
    (∫ x in ball o r, |f x - ⨍ y in ball o r, f y ∂μ| ∂μ) ≤
      C * r * exp (C * (√Λ * r)) * ∫ x in ball o r, √(h.localGamma d f x) ∂μ := by
  let : ProperSpace X := h.intrinsic_proper d m
  have j :=
    isCompact_closedBall o r |>.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  have a := (hf.locallyIntegrableOn.integrableOn_isCompact j).mono_set subset_closure
  have b := ((slope_integrable_on h d hf).integrableOn_isCompact j).mono_set subset_closure
  let : IsFiniteMeasure (μ.restrict (ball o r)) := isFiniteMeasure_restrict.mpr
    (h.intrinsic_ball_finite d m o r).ne
  let c := ballConstant A δ (thetaA A)
  have hc : 0 < c := ballConstant_pos hA hδ _
  have u := K.poincare_integral h d m hA hΛ hδ L hr (le_refl (1:ℝ)) hf
  simp only [ENNReal.rpow_one] at u
  intro
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity)
    (integral_nonneg (fun _ => sqrt_nonneg _)))).mp
  have w : IntegrableOn (fun x => |f x - ⨍ y in ball o r, f y ∂μ|) (ball o r) μ :=
    (a.sub (integrable_const (⨍ y in ball o r, f y ∂μ))).abs
  rw [ENNReal.ofReal_mul (by positivity),ofReal_integral_eq_lintegral_ofReal b
    (Eventually.of_forall fun _ => sqrt_nonneg _),
    ofReal_integral_eq_lintegral_ofReal w
      (Eventually.of_forall fun _ => abs_nonneg _)]
  exact u

end Kernel
end
end LiYau.FormData.IsDirichlet
