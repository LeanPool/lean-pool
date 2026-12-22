/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Nash.GradientEnergy

/-! # Removing the truncation on the energy weight -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable {r s t : ℝ} {a : F} {o : X}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c) (Dbl : VolumeBound μ R c)
    (J : HeatNash h R c 1)
include hc Dbl J
open ShortTimeKernel

theorem gradient_weight (hr : 0 < r) (j : r ≤ R) (o : X) :
    let W := fun x => exp (2*(growthRate c/r)*dist x o) * h.localGamma d (p (r^2) o) x
    Integrable W μ ∧ (∫ x, W x ∂μ) ≤ gradRowCost hc / (r^2 * (μ (ball o r)).toReal) := by
  let γ := h.localGamma d (p (r^2) o)
  let φ := fun n : ℕ => fun x => min (dist x o) (n:ℝ)
  let f := fun n x => ENNReal.ofReal (daviesWeight (growthRate c/r) (φ n) x * γ x)
  let W := fun x => exp (2*(growthRate c/r)*dist x o) * γ x
  let B := gradRowCost hc / (r^2 * (μ (ball o r)).toReal)
  have i : Measurable γ := h.localGamma_measurable d _
  have k (x) : 0 ≤ γ x := h.localGamma_nonneg d _ x
  have e (x) : ENNReal.ofReal (W x) = liminf (fun n => f n x) atTop := by
    apply Eq.symm
    apply Tendsto.liminf_eq
    apply tendsto_const_nhds.congr'
    filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
      (eventually_ge_atTop (dist x o))] with n hn
    simp [f,W,daviesWeight,φ,min_eq_left hn]
  have b : (∫⁻ x, ENNReal.ofReal (W x) ∂μ) ≤ ENNReal.ofReal B := by
    have z (n) : Measurable (f n) := by unfold f daviesWeight φ; fun_prop
    rw [lintegral_congr e]
    apply (lintegral_liminf_le z).trans
    refine liminf_le_of_le (h:=?_)
    intro A hA
    obtain ⟨n,hn⟩ := hA.exists
    apply hn.trans
    obtain ⟨I,U⟩ := K.nash_gradient_energy h d m hc Dbl J hr j o
      (φ:=φ n) ((LipschitzWith.dist_left o).min_const _) (fun _ => min_le_right _ _)
      (fun _ => min_le_left _ _)
    exact (ofReal_integral_eq_lintegral_ofReal I
      (Eventually.of_forall fun x => mul_nonneg (exp_pos _).le (k x))).symm.trans_le
        (ENNReal.ofReal_le_ofReal U)
  have n (x) : 0 ≤ W x := mul_nonneg (exp_pos _).le (k x)
  have I : Integrable W μ := by
    refine ⟨Measurable.aestronglyMeasurable (by unfold W;fun_prop),?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall n)]
    exact b.trans_lt ENNReal.ofReal_lt_top
  rw [← ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall n)] at b
  have := gradRowCost_pos hc
  exact ⟨I,(ENNReal.ofReal_le_ofReal_iff (by unfold B; positivity : 0 ≤ B)).mp b⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
