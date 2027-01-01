/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.SharpDecay

/-! # Testing the first-power gradient estimate on any dense subset of the form domain -/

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
include K


theorem real_gradient_iff (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f) :
    (h.formSlope d (h.heatLift (D.j a) t) ≤ C • h.heat t (h.formSlope d a)) ↔
      ∀ᵐ x ∂μ, √(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
        C * ∫ y, p t x y * √(h.localGamma d f y) ∂μ := by
  rw [← Lp.coeFn_le]
  apply eventually_congr
  filter_upwards [h.formSlope_rep d (K.heatLift_rep h ht e),
    Lp.coeFn_smul C (h.heat t (h.formSlope d a)),K.heat_version ht (h.formSlope d a)]
    with x i j k
  rw [i,j,Pi.smul_apply,smul_eq_mul,k,K.pair_eq ht x (h.formSlope_rep d e)]

theorem gradient_dense (ht : 0 < t) {S : Set F} (l : Dense S)
    (b : ∀ a ∈ S, h.formSlope d (h.heatLift (D.j a) t) ≤ C • h.heat t (h.formSlope d a))
    (e : ⇑(D.j a) =ᵐ[μ] f) :
    ∀ᵐ x ∂μ, √(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
        C * ∫ y, p t x y * √(h.localGamma d f y) ∂μ := by
  apply (K.real_gradient_iff h d ht e).mp
  have j := (h.formSlope_lipschitz d).continuous
  exact closure_minimal (s:=S) (fun u i => b u i)
    (isClosed_le (j.comp ((h.heatLift_continuous ht).comp D.j.continuous))
      ((continuous_const (y:=C)).smul ((h.heatMap t).continuous.comp j))) (l a)

theorem real_rate_iff (ht : 0 < t) (e : ⇑(D.j a) =ᵐ[μ] f) (c : 0 ≤ C) :
    (∀ᵐ x ∂μ, √(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x) ≤
        C * ∫ y, p t x y * √(h.localGamma d f y) ∂μ) ↔
    ∀ᵐ x ∂μ, ENNReal.ofReal (√(h.localGamma d (fun z => ∫ y, p t z y * f y ∂μ) x)) ≤
      ENNReal.ofReal C *
        ∫⁻ y, ENNReal.ofReal (p t x y) * ENNReal.ofReal (√(h.localGamma d f y)) ∂μ := by
  apply eventually_congr
  filter_upwards with x
  have i : Integrable (fun y => p t x y * √(h.localGamma d f y)) μ :=
    (K.mem ht x).integrable_mul ((Lp.memLp _).ae_eq (h.formSlope_rep d e))
  have b (y) := mul_nonneg (K.pos _ ht x y).le (sqrt_nonneg (h.localGamma d f y))
  rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg c (integral_nonneg b)),
    ENNReal.ofReal_mul c,ofReal_integral_eq_lintegral_ofReal i (Eventually.of_forall b)]
  simp_rw [ENNReal.ofReal_mul (K.pos _ ht x _).le]

end Kernel
end
end LiYau.FormData.IsDirichlet
