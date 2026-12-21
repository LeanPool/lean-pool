/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZZzzfPropagate

/-! Supports the binary-movie formalization, beginning with `density_fraction`. -/

@[expose] public section

noncomputable section

namespace A62U12.Ideal
open A62U12.Path A62U12.Bridge A62U12.Family A62U12.Window A62U12.Accuracy A62U12.Mark
  MeasureTheory Set
open scoped ENNReal NNReal
/-- Discrete register measurable structure for the length-biased origin calculation. -/
local instance spaceCapOrigin (k : ℕ) : MeasurableSpace (Reg k) := ⊤
local instance singlesCapOrigin (k : ℕ) : MeasurableSingletonClass (Reg k) := ⟨fun _ => trivial⟩
instance rows_prob (k c hc b n) (x : Buffers k n) : IsProbabilityMeasure
    (oldRows k c hc b n x) := by
  change IsProbabilityMeasure (Measure.pi (fun i : Fin (n+1) => holding k c hc
    ((slot b i.val).1,x i)));infer_instance
theorem density_fraction {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (w : X → ℝ≥0∞) (mw : Measurable w) (H : X × Fraction → ℝ≥0∞) (mH : Measurable H) :
    (∫⁻ θ,∫⁻ v,w v*H (v,θ) ∂μ ∂uniformFraction)=
      ∫⁻ v,w v*∫⁻ θ,H (v,θ) ∂uniformFraction ∂μ := by
  rw [lintegral_lintegral_swap (f:=fun θ v => w v*H (v,θ)) (((mw.comp measurable_snd).mul
    (mH.comp measurable_swap)).aemeasurable)]
  exact lintegral_congr (fun v => lintegral_const_mul _ (mH.comp measurable_prodMk_left))
theorem weighted_fraction_sum (k c hc b n) (H : Buffers k n → Block n × Fraction → ℝ≥0∞)
    (mH : ∀ x, Measurable (H x)) :
    (∫⁻ θ, expectation k c hc b n (fun x v => (v 0 : ℝ≥0∞) * H x (v, θ)) ∂uniformFraction) =
      ∑ x,
        blockMass k b (pad x) n *
          ∫⁻ v, (v 0 : ℝ≥0∞) * ∫⁻ θ, H x (v, θ) ∂uniformFraction ∂oldRows k c hc b n x := by
  have m (x : Buffers k n) :
    Measurable (fun θ : Fraction => ∫⁻ v, (v 0 : ℝ≥0∞) * H x (v, θ) ∂oldRows k c hc b n x) :=
    ((by fun_prop : Measurable (fun p : Fraction × Block n => (p.2 0 : ℝ≥0∞))).mul
        ((mH x).comp measurable_swap)).lintegral_prod_right'
  unfold expectation
  rw [lintegral_finsetSum Finset.univ (f := fun x θ =>
      blockMass k b (pad x) n * ∫⁻ v, (v 0 : ℝ≥0∞) * H x (v, θ) ∂oldRows k c hc b n x)
      (fun x _ => measurable_const.mul (m x))]
  apply Finset.sum_congr rfl; intro x _
  rw [lintegral_const_mul _ (m x), density_fraction _ _ (by fun_prop) _ (mH x)]
/-- Event payoff from a finite block, counted only after its tape extends past the full window. -/
def reward (b : Bool) (n : ℕ) (W : ℝ) (E : Set (Icc 0 W → Bool)) (p : Block n × ℝ) : ℝ≥0∞ :=
  let h := story b n p.1 p.2
  if h.1≤W then 0 else (clip W ⁻¹' E).indicator 1 h
theorem reward_meas (b n) (W : ℝ) {E : Set (Icc 0 W → Bool)} (mE : MeasurableSet E) : Measurable
    (reward b n W E) :=
  Measurable.ite (measurableSet_le (measurable_fst.comp
    (story_meas b n)) measurable_const) measurable_const
    ((measurable_const.indicator ((clip_meas W) mE)).comp (story_meas b n))
theorem cap_ordinary (k c hc b n) (W : ℝ) (E : Set (Icc 0 W → Bool)) (mE : MeasurableSet E) :
    (∫⁻ p, reward b n W E (first n p.1, (p.1 0 : ℝ) - p.2) ∂ordinary k c hc b) =
      ∫⁻ θ, stateValue k c hc b 0 θ (trunc k c hc W E n) ∂uniformFraction := by
  simp_rw [← run_prefix k c hc b n W E mE]
  unfold stateValue;
  rw [weighted_fraction_sum _ _ _ _ _ _
      (fun x => state_test_meas b x _ (trunc_meas _ _ _ W mE 0))]
  exact original_ordinary_block _ _ _ _ _ _ (reward_meas b n W mE)
end A62U12.Ideal
