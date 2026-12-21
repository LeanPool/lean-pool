/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.U12B223.DominatedD0
public import LeanPool.BinaryMovieApproximation.U12B223.NativeCompact

/-! Budgeted compact extraction and positive proper density recovery
for the principal same-selector overlap, once the actual selected
finite measures in the two successive stages converge weakly. -/

@[expose] public section
namespace U12B223
open Set Filter MeasureTheory U12B197 U12B203
noncomputable section




open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- A rate mixture of mass at most one dominated by the target, with finite log likelihood and
bounded entropy cost. -/
def pricedMixture (F W : FiniteMeasure ℝ≥0∞) (b : ℝ) : Prop :=
  W.mass≤1 ∧ (compactMixture W:Measure ℝ≥0∞)≤(F:Measure ℝ≥0∞) ∧
    finiteLLR (F:Measure ℝ≥0∞) (compactMixture W:Measure ℝ≥0∞) ∧
    logEntropy (F:Measure ℝ≥0∞) (compactMixture W:Measure ℝ≥0∞)≤b

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- The compactified time measure gives no mass to either zero or infinity. -/
def properCompact (F : FiniteMeasure ℝ≥0∞) : Prop :=
  (F:Measure ℝ≥0∞) {0}=0 ∧ (F:Measure ℝ≥0∞) {∞}=0

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem priced_mixture_limit {F W : ℕ → FiniteMeasure ℝ≥0∞} {Fl : FiniteMeasure ℝ≥0∞}
    {B : ℕ → ℝ} {b : ℝ} (b0 : 0 ≤ b)
    (FF : Tendsto F atTop (𝓝 Fl)) (BB : Tendsto B atTop (𝓝 b))
    (price : ∀ n, pricedMixture (F n) (W n) (B n)) (proper : properCompact Fl) :
    ∃ Wl : FiniteMeasure ℝ≥0∞,properCompact Wl ∧ pricedMixture Fl Wl b := by
  obtain ⟨Wl,m,z,t,_d,sub,st,_w,ww⟩:=proper_mixture_subsequence F Fl W FF
    (fun n=>(price n).1) (fun n=>(price n).2.1) proper.1 proper.2
  have p := dominated_D0_joint_limit b0 (FF.comp st.tendsto_atTop) ww (BB.comp st.tendsto_atTop)
    (Eventually.of_forall (fun n=>(price (sub n)).2.1))
    (Eventually.of_forall (fun n=>(price (sub n)).2.2))
  exact ⟨Wl,⟨z,t⟩,m,p⟩

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
/-- Distinct successive limits, not a diagonal interchange. The
premises are weak selected measure limits, not raw Palm limits. -/
theorem priced_mixture_two_stage {F W : ℕ → ℕ → FiniteMeasure ℝ≥0∞}
    {M : ℕ → FiniteMeasure ℝ≥0∞} {Fl : FiniteMeasure ℝ≥0∞}
    {B : ℕ → ℕ → ℝ} {B₁ : ℕ → ℝ} {b : ℝ} (b0 : 0 ≤ b)
    (BM : ∀ j, 0 ≤ B₁ j)
    (F₁ : ∀ j, Tendsto (F j) atTop (𝓝 (M j))) (F₂ : Tendsto M atTop (𝓝 Fl))
    (BB : ∀ j, Tendsto (B j) atTop (𝓝 (B₁ j))) (Bl : Tendsto B₁ atTop (𝓝 b))
    (price : ∀ j n, pricedMixture (F j n) (W j n) (B j n))
    (proper₁ : ∀ j, properCompact (M j)) (proper₂ : properCompact Fl) :
    ∃ Wl : FiniteMeasure ℝ≥0∞,properCompact Wl ∧ pricedMixture Fl Wl b := by
  choose V vProper vPrice using fun j=>priced_mixture_limit (BM j) (F₁ j) (BB j) (price j) (proper₁
    j)
  exact priced_mixture_limit b0 F₂ Bl vPrice proper₂

open scoped Topology ENNReal NNReal Classical BoundedContinuousFunction in
theorem real_mixture_after_compactification {F W : FiniteMeasure ℝ≥0∞}
    {b : ℝ} (proper : properCompact W) (p : pricedMixture F W b) :
    let f := (F:Measure ℝ≥0∞).map ENNReal.toReal
    let h := (compactMixture W:Measure ℝ≥0∞).map ENNReal.toReal
    h≤f ∧ finiteLLR f h ∧ logEntropy f h≤b ∧
      (0<f univ→0<h univ) ∧
      (∀ D : Set ℝ,MeasurableSet D→h D=∫⁻ s in D∩Ioi 0,∫⁻ r,expWeight r.toReal s ∂(W:Measure
        ℝ≥0∞)) := by
  dsimp only
  have q := log_entropy_map ENNReal.measurable_toReal p.2.2.1
  refine ⟨Measure.map_mono p.2.1 ENNReal.measurable_toReal,q.1,q.2.trans p.2.2.2,?_,?_⟩
  · intro f0
    exact pos_iff_ne_zero.mpr (fun hz=>f0.ne' (q.1.1 hz))
  · exact fun D mD=>compactMixture_real_apply W mD proper.1 proper.2

end
end U12B223
