/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorPrefix

/-! # Native Selector Past Law -/

@[expose] public section

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter Metric
open scoped NNReal ENNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.Selector.Common
open SpeedChange.OneSided _root_.C201.AppendixB.Selector.Cells
variable {ι : Type} [Fintype ι]
namespace Restart
open _root_.C201.AppendixB.Path
variable [Nonempty ι] (R : Recipe ι)

theorem pm (t : ℝ≥0) : Measurable (past R t) :=
  ((past_cont R).comp (continuous_const.prodMk continuous_id)).measurable
theorem tm (t : ℝ≥0) : Measurable (tail R t) :=
  ((tail_cont R).comp (continuous_const.prodMk continuous_id)).measurable

omit [Nonempty ι] in
theorem split_world (f : World ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x ∂selectorOperationalLaw haar) =
      ∫⁻ a, ∫⁻ q, ∫⁻ b, ∫⁻ x, f (a, (q, b), x) ∂blockNoiseLaw ∂W ∂selectorHaar ∂haar := by
  unfold selectorOperationalLaw
  rw [lintegral_prod _ hf.aemeasurable]
  apply lintegral_congr
  intro a
  have h : Measurable (fun y : SelectorState × Bank ι => f (a, y)) :=
    hf.comp (measurable_const.prodMk measurable_id)
  refine (lintegral_prod _ h.aemeasurable).trans ?_
  exact lintegral_prod _ (h.lintegral_prod_right' (ν := blockNoiseLaw)).aemeasurable

theorem refresh_raw (t : ℝ≥0) (f : World ι × Tail ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (past R t x, tail R t x) ∂selectorOperationalLaw haar) =
      ∫⁻ x : World ι, ∫⁻ y, f (past R t x, y) ∂fresh ι ∂selectorOperationalLaw haar := by
  have h := hf.comp ((pm R t).prodMk (tm R t))
  have g := (hf.lintegral_prod_right' (ν := fresh ι)).comp (pm R t)
  simp only [Function.comp_def] at h g
  rw [split_world _ h, split_world _ g]
  apply lintegral_congr
  intro a
  apply lintegral_congr
  intro q
  have m : Measurable (fun b : Noise => clock R t (q, b)) :=
    (clock_cont R).measurable.comp (f := fun b : Noise => (t, (q, b))) (by fun_prop)
  have n :
    Measurable (fun z : (Noise × Bank ι) × Tail ι => f ((a, (q, z.1.1), z.1.2), z.2)) := by
    fun_prop
  simp only [past, tail]
  exact
    refresh t (fun b => clock R t (q, b)) m (clock_stop R t t le_rfl q)
      (fun x y => f ((a, (q, x.1), x.2), y)) n

theorem refresh_tilt (t : ℝ≥0) (f : World ι × Tail ι → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (past R t x, tail R t x) ∂R.ν) =
      ∫⁻ x : World ι, ∫⁻ y, f (past R t x, y) ∂fresh ι ∂R.ν := by
  let d := fun x : World ι => ENNReal.ofReal (R.π (origin x))
  have md : Measurable d :=
    ((Cells.rho_cont R.D R.k R.p).measurable.comp origin_law.measurable).ennreal_ofReal
  have e : R.ν = (selectorOperationalLaw haar).withDensity d := rfl
  erw [e, lintegral_withDensity_eq_lintegral_mul _ md (hf.comp ((pm R t).prodMk (tm R t))),
    lintegral_withDensity_eq_lintegral_mul _ md
      ((hf.lintegral_prod_right' (ν := fresh ι)).comp (pm R t))]
  refine (refresh_raw R t (fun z => d z.1 * f z) ((md.comp measurable_fst).mul hf)).trans ?_
  apply lintegral_congr
  intro x
  exact
    lintegral_const_mul (μ := fresh ι) (d x) (f := fun y => f (past R t x, y))
      (hf.comp (measurable_const.prodMk measurable_id))

theorem fixed_split (t : ℝ≥0) :
    MeasurePreserving (fun x => (past R t x, tail R t x)) R.ν
      ((R.ν.map (past R t)).prod (fresh ι)) := by
  have m := (pm R t).prodMk (tm R t)
  refine ⟨m, ?_⟩
  ext s hs
  rw [Measure.map_apply m hs, Measure.prod_apply hs,
    lintegral_map (measurable_measure_prodMk_left hs) (pm R t)]
  have e := refresh_tilt R t (s.indicator (fun _ => 1)) (measurable_const.indicator hs)
  have h (x : World ι) :
    (∫⁻ y, s.indicator (fun _ => (1 : ℝ≥0∞)) (past R t x, y) ∂fresh ι) =
      fresh ι (Prod.mk (past R t x) ⁻¹' s) := by
    change (∫⁻ y, (Prod.mk (past R t x) ⁻¹' s).indicator (fun _ => (1 : ℝ≥0∞)) y ∂fresh ι) = _
    exact
      lintegral_indicator_one
        (show MeasurableSet (Prod.mk (past R t x) ⁻¹' s) from
          (measurable_const.prodMk measurable_id) hs)
  simp_rw [h] at e
  exact (lintegral_indicator_one (μ := R.ν) (m hs)).symm.trans e
end Restart
end C201.AppendixB.Selector.Common
