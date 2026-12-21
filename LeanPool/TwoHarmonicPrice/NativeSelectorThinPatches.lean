/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeSelectorPartition
public import LeanPool.TwoHarmonicPrice.NativeSelectorExactSteering
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! The same smooth partition works across the entire target weight disk. -/
@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped NNReal Topology ContDiff

namespace C201.AppendixB.Selector.Patches

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The region where the cell’s score is strictly smaller than every other score. -/
def win (i : ι) :=
  ⋂ j : { j : ι // j ≠ i }, {s | score i s < score j.1 s}

omit [Nonempty ι] in
theorem win_open (i : ι) : IsOpen (win i) :=
  isOpen_iInter_of_finite fun j => isOpen_lt (score_continuous i) (score_continuous j.1)

omit [Nonempty ι] in
theorem win_pos (i : ι) : 0 < selectorHaar.real (win i) := by
  obtain ⟨s, hs⟩ := strict_winner i
  have h := (win_open i).measure_pos selectorHaar ⟨s, mem_iInter.mpr fun j => hs j j.2⟩
  exact ENNReal.toReal_pos h.ne' (measure_ne_top _ _)

/-- The Haar integral of the patch over the selector circle. -/
def weight (k : ℕ) (i : ι) :=
  ∫ s, patch k i s ∂selectorHaar

theorem weight_lower (k : ℕ) (i : ι) :
    (Fintype.card ι : ℝ)⁻¹ * selectorHaar.real (win i) ≤ weight k i := by
  have hi : Integrable (patch k i) selectorHaar :=
    (patch k i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine
    (setIntegral_ge_of_const_le_real (win_open i).measurableSet (measure_ne_top _ _) ?_
          hi.integrableOn).trans
      (setIntegral_le_integral hi (ae_of_all _ (patch_nonneg k i)))
  intro s hs
  have h (j : ι) : score i s ≤ score j s := by
    by_cases he : j = i
    · exact he ▸ le_rfl
    exact le_of_lt (mem_iInter.mp hs ⟨j, he⟩)
  change _ ≤ raw k i s / total ι k s
  rw [raw_winner k i s h, one_div]
  exact
    one_div_le_one_div_of_le (total_pos k s) (total_le k s) |>.trans_eq (one_div _) |>.trans'
      (one_div _).symm.le

theorem weight_pos (k : ℕ) (i : ι) : 0 < weight k i :=
  (mul_pos (inv_pos.mpr (by positivity)) (win_pos i)).trans_le (weight_lower k i)

theorem weight_le_one (k : ℕ) (i : ι) : weight k i ≤ 1 := by
  have hi : Integrable (patch k i) selectorHaar :=
    (patch k i).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simpa only [weight, integral_const, probReal_univ, one_smul] using
    integral_mono hi (integrable_const (1 : ℝ)) (patch_le_one k i)

theorem interval_weight (k : ℕ) (i : ι) :
    (∫ x in (0 : ℝ)..1, patch k i (x : SelectorCircle)) = weight k i := by
  have e : (volume : Measure SelectorCircle) = selectorHaar := by
    change
      ENNReal.ofReal 1 •
          Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts SelectorCircle) =
        _
    rw [ENNReal.ofReal_one, one_smul]
    rfl
  simpa only [zero_add, e, weight] using UnitAddCircle.intervalIntegral_preimage 0 (patch k i)

/-- The patch divided by its Haar integral, giving a rate of unit mean. -/
def rate (k : ℕ) (i : ι) : C(SelectorCircle, ℝ) :=
  ⟨fun s => patch k i s / weight k i, (patch k i).continuous.div_const _⟩

theorem rate_smooth (k : ℕ) (i : ι) :
    ContDiff ℝ ∞ (fun s : ℝ => rate k i (s : SelectorCircle)) :=
  (patch_smooth k i).div_const _

theorem rate_ge (k : ℕ) (i : ι) (s : SelectorCircle) : patch k i s ≤ rate k i s :=
  (le_div_iff₀ (weight_pos k i)).mpr
    (mul_le_of_le_one_right (patch_nonneg k i s) (weight_le_one k i))

theorem rate_nonneg (k : ℕ) (i : ι) (s : SelectorCircle) : 0 ≤ rate k i s :=
  (patch_nonneg k i s).trans (rate_ge k i s)

theorem rate_mass (k : ℕ) (i : ι) : (∫ s, rate k i s ∂selectorHaar) = 1 := by
  change (∫ s, patch k i s / weight k i ∂selectorHaar) = 1
  rw [integral_div]
  exact div_self (weight_pos k i).ne'

theorem rate_bound (k : ℕ) (i : ι) (s : SelectorCircle) :
    rate k i s ≤ 1 / ((Fintype.card ι : ℝ)⁻¹ * selectorHaar.real (win i)) :=
  div_le_div₀ zero_le_one (patch_le_one k i s)
    (mul_pos (inv_pos.mpr (by positivity)) (win_pos i)) (weight_lower k i)

/-- The selector states whose initial circle position belongs to the patch overlap. -/
def bad (ι : Type*) [Fintype ι] [Nonempty ι] (k : ℕ) :=
  Prod.fst (β := ScalarBrownianPath) ⁻¹' overlap ι k

theorem bad_measurable (k : ℕ) : MeasurableSet (bad ι k) :=
  measurable_fst (overlap_measurable k)

theorem rate_pure (k : ℕ) (i : ι) (s : SelectorState) (hs : s ∉ bad ι k)
    (hne : rate k i s.1 ≠ 0) (j : ι) (hj : j ≠ i) : rate k j s.1 = 0 := by
  have h (l : ι) (hl : rate k l s.1 ≠ 0) : patch k l s.1 ≠ 0 := fun he =>
    hl (by change patch k l s.1 / _ = 0; rw [he, zero_div])
  by_contra hn
  exact hs ⟨i, j, hj, h i hne, h j hn⟩

theorem rate_bad_limit (i : ι) :
    Tendsto (fun k => ∫ s in bad ι k, rate k i s.1 ∂selectorLaw) atTop (𝓝 0) := by
  let f (k : ℕ) := (bad ι k).indicator (fun s : SelectorState => rate k i s.1)
  let C := 1 / ((Fintype.card ι : ℝ)⁻¹ * selectorHaar.real (win i))
  have hC : 0 < C := one_div_pos.mpr (mul_pos (inv_pos.mpr (by positivity)) (win_pos i))
  have mhe (k : ℕ) : Measurable (f k) :=
    ((rate k i).continuous.measurable.comp measurable_fst).indicator (bad_measurable k)
  have hb (k : ℕ) (s : SelectorState) : ‖f k s‖ ≤ C := by
    unfold f
    by_cases h : s ∈ bad ι k
    · rw [indicator_of_mem h, Real.norm_of_nonneg (rate_nonneg k i s.1)]
      exact rate_bound k i s.1
    rw [indicator_of_notMem h, norm_zero]
    exact hC.le
  have ha : ∀ᵐ s ∂selectorLaw, Tendsto (fun k => f k s) atTop (𝓝 0) := by
    have hfst : MeasurePreserving Prod.fst selectorLaw selectorHaar := measurePreserving_fst
    filter_upwards [hfst.quasiMeasurePreserving.ae (avoids_overlap (ι := ι))] with s hs
    exact
      tendsto_const_nhds.congr'
        (hs.mono fun k hk => (indicator_of_notMem (show s ∉ bad ι k from hk) _).symm)
  have ht :=
    tendsto_integral_of_dominated_convergence (μ := selectorLaw) (F := f) (f := fun _ =>
      (0 : ℝ)) (fun _ => C) (fun k => (mhe k).aestronglyMeasurable) (integrable_const _)
      (fun k => ae_of_all _ (hb k)) ha
  simpa only [f, integral_indicator (bad_measurable _), integral_zero] using ht

theorem thin_for_all {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop, ∀ i : ι, (∫ s in bad ι k, rate k i s.1 ∂selectorLaw) ≤ δ :=
  eventually_all.mpr fun i => (rate_bad_limit i).eventually (ge_mem_nhds hδ)

end C201.AppendixB.Selector.Patches
