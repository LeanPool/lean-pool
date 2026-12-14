/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Arr.Defs
import LeanPool.FPPFluctuations.Arr.Abstract.Compact
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.Sequences

/-!
# Tightness and subsequence extraction for field arrays

The eventual estimate for each constraint can start at its own index. Tightness of
the finitely many preceding measures makes that constraint uniform, and a countable
summable allocation controls the complement of the product of compact sets.
-/

public section

open Set Filter MeasureTheory Topology
open scoped ENNReal

namespace FPPFluctuations.Arr

private theorem exists_compact_for_initial_laws (ν : ℕ → ProbabilityMeasure FieldArray)
    (m : ℕ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set FieldArray, IsCompact K ∧ ∀ k ≤ m, (ν k : Measure FieldArray) Kᶜ ≤ ε := by
  have hsingle (k : ℕ) :
      ∃ K : Set FieldArray, IsCompact K ∧ (ν k : Measure FieldArray) Kᶜ ≤ ε := by
    obtain ⟨K, hK, hbound⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        (isTightMeasureSet_singleton (μ := (ν k : Measure FieldArray))) ε hε
    exact ⟨K, hK, hbound _ (mem_singleton _)⟩
  choose K hK hbound using hsingle
  exact ⟨accumulate K m, isCompact_accumulate hK m, fun k hk =>
    (measure_mono (compl_subset_compl.mpr (subset_iUnion₂ k hk))).trans (hbound k)⟩

private theorem exists_uniform_origin_bound (ν : ℕ → ProbabilityMeasure FieldArray)
    (p : TimePair) {ε : ℝ} (hε : 0 < ε) {A : ℝ}
    (hA : ∀ᶠ k in atTop, (ν k : Measure FieldArray) {ζ | A < |ζ p (0, 0)|} ≤ ENNReal.ofReal ε) :
    ∃ B : ℝ, ∀ k, (ν k : Measure FieldArray) {ζ | B < |ζ p (0, 0)|} ≤ ENNReal.ofReal ε := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp hA
  obtain ⟨K, hK, hKm⟩ := exists_compact_for_initial_laws ν m (ENNReal.ofReal_pos.mpr hε)
  let g (ζ : FieldArray) := |ζ p (0, 0)|
  have hg : Continuous g := ((continuous_eval_const (0, 0)).comp (continuous_apply p)).abs
  obtain ⟨B, hB⟩ := hK.bddAbove_image hg.continuousOn
  refine ⟨max A B, fun k => ?_⟩
  rcases le_total m k with hk | hk
  · exact (measure_mono (fun _ hz => (le_max_left A B).trans_lt hz)).trans (hm k hk)
  · refine (measure_mono (show {ζ : FieldArray | max A B < g ζ} ⊆ Kᶜ from ?_)).trans (hKm k hk)
    intro ζ hζ hζK
    exact (hB (mem_image_of_mem g hζK)).not_gt ((le_max_right A B).trans_lt hζ)

private theorem fieldModulus_mono_radius (f : FieldMap) {N δ δ' a : ℝ}
    (hN : 0 ≤ N) (hδ : 0 ≤ δ) (hδδ' : δ ≤ δ') (ha : 0 ≤ a)
    (hf : fieldModulus f N δ' ≤ a) : fieldModulus f N δ ≤ a :=
  (fieldModulus_le_iff f hN hδ ha).mpr fun x hx y hy hxy =>
    (fieldModulus_le_iff f hN (hδ.trans hδδ') ha).mp hf x hx y hy (hxy.trans hδδ')

private theorem exists_modulus_bound_on_compact {K : Set FieldArray} (hK : IsCompact K)
    (p : TimePair) {N η : ℝ} (hN : 0 ≤ N) (hη : 0 < η) :
    ∃ δ > 0, ∀ ζ ∈ K, fieldModulus (ζ p) N δ ≤ η := by
  let r (n : ℕ) : ℝ := 1 / (n + 1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hr_anti : Antitone r := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij)
  let U (n : ℕ) : Set FieldArray := {ζ | fieldModulus (ζ p) N (r n) < η}
  have hU (n : ℕ) : IsOpen (U n) :=
    isOpen_lt ((continuous_fieldModulus hN (hr n).le).comp (continuous_apply p)) continuous_const
  have hcover : K ⊆ ⋃ n, U n := by
    intro ζ _
    have hb : IsCompact (box N) := isCompact_Icc.prod isCompact_Icc
    have hu := hb.uniformContinuousOn_of_continuous (ζ p).continuous.continuousOn
    obtain ⟨δ, hδ, hbound⟩ := Metric.uniformContinuousOn_iff_le.mp hu (η / 2) (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hle : fieldModulus (ζ p) N (r n) ≤ η / 2 :=
      (fieldModulus_le_iff (ζ p) hN (hr n).le (by positivity)).mpr fun x hx y hy hxy => by
        simpa only [Real.dist_eq] using hbound x hx y hy (hxy.trans hn.le)
    exact hle.trans_lt (half_lt_self hη)
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover U hU hcover
  refine ⟨r (s.sup id), hr _, fun ζ hζ => ?_⟩
  obtain ⟨n, hn, hζn⟩ := mem_iUnion₂.mp (hs hζ)
  exact fieldModulus_mono_radius (ζ p) hN (hr _).le (hr_anti (Finset.le_sup (f := id) hn))
    hη.le (show fieldModulus (ζ p) N (r n) ≤ η from (show _ < η from hζn).le)

private theorem exists_uniform_modulus_bound (ν : ℕ → ProbabilityMeasure FieldArray)
    (p : TimePair) {N η ε : ℝ} (hN : 0 ≤ N) (hη : 0 < η) (hε : 0 < ε)
    {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ᶠ k in atTop, (ν k : Measure FieldArray) {ζ | η < fieldModulus (ζ p) N δ} ≤
      ENNReal.ofReal ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ k, (ν k : Measure FieldArray) {ζ | η < fieldModulus (ζ p) N d} ≤
      ENNReal.ofReal ε := by
  obtain ⟨m, hm⟩ := eventually_atTop.mp h
  obtain ⟨K, hK, hKm⟩ := exists_compact_for_initial_laws ν m (ENNReal.ofReal_pos.mpr hε)
  obtain ⟨d, hd, hbound⟩ := exists_modulus_bound_on_compact hK p hN hη
  refine ⟨min d δ, lt_min hd hδ, fun k => ?_⟩
  have hmin := (lt_min hd hδ).le
  rcases le_total m k with hk | hk
  · refine (measure_mono (show {ζ : FieldArray | η < fieldModulus (ζ p) N (min d δ)} ⊆
      {ζ : FieldArray | η < fieldModulus (ζ p) N δ} from ?_)).trans (hm k hk)
    intro ζ hζ
    exact lt_of_not_ge fun hζ' =>
      hζ.not_ge (fieldModulus_mono_radius (ζ p) hN hmin (min_le_right _ _) hη.le hζ')
  · refine (measure_mono (show {ζ : FieldArray | η < fieldModulus (ζ p) N (min d δ)} ⊆
      Kᶜ from ?_)).trans (hKm k hk)
    intro ζ hζ hζK
    exact hζ.not_ge (fieldModulus_mono_radius (ζ p) hN hmin (min_le_left _ _) hη.le (hbound ζ hζK))

/-- Tightness criterion with eventual bounds (each single law on a Polish space is tight, so the
finitely many early terms are absorbed by enlarging `A` and shrinking `δ`), then Prokhorov and
metrizability: a convergent subsequence. -/
theorem exists_tendsto_subseq_of_tight (ν : ℕ → ProbabilityMeasure FieldArray)
    (h0 : ∀ p : TimePair, ∀ ε : ℝ, 0 < ε → ∃ A : ℝ, ∀ᶠ k in atTop,
      (ν k : Measure FieldArray) {ζ | A < |ζ p (0, 0)|} ≤ ENNReal.ofReal ε)
    (h1 : ∀ p : TimePair, ∀ (N : ℕ) (η ε : ℝ), 0 < η → 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ᶠ k in atTop, (ν k : Measure FieldArray) {ζ | η < fieldModulus (ζ p) N δ} ≤
        ENNReal.ofReal ε) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ μ : ProbabilityMeasure FieldArray, Tendsto (ν ∘ φ) atTop (𝓝 μ) :=
    by
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure FieldArray) : Measure FieldArray) |
      μ ∈ range ν} := by
    refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε => ?_
    let I := TimePair ⊕ (TimePair × ℕ × ℕ)
    obtain ⟨w, hw, hsum⟩ := ENNReal.exists_pos_sum_of_countable hε.ne' I
    have hwr (i : I) : 0 < (w i : ℝ) := by exact_mod_cast hw i
    have h0' (p : TimePair) :
        ∃ A : ℝ, ∀ k, (ν k : Measure FieldArray) {ζ | A < |ζ p (0, 0)|} ≤
          ENNReal.ofReal (w (Sum.inl p) : ℝ) := by
      obtain ⟨A, hA⟩ := h0 p _ (hwr (Sum.inl p))
      exact exists_uniform_origin_bound ν p (hwr (Sum.inl p)) hA
    have h1' (p : TimePair) (N j : ℕ) :
        ∃ δ : ℝ, 0 < δ ∧ ∀ k, (ν k : Measure FieldArray)
          {ζ | 1 / (j + 1) < fieldModulus (ζ p) N δ} ≤
            ENNReal.ofReal (w (Sum.inr (p, N, j)) : ℝ) := by
      have hj : 0 < 1 / ((j : ℝ) + 1) := by positivity
      have hp := hwr (Sum.inr (p, N, j))
      obtain ⟨δ, hδ, h⟩ := h1 p N _ _ hj hp
      exact exists_uniform_modulus_bound ν p (Nat.cast_nonneg N) hj hp hδ h
    choose A hA using h0'
    choose δ hδ hbound using h1'
    let C : Set FieldArray := Set.pi univ fun p =>
      {f : FieldMap | |f (0, 0)| ≤ A p ∧
        ∀ N j : ℕ, fieldModulus f N (δ p N j) ≤ 1 / (j + 1)}
    let E : I → Set FieldArray
      | Sum.inl p => {ζ | A p < |ζ p (0, 0)|}
      | Sum.inr (p, N, j) => {ζ | 1 / (j + 1) < fieldModulus (ζ p) N (δ p N j)}
    have hCE : Cᶜ ⊆ ⋃ i, E i := by
      intro ζ hζ
      by_contra hζE
      apply hζ
      refine fun p _ => ⟨le_of_not_gt ?_, fun N j => le_of_not_gt ?_⟩
      · exact fun h => hζE (mem_iUnion.mpr ⟨Sum.inl p, h⟩)
      · exact fun h => hζE (mem_iUnion.mpr ⟨Sum.inr (p, N, j), h⟩)
    have hE (k : ℕ) (i : I) : (ν k : Measure FieldArray) (E i) ≤ w i := by
      rcases i with p | ⟨p, N, j⟩
      · simpa only [E, ENNReal.ofReal_coe_nnreal] using hA p k
      · simpa only [E, ENNReal.ofReal_coe_nnreal] using hbound p N j k
    refine ⟨C, isCompact_univ_pi (fun p => isCompact_modulusSet (A p) (δ p) (hδ p)), ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact ((measure_mono hCE).trans ((measure_iUnion_le E).trans
      (tsum_le_tsum (hE k)))).trans hsum.le
  obtain ⟨μ, _, φ, hφ, hlim⟩ := (isCompact_closure_of_isTightMeasureSet htight).tendsto_subseq
    (fun k => subset_closure (mem_range_self k))
  exact ⟨φ, hφ, μ, hlim⟩

end FPPFluctuations.Arr
