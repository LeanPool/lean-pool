/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import Mathlib.Probability.Process.HittingTime
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Capped level hitting for the reflection input to `lem:BBest`

Compactness supplies attainment of the first upper-level hit. Restriction to the
observed compact time interval makes the hit event measurable in the raw natural
filtration.
-/

@[expose] public section

namespace PathLaws

open MeasureTheory Set
open scoped Topology NNReal

private theorem measurableSet_level_hit (t : ℝ≥0) (a : ℝ) :
    MeasurableSet[brownianNaturalFiltration t]
      {w : C(ℝ≥0, ℝ) | ∃ u ≤ t, a ≤ w u} := by
  -- The restricted continuous path is measurable using only observations up to t.
  have hrestrict : Measurable[brownianNaturalFiltration t]
      (fun w : C(ℝ≥0, ℝ) => w.restrict (Icc 0 t)) := by
    let : MeasurableSpace C(ℝ≥0, ℝ) := brownianNaturalFiltration t
    refine ContinuousMap.measurable_iff_eval.mpr fun u => ?_
    apply measurable_iff_comap_le.mpr
    change MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w u.val) _ ≤
      ⨆ j ≤ t, MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) => w j) _
    exact le_iSup₂_of_le u.val u.property.2 le_rfl
  -- A level hit on a compact interval is a closed event on its continuous path space.
  have hclosed : IsClosed {f : C(Icc 0 t, ℝ) | ∃ u, a ≤ f u} := by
    have hproj := isClosedMap_fst_of_compactSpace
      {p : C(Icc 0 t, ℝ) × Icc 0 t | a ≤ p.1 p.2}
      (isClosed_le continuous_const continuous_eval)
    convert hproj using 1
    ext f
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨(f, u), hu, rfl⟩
    · rintro ⟨⟨g, u⟩, hu, rfl⟩
      exact ⟨u, hu⟩
  have hmeas := hclosed.measurableSet.preimage hrestrict
  convert hmeas using 1
  ext w
  exact ⟨fun ⟨u, hu, ha⟩ => ⟨⟨u, zero_le, hu⟩, ha⟩,
    fun ⟨u, ha⟩ => ⟨u.val, u.property.2, ha⟩⟩

private theorem hittingBtwn_level_mem (T : ℝ≥0) (a : ℝ) (w : C(ℝ≥0, ℝ))
    (hw : ∃ u ≤ T, a ≤ w u) :
    a ≤ w (Function.hittingBtwn w (Ici a) 0 T) := by
  -- The nonempty closed set of hitting times is compact, so its infimum belongs to it.
  have hex : ∃ u ∈ Icc 0 T, w u ∈ Ici a := by
    obtain ⟨u, hu, ha⟩ := hw
    exact ⟨u, ⟨zero_le, hu⟩, ha⟩
  have hcompact : IsCompact (Icc 0 T ∩ {u | w u ∈ Ici a}) :=
    isCompact_Icc.inter_right (isClosed_Ici.preimage w.continuous)
  have hmem := hcompact.sInf_mem (by
    obtain ⟨u, hu, ha⟩ := hex
    exact ⟨u, hu, ha⟩)
  rw [Function.hittingBtwn_def, ite_eq_left hex]
  exact hmem.2

private theorem hittingBtwn_level_le_iff (T t : ℝ≥0) (a : ℝ) (ht : t < T)
    (w : C(ℝ≥0, ℝ)) :
    Function.hittingBtwn w (Ici a) 0 T ≤ t ↔
      ∃ u ≤ t, a ≤ w u := by
  constructor
  · intro hle
    have hw : ∃ u ≤ T, a ≤ w u := by
      by_contra hno
      have hnone : ¬ ∃ u ∈ Icc 0 T, w u ∈ Ici a :=
        fun ⟨u, hu, ha⟩ => hno ⟨u, hu.2, ha⟩
      rw [Function.hittingBtwn_def, ite_eq_right hnone] at hle
      exact ht.not_ge hle
    exact ⟨_, hle, hittingBtwn_level_mem T a w hw⟩
  · rintro ⟨u, hu, ha⟩
    exact (Function.hittingBtwn_le_of_mem' (f := w) (A := Ici a)
      zero_le (hu.trans ht.le) ha).trans hu

/-- The reflection input to `lem:BBest` has a bounded level stopping time whose
hit event is measurable at that time and whose stopped value is the level. -/
theorem exists_capped_level_stop (T : ℝ≥0) (a : ℝ) (_hT : 0 < T) (ha : 0 < a) :
    ∃ (τ : C(ℝ≥0, ℝ) → ℝ≥0)
      (hτ : IsStoppingTime brownianNaturalFiltration
        (fun w => (τ w : WithTop ℝ≥0))),
      (∀ w, τ w ≤ T) ∧
      MeasurableSet[hτ.measurableSpace] {w : C(ℝ≥0, ℝ) | ∃ u ≤ T, a ≤ w u} ∧
      (∀ w ∈ {w : C(ℝ≥0, ℝ) | ∃ u ≤ T, a ≤ w u}, w 0 = 0 → w (τ w) = a) := by
  classical
  let τ (w : C(ℝ≥0, ℝ)) := Function.hittingBtwn w (Ici a) 0 T
  have hbound (w : C(ℝ≥0, ℝ)) : τ w ≤ T := Function.hittingBtwn_le w (Ici a) 0 T
  -- Before the cap, a stopping sublevel is exactly the hit event at that threshold.
  have hsub (t : ℝ≥0) (ht : t < T) :
      {w | (τ w : WithTop ℝ≥0) ≤ t} = {w : C(ℝ≥0, ℝ) | ∃ u ≤ t, a ≤ w u} := by
    ext w
    exact WithTop.coe_le_coe.trans (hittingBtwn_level_le_iff T t a ht w)
  have hτ : IsStoppingTime brownianNaturalFiltration
      (fun w => (τ w : WithTop ℝ≥0)) := by
    intro t
    by_cases ht : T ≤ t
    · have hall : {w | (τ w : WithTop ℝ≥0) ≤ t} = univ := by
        ext w
        exact iff_true_intro (WithTop.coe_le_coe.mpr ((hbound w).trans ht))
      rw [hall]
      exact MeasurableSet.univ
    · rw [hsub t (lt_of_not_ge ht)]
      exact measurableSet_level_hit t a
  refine ⟨τ, hτ, hbound, ?_, ?_⟩
  -- Intersecting the terminal hit event with each stopping sublevel uses only the past.
  · refine (hτ.measurableSet _).mpr ⟨?_, ?_⟩
    · exact le_iSup (fun t => brownianNaturalFiltration t) T _
        (measurableSet_level_hit T a)
    · intro t
      by_cases ht : T ≤ t
      · have hinter : {w : C(ℝ≥0, ℝ) | ∃ u ≤ T, a ≤ w u} ∩
            {w | (τ w : WithTop ℝ≥0) ≤ t} = {w | ∃ u ≤ T, a ≤ w u} := by
          ext w
          exact and_iff_left (WithTop.coe_le_coe.mpr ((hbound w).trans ht))
        rw [hinter]
        exact brownianNaturalFiltration.mono ht _ (measurableSet_level_hit T a)
      · have ht' : t < T := lt_of_not_ge ht
        rw [hsub t ht']
        have hinter : {w : C(ℝ≥0, ℝ) | ∃ u ≤ T, a ≤ w u} ∩
            {w | ∃ u ≤ t, a ≤ w u} = {w | ∃ u ≤ t, a ≤ w u} := by
          apply inter_eq_right.mpr
          rintro w ⟨u, hu, hwu⟩
          exact ⟨u, hu.trans ht'.le, hwu⟩
        rw [hinter]
        exact measurableSet_level_hit t a
  -- Continuity from zero crosses a before any upper-level hit, forcing equality at the first hit.
  · intro w hw hwzero
    have hlevel : a ≤ w (τ w) := hittingBtwn_level_mem T a w hw
    have hstart : w 0 ≤ a := by
      rw [hwzero]
      exact ha.le
    obtain ⟨u, hu, hua⟩ := intermediate_value_Icc (show 0 ≤ τ w from zero_le)
      w.continuous.continuousOn (show a ∈ Icc (w 0) (w (τ w)) from ⟨hstart, hlevel⟩)
    have hfirst : τ w ≤ u :=
      Function.hittingBtwn_le_of_mem' (f := w) (A := Ici a)
        hu.1 (hu.2.trans (hbound w)) hua.symm.le
    exact (le_antisymm hfirst hu.2) ▸ hua

end PathLaws

end
