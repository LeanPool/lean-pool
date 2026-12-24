/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySheetCentralOccupation
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicTree
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.FiniteExtremalGeodesicMeasurable

/-! # Airy close path meeting indicator -/

@[expose] public section

open Set MeasureTheory

namespace PathLaws.DL

/-- The completed-graph meeting event used for property 4 before DOV L:sheet-lem.
It supplies the common point used by `greatestOptimizer_occupation_sandwich_cancellation`;
the source's non-disjoint event implies it, so its probability inherits any lower bound.
The almost-sure countable selection remains a separate step. -/
def greatestOptimizerMeeting {N : ℕ} (l r : Fin (N + 1)) (hlr : l ≤ r)
    (a b : TimeInterval) : Set (RowProfiles N) :=
  {f | ∃ (s : ℝ) (q : Fin (N + 1)),
    pathOccupies l r a (greatestOptimizer (rowSlice f l r hlr) a) s q ∧
    pathOccupies l r b (greatestOptimizer (rowSlice f l r hlr) b) s q}

/-- DOV L:mono-path and `common_path_value_occupies`: non-disjoint actual
ordered greatest paths meet in their completed graphs. -/
theorem not_adjacentDisjoint_implies_greatestOptimizerMeeting {N : ℕ}
    (f : RowProfiles N) (l r : Fin (N + 1)) (hlr : l ≤ r)
    (a b : TimeInterval) (ha : a.val.1 ≤ b.val.1) (hb : a.val.2 ≤ b.val.2)
    (p : Path (r.val - l.val) (N + 1 - l.val) a)
    (q : Path (r.val - l.val) (N + 1 - l.val) b)
    (hp : HasJumpTimes p (greatestOptimizer (rowSlice f l r hlr) a))
    (hq : HasJumpTimes q (greatestOptimizer (rowSlice f l r hlr) b))
    (h : ¬ AdjacentDisjoint p q) : f ∈ greatestOptimizerMeeting l r hlr a b := by
  -- Failure of strict order gives a common interior time with reversed inequality.
  simp only [AdjacentDisjoint, not_forall] at h
  obtain ⟨s, hs, ht, hnot⟩ := h
  have hs' : s ∈ Icc a.val.1 a.val.2 := ⟨hs.1.le, hs.2.le⟩
  have ht' : s ∈ Icc b.val.1 b.val.2 := ⟨ht.1.le, ht.2.le⟩
  -- Ordered jump times force the opposite inequality of actual ranks.
  have hm := (extremalOptimizer_mono (rowSlice f l r hlr) a b ha hb).2
  have hle := path_values_mono_of_jump_times p q _ _ hp hq hm s hs' ht'
  have heq : p.val ⟨s, hs'⟩ = q.val ⟨s, ht'⟩ := le_antisymm hle (le_of_not_gt hnot)
  -- Convert the shared local row into the corresponding ambient row.
  obtain ⟨j, _, hj, hk⟩ := common_path_value_occupies p q _ _ hp hq s hs' ht' heq
  let w : Fin (N + 1) := ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩
  refine ⟨s, w, ?_, ?_⟩
  · obtain ⟨i, hi, h₁, h₂⟩ := hj
    have : i = j := Fin.ext (by simpa using hi)
    subst i
    exact ⟨j, rfl, h₁, h₂⟩
  · obtain ⟨i, hi, h₁, h₂⟩ := hk
    have : i = j := Fin.ext (by simpa using hi)
    subst i
    exact ⟨j, rfl, h₁, h₂⟩

/-- DOV L:sheet-lem, property 4: a meeting persists as both starts move
inward, by `greatestOptimizer_occupies_between`, including simultaneous jumps. -/
theorem greatestOptimizerMeeting_inward {N : ℕ} (f : RowProfiles N)
    (l r : Fin (N + 1)) (hlr : l ≤ r) (a b c d : TimeInterval)
    (hac₁ : a.val.1 ≤ c.val.1) (hcd₁ : c.val.1 ≤ d.val.1)
    (hdb₁ : d.val.1 ≤ b.val.1)
    (hac₂ : a.val.2 ≤ c.val.2) (hcd₂ : c.val.2 ≤ d.val.2)
    (hdb₂ : d.val.2 ≤ b.val.2)
    (h : f ∈ greatestOptimizerMeeting l r hlr a b) :
    f ∈ greatestOptimizerMeeting l r hlr c d := by
  -- Squeeze both new paths between the same outer occupied graphs.
  obtain ⟨s, q, ha, hb⟩ := h
  exact ⟨s, q, greatestOptimizer_occupies_between f hlr a c b hac₁
    (hcd₁.trans hdb₁) hac₂ (hcd₂.trans hdb₂) ha hb,
    greatestOptimizer_occupies_between f hlr a d b (hac₁.trans hcd₁)
      hdb₁ (hac₂.trans hcd₂) hdb₂ ha hb⟩

/-- DOV L:sheet-lem, property 4: the completed-graph meeting event is
measurable, by `measurable_greatestOptimizer` and finite row intersection. -/
theorem measurableSet_greatestOptimizerMeeting {N : ℕ}
    (l r : Fin (N + 1)) (hlr : l ≤ r) (a b : TimeInterval) :
    MeasurableSet (greatestOptimizerMeeting l r hlr a b) := by
  -- Restriction to the row slice is a continuous coordinate projection.
  have hslice : Continuous (fun f : RowProfiles N => rowSlice f l r hlr) := by
    apply continuous_pi
    intro j
    exact continuous_apply _
  let A := fun f : RowProfiles N => greatestOptimizer (rowSlice f l r hlr) a
  let B := fun f : RowProfiles N => greatestOptimizer (rowSlice f l r hlr) b
  have hA : Measurable A := (measurable_greatestOptimizer a).comp hslice.measurable
  have hB : Measurable B := (measurable_greatestOptimizer b).comp hslice.measurable
  -- Each row intersection is the max-entrance versus min-exit test.
  have he : greatestOptimizerMeeting l r hlr a b =
      ⋃ j : Fin (r.val - l.val + 1), {f |
        max (Simplex.withEndpoints _ a.val.1 a.val.2 (A f).val j.castSucc)
            (Simplex.withEndpoints _ b.val.1 b.val.2 (B f).val j.castSucc) ≤
        min (Simplex.withEndpoints _ a.val.1 a.val.2 (A f).val j.succ)
            (Simplex.withEndpoints _ b.val.1 b.val.2 (B f).val j.succ)} := by
    ext f
    simp only [greatestOptimizerMeeting, mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨s, q, ⟨i, hi, hi₁, hi₂⟩, ⟨j, hj, hj₁, hj₂⟩⟩
      have hij : i = j := Fin.ext (by omega)
      subst j
      exact ⟨i, le_trans (max_le hi₁ hj₁) (le_min hi₂ hj₂)⟩
    · rintro ⟨j, hj⟩
      let s := max (Simplex.withEndpoints _ a.val.1 a.val.2 (A f).val j.castSucc)
        (Simplex.withEndpoints _ b.val.1 b.val.2 (B f).val j.castSucc)
      let q : Fin (N + 1) := ⟨l.val + j.val, by have := j.isLt; have := r.isLt; omega⟩
      exact ⟨s, q, ⟨j, rfl, le_max_left _ _, (le_min_iff.mp hj).1⟩,
        ⟨j, rfl, le_max_right _ _, (le_min_iff.mp hj).2⟩⟩
  rw [he]
  apply MeasurableSet.iUnion
  intro j
  exact measurableSet_le (((continuous_jumpCoordinate a j.castSucc).measurable.comp hA).max
    ((continuous_jumpCoordinate b j.castSucc).measurable.comp hB))
    (((continuous_jumpCoordinate a j.succ).measurable.comp hA).min
      ((continuous_jumpCoordinate b j.succ).measurable.comp hB))

end PathLaws.DL
