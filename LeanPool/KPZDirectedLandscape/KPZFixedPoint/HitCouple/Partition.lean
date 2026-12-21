/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.KPZFixedPoint.HitCouple.CoreBoundaries
import Mathlib.Topology.Algebra.Module.Cardinality

/-! Finite rectangular partitions from continuum-null coordinate cuts. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.KPZFixedPoint

private def coord (i : Fin 3) (p : HitPoint) : ℝ := ![p.1, p.2.1, p.2.2] i

private theorem coord_continuous (i : Fin 3) : Continuous (coord i) := by
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

private theorem dist_lt_of_coords {x y : HitPoint} {d : ℝ}
    (h : ∀ i, |coord i x - coord i y| < d) : dist x y < d := by
  simpa only [Prod.dist_eq, Real.dist_eq, max_lt_iff] using ⟨h 0, h 1, h 2⟩

private theorem exists_null_level (μ : Measure HitPoint) [SFinite μ]
    (i : Fin 3) {a b : ℝ} (hab : a < b) :
    ∃ t ∈ Ioo a b, μ (coord i ⁻¹' {t}) = 0 := by
  let S : ℝ → Set HitPoint := fun t => coord i ⁻¹' {t}
  have hS : ∀ t, MeasurableSet (S t) := fun t => (coord_continuous i).measurable
    (measurableSet_singleton t)
  have hd : Pairwise (fun i j => Disjoint (S i) (S j)) := by
    intro x y hxy
    exact (disjoint_singleton.mpr hxy).preimage _
  have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hS hd
  obtain ⟨t, ht, ht'⟩ := hc.dense_compl ℝ |>.inter_open_nonempty _ isOpen_Ioo (nonempty_Ioo.mpr hab)
  exact ⟨t, ht, le_antisymm (le_of_not_gt (show ¬ 0 < μ (S t) from ht')) bot_le⟩

private theorem null_frontier_finite_inter {ι : Type} [Finite ι] (μ : Measure HitPoint)
    (S : ι → Set HitPoint) (hS : ∀ i, μ (frontier (S i)) = 0) :
    μ (frontier (⋂ i, S i)) = 0 := by
  apply measure_mono_null (t := ⋃ i, frontier (S i)) _ (measure_iUnion_null hS)
  rw [frontier, interior_iInter_of_finite]
  intro p hp
  rw [mem_iUnion]
  by_contra! h
  apply hp.2
  rw [mem_iInter]
  intro i
  exact not_not.mp fun hpi => h i
    ⟨closure_mono (iInter_subset S i) hp.1, hpi⟩

/-- Intersect the core with the atoms of finitely many coordinate cuts. Each atom
is a rectangle, with endpoints determined by its choices at the cuts. -/
theorem hitCouple_partition {k : ℕ} (h : TASEP.PackedWedge k) (R d : ℝ)
    (hd : 0 < d) (hnull : continuumHitMeasure h (frontier (hitCore R)) = 0) :
    ∃ (ι : Type) (_ : Fintype ι) (S : ι → Set HitPoint),
      (∀ i, MeasurableSet (S i)) ∧ Pairwise (fun i j => Disjoint (S i) (S j)) ∧ (⋃ i, S i) = hitCore
        R ∧
      (∀ i, IsCompact (closure (S i))) ∧ (∀ i, continuumHitMeasure h (frontier (S i)) = 0) ∧
      ∀ i x y, x ∈ S i → y ∈ S i → dist x y < d := by
  classical
  let μ := continuumHitMeasure h
  have hl (x : HitPoint) (i : Fin 3) := exists_null_level μ i
    (show coord i x - d / 2 < coord i x by linarith)
  have hu (x : HitPoint) (i : Fin 3) := exists_null_level μ i
    (show coord i x < coord i x + d / 2 by linarith)
  choose l hlbox hlnull using hl
  choose u hubox hunull using hu
  let U (x : HitPoint) := ⋂ i, coord i ⁻¹' Ioo (l x i) (u x i)
  have hU (x : HitPoint) : IsOpen (U x) :=
    isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (coord_continuous i)
  have hcover : Metric.closedBall (0 : HitPoint) R ⊆ ⋃ x, U x := by
    intro x _
    exact mem_iUnion.mpr ⟨x, mem_iInter.mpr fun i => ⟨(hlbox x i).2, (hubox x i).1⟩⟩
  obtain ⟨t, ht⟩ := (isCompact_closedBall (0 : HitPoint) R).elim_finite_subcover U hU hcover
  let J := t × Fin 3 × Bool
  let v (j : J) : ℝ := if j.2.2 then u j.1 j.2.1 else l j.1 j.2.1
  let H (j : J) := coord j.2.1 ⁻¹' Iio (v j)
  have hH (j : J) : MeasurableSet (H j) :=
    (isOpen_Iio.preimage (coord_continuous j.2.1)).measurableSet
  have hface (j : J) : μ (frontier (H j)) = 0 := by
    apply measure_mono_null ((coord_continuous j.2.1).frontier_preimage_subset _)
    rw [frontier_Iio]
    cases hb : j.2.2
    · simpa only [v, hb, Bool.false_eq_true, ite_false] using hlnull j.1 j.2.1
    · simpa only [v, hb, ite_true] using hunull j.1 j.2.1
  let C (a : J → Bool) (j : J) := if a j then H j else (H j)ᶜ
  let S (a : J → Bool) := hitCore R ∩ ⋂ j, C a j
  have hball : hitCore R ⊆ Metric.closedBall (0 : HitPoint) R := by
    rw [hitCouple_core_eq_ball]
    exact Metric.ball_subset_closedBall
  have hsub (a : J → Bool) : S a ⊆ hitCore R := inter_subset_left
  refine ⟨J → Bool, inferInstance, S, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    refine ((hitCouple_core_eq_ball R).symm ▸ Metric.isOpen_ball.measurableSet).inter
      (MeasurableSet.iInter fun j => ?_)
    cases ha : a j <;> simp [C, ha, hH j, (hH j).compl]
  · intro a b hab
    refine disjoint_left.2 fun p hp hq => hab (funext fun j => ?_)
    have hpa := mem_iInter.mp hp.2 j
    have hpb := mem_iInter.mp hq.2 j
    cases ha : a j <;> cases hb : b j <;> simp_all [C]
  · apply Subset.antisymm (iUnion_subset hsub)
    intro p hp
    let a (j : J) : Bool := decide (p ∈ H j)
    exact mem_iUnion.mpr ⟨a, hp, mem_iInter.mpr fun j => by
      by_cases hj : p ∈ H j <;> simp [C, a, hj]⟩
  · intro a
    refine (isCompact_closedBall (0 : HitPoint) R).of_isClosed_subset isClosed_closure ?_
    exact closure_minimal ((hsub a).trans hball) Metric.isClosed_closedBall
  · intro a
    refine null_frontier_inter hnull (null_frontier_finite_inter μ (C a) fun j => ?_)
    cases ha : a j <;> simp only [C, ha, Bool.false_eq_true, ite_false, ite_true, frontier_compl,
      hface]
  · intro a x y hx hy
    obtain ⟨z, hz, hzx⟩ := mem_iUnion₂.mp (ht (hball (hsub a hx)))
    apply dist_lt_of_coords
    intro i
    have hxbox := mem_iInter.mp hzx i
    have hsign (j : J) : x ∈ H j ↔ y ∈ H j := by
      have hxp := mem_iInter.mp hx.2 j
      have hyp := mem_iInter.mp hy.2 j
      cases ha : a j <;> simp only [C, ha, Bool.false_eq_true, ite_false, ite_true,
        mem_compl_iff] at hxp hyp
      · exact iff_of_false hxp hyp
      · exact iff_of_true hxp hyp
    have hyl : l z i ≤ coord i y := by
      apply le_of_not_gt
      intro hh
      have he : x ∈ H (⟨z, hz⟩, i, false) := (hsign _).2 (by simpa [H, v] using hh)
      exact (not_lt_of_ge hxbox.1.le) (by simpa [H, v] using he)
    have hyu : coord i y < u z i :=
      (hsign (⟨z, hz⟩, i, true)).1 (by simpa [H, v] using hxbox.2)
    have hl := (hlbox z i).1
    have hu := (hubox z i).2
    exact abs_lt.mpr ⟨by linarith only [hxbox.1, hyu, hl, hu],
      by linarith only [hxbox.2, hyl, hl, hu]⟩

end KPZDirectedLandscape.KPZFixedPoint
