/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Analytic.PositivePivotCriticalTransport
public import LeanPool.C179Clock.C179Analytic.RankZeroCriticalCountable
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # All Critical Host Null

Support for the physical clock synchronization theorem. -/

public section

namespace C179Analytic.AllCriticalHostNull
open Set Filter Topology MeasureTheory MeasureTheory.Measure RecurrenceCountableAtlas
  FourHostOriginalFitSections CriticalSliceFubini RankZeroCriticalCountable
    PositivePivotCriticalTransport

/-- Analytic Sard in Euclidean chart coordinates. Prove by strong induction
on the source dimension, reducing one nonzero derivative coordinate at a
time using the pivot chart and exact critical-image slicing. -/
theorem analytic_critical_values_haar_null (m n : ℕ) {W : Set (Coord m)} (hW : IsOpen W)
    (F : Coord m → Coord n) (hF : AnalyticOnNhd ℝ F W)
    (μ : Measure (Coord n)) [IsAddHaarMeasure μ] :
    μ (F '' {z ∈ W | ¬ Function.Surjective (fderiv ℝ F z)}) = 0 := by
  classical
  induction m using Nat.strong_induction_on generalizing n with
  | ind m IH =>
    cases n with
    | zero =>
      have he : {z ∈ W | ¬ Function.Surjective (fderiv ℝ F z)} = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        rintro z ⟨_,hn⟩
        exact hn (fun y => ⟨0,Subsingleton.elim _ _⟩)
      rw [he,image_empty,measure_empty]
    | succ n =>
      let C := {z ∈ W | ¬ Function.Surjective (fderiv ℝ F z)}
      let Z := F '' {z ∈ W | fderiv ℝ F z = 0}
      have hZ : μ Z = 0 := (analytic_rank_zero_values_countable hW F hF).measure_zero μ
      let Fam := {V : Set (Coord m) | IsOpen V ∧ μ (F '' (V ∩ C)) = 0}
      have hcov {x : Coord m} (hx : x ∈ W) (hd : fderiv ℝ F x ≠ 0) :
          x ∈ ⋃₀ Fam := by
        obtain ⟨m',n',hm',_,A,e,G,hxe,hsub,hG,_,htr⟩ :=
          positive_pivot_chart_critical_image hW hx F hF hd
        have hl : m' < m := by omega
        let H : (ℝ × Coord m') → ℝ × Coord n' := fun t => (t.1,G t)
        let J := H '' {t ∈ e.target | ¬ Function.Surjective (fderiv ℝ H t)}
        have hs (a : ℝ) : (addHaar : Measure (Coord n')) ((fun z => G (a,z)) ''
            {z | (a,z) ∈ e.target ∧ ¬ Function.Surjective (fderiv ℝ (fun z => G (a,z)) z)}) = 0 :=
              by
          let S := Prod.mk a ⁻¹' e.target
          have ha : AnalyticOnNhd ℝ (fun z => G (a,z)) S := fun z hz =>
            (hG _ hz).comp (analyticAt_const.prod analyticAt_id)
          exact IH m' hl n' (e.open_target.preimage (continuous_const.prodMk continuous_id)) _ ha
            addHaar
        have hj : ((addHaar : Measure ℝ).prod (addHaar : Measure (Coord n'))) J = 0 :=
          pivot_critical_image_null_of_slice_null e.open_target G hG addHaar addHaar
            (Filter.Eventually.of_forall hs)
        have hac : μ.map A ≪ ((addHaar : Measure ℝ).prod (addHaar : Measure (Coord n'))) :=
          absolutelyContinuous_isAddHaarMeasure _ _
        have hpre : μ (A ⁻¹' J) = 0 := preimage_null_of_map_null
          A.continuous.measurable.aemeasurable (hac hj)
        refine ⟨e.source,⟨e.open_source,measure_mono_null ?_ hpre⟩,hxe⟩
        rintro _ ⟨y,⟨hy,hc⟩,rfl⟩
        exact htr y hy hc.2
      obtain ⟨T,hTc,hTF,he⟩ := TopologicalSpace.isOpen_sUnion_countable Fam (fun _ h => h.1)
      let : Countable T := hTc.to_subtype
      have hT : μ (⋃ i : T, F '' (i.val ∩ C)) = 0 :=
        measure_iUnion_null (fun i => (hTF i.property).2)
      apply measure_mono_null _ (measure_union_null hZ hT)
      rintro _ ⟨x,hx,rfl⟩
      by_cases hz : fderiv ℝ F x = 0
      · exact Or.inl ⟨x,⟨hx.1,hz⟩,rfl⟩
      · obtain ⟨V,hVT,hxV⟩ := (he.symm ▸ hcov hx.1 hz : x ∈ ⋃₀ T)
        exact Or.inr (mem_iUnion.mpr ⟨⟨V,hVT⟩,x,⟨hxV,hx⟩,rfl⟩)

/-- One measurable null host-value set before choosing any fit. Every
original recurrence fit outside it receives its own analytic section
through its original eight coordinates, projecting to all four host
coordinates. No restriction on the ranks/dimensions of the atlas charts. -/
theorem common_four_host_Haar_null_original_fit_sections {U : Set (Coord 8)} (hU : IsOpen U)
    (Y : Fin 13 → Coord 8 → ℝ) (hY : ∀ j, AnalyticOnNhd ℝ (Y j) U)
    (μ : Measure (Coord 4)) [IsAddHaarMeasure μ] :
    ∃ N : Set (Coord 4), MeasurableSet N ∧ μ N = 0 ∧
      ∀ x ∈ fits U Y, host x ∉ N →
        ∃ (B : Set (Coord 4)) (σ : Coord 4 → Coord 8), IsOpen B ∧ host x ∈ B ∧
          AnalyticOnNhd ℝ σ B ∧ σ (host x) = x ∧ ∀ s ∈ B, σ s ∈ fits U Y ∧ host (σ s) = s := by
  classical
  obtain ⟨A,hAc,_,m,W,φ,hcharts,hfit⟩ := four_host_section_through_every_original_fit hU Y hY
  let : Countable A := hAc.to_subtype
  let C (i : A) := (host ∘ φ i) '' {z ∈ W i | ¬ Function.Surjective (fderiv ℝ (host ∘ φ i) z)}
  have hN (i : A) : μ (C i) = 0 := by
    apply analytic_critical_values_haar_null (m i) 4 (hcharts i).2.1 (host ∘ φ i) _ μ
    intro z hz
    have hh : AnalyticAt ℝ host (φ i z) := by
      apply analyticAt_pi_iff.mpr
      intro j
      exact (ContinuousLinearMap.proj (R := ℝ) (Fin.castAdd 4 j) : Coord 8 →L[ℝ] ℝ).analyticAt (φ i
        z)
    exact hh.comp
      ((hcharts i).2.2.1 z hz)
  obtain ⟨N,hsub,hm,h0⟩ := exists_measurable_superset_of_null (measure_iUnion_null hN)
  exact ⟨N,hm,h0,fun x hx hn => (hfit x hx).resolve_left (fun h => hn (hsub h))⟩

end C179Analytic.AllCriticalHostNull
