/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntEpigraph.Geometry
import LeanPool.FPPFluctuations.Lattice.Strip.Fields
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Metrizable.Urysohn

/-!
Open hits of the compactified strip epigraph can be detected at countably many
grid points with rational last coordinates. On the compact ambient space,
open containment can then be tested by missing an open neighborhood of the
closed complement.
-/

public section

open CurvatureVariance MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

namespace FPPLattice

private theorem int_measurableSet_gridEpi_open_hit (μ : PtNorm 1) (t b q w : ℝ)
    (hq : 0 < q) (hw : 0 < w) (a c : ℤ)
    {U : Set (OnePoint (ℝ × ℝ × ℝ))} (hU : IsOpen U) :
    MeasurableSet {ω | ((intGridEpi μ t b q w hq hw a c ω :
      Set (OnePoint (ℝ × ℝ × ℝ))) ∩ U).Nonempty} := by
  by_cases hinfty : OnePoint.infty ∈ U
  · have heq : {ω | ((intGridEpi μ t b q w hq hw a c ω :
        Set (OnePoint (ℝ × ℝ × ℝ))) ∩ U).Nonempty} = univ := by
      refine eq_univ_of_forall fun ω => ?_
      refine ⟨OnePoint.infty, ?_, hinfty⟩
      rw [int_gridEpi_carrier]
      exact mem_insert _ _
    rw [heq]
    exact MeasurableSet.univ
  · let sample : ℤ × ℤ × ℚ → OnePoint (ℝ × ℝ × ℝ) :=
      fun p => ((intSpace t w hw a p.1, intSpace t w hw c p.2.1, (p.2.2 : ℝ)) : ℝ × ℝ × ℝ)
    let threshold : ℤ × ℤ × ℚ → ℝ :=
      fun p => q * (p.2.2 : ℝ) + scLinear μ t b (vtx c p.2.1 - vtx a p.1)
    let tests : ℤ × ℤ × ℚ → Set (Config 1) := fun p =>
      {ω | sample p ∈ U ∧ 0 ≤ threshold p ∧
        stripTime a c ω (vtx a p.1) (vtx c p.2.1) ≤ ENNReal.ofReal (threshold p)}
    have htests (p : ℤ × ℤ × ℚ) : MeasurableSet (tests p) :=
      (MeasurableSet.const _).inter ((MeasurableSet.const _).inter
        (measurableSet_le (measurable_stripTime a c _ _) measurable_const))
    have heq : {ω | ((intGridEpi μ t b q w hq hw a c ω :
        Set (OnePoint (ℝ × ℝ × ℝ))) ∩ U).Nonempty} = ⋃ p, tests p := by
      ext ω
      rw [mem_iUnion]
      constructor
      · rintro ⟨z, hz, hzU⟩
        rw [int_gridEpi_carrier, mem_insert_iff] at hz
        rcases hz with rfl | ⟨⟨x, y, v⟩, ⟨i, j, rfl, rfl, hnonneg, htime⟩, rfl⟩
        · exact (hinfty hzU).elim
        · let f : ℝ → OnePoint (ℝ × ℝ × ℝ) :=
            fun u => ((intSpace t w hw a i, intSpace t w hw c j, u) : ℝ × ℝ × ℝ)
          have hf : Continuous f :=
            OnePoint.continuous_coe.comp (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))
          obtain ⟨upper, hv, hsub⟩ := exists_Ico_subset_of_mem_nhds
            ((hU.preimage hf).mem_nhds (show v ∈ f ⁻¹' U from hzU)) (exists_gt v)
          obtain ⟨r, hr, hupper⟩ := exists_rat_btwn hv
          have hmono : q * v + scLinear μ t b (vtx c j - vtx a i) ≤ threshold (i, j, r) :=
            add_le_add (mul_le_mul_of_nonneg_left hr.le hq.le) le_rfl
          exact ⟨(i, j, r), hsub ⟨hr.le, hupper⟩, hnonneg.trans hmono,
            htime.trans (ENNReal.ofReal_le_ofReal hmono)⟩
      · rintro ⟨⟨i, j, r⟩, hrU, hnonneg, htime⟩
        refine ⟨sample (i, j, r), ?_, hrU⟩
        rw [int_gridEpi_carrier]
        exact mem_insert_of_mem _ ⟨_, ⟨i, j, rfl, rfl, hnonneg, htime⟩, rfl⟩
    rw [heq]
    exact MeasurableSet.iUnion htests

private theorem int_measurable_nonemptyCompacts_of_open_hit
    {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [SecondCountableTopology X]
    [MeasurableSpace (NonemptyCompacts X)] [BorelSpace (NonemptyCompacts X)]
    {f : Ω → NonemptyCompacts X}
    (hhit : ∀ U : Set X, IsOpen U → MeasurableSet {ω | ((f ω : Set X) ∩ U).Nonempty}) :
    Measurable f := by
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hcontain (U : Set X) (hU : IsOpen U) : MeasurableSet {ω | (f ω : Set X) ⊆ U} := by
    let R := {r : ℚ // 0 < r}
    let miss : R → Set Ω := fun r =>
      {ω | ((f ω : Set X) ∩ Metric.thickening (r.val : ℝ) Uᶜ).Nonempty}ᶜ
    have heq : {ω | (f ω : Set X) ⊆ U} = ⋃ r, miss r := by
      ext ω
      rw [mem_iUnion]
      constructor
      · intro hω
        have hsub : Uᶜ ⊆ (f ω : Set X)ᶜ := compl_subset_compl.mpr hω
        have hK : IsClosed (f ω : Set X) := (f ω).isCompact.isClosed
        obtain ⟨δ, hδ, hthick⟩ :=
          hU.isClosed_compl.isCompact.exists_thickening_subset_open hK.isOpen_compl hsub
        obtain ⟨r, hr, hrδ⟩ := exists_rat_btwn hδ
        refine ⟨⟨r, Rat.cast_pos.mp hr⟩, ?_⟩
        rintro ⟨x, hx, hxthick⟩
        exact hthick (Metric.thickening_mono hrδ.le Uᶜ hxthick) hx
      · rintro ⟨r, hr⟩
        intro x hx
        by_contra hxU
        have hrpos : 0 < (r.val : ℝ) := Rat.cast_pos.mpr r.property
        exact hr ⟨x, hx, Metric.self_subset_thickening hrpos _ hxU⟩
    rw [heq]
    exact MeasurableSet.iUnion fun _ => (hhit _ Metric.isOpen_thickening).compl
  apply measurable_of_isOpen
  intro V hV
  obtain ⟨S, hS, hSc, hVS⟩ :=
    NonemptyCompacts.isTopologicalBasis.exists_countable_biUnion_of_isOpen hV
  rw [hVS, preimage_iUnion₂]
  refine MeasurableSet.biUnion hSc fun B hB => ?_
  obtain ⟨u, ⟨hu, _, hU⟩, rfl⟩ := hS hB
  change MeasurableSet {ω | (f ω : Set X) ⊆ ⋃₀ u ∧ ∀ U ∈ u, ((f ω : Set X) ∩ U).Nonempty}
  have hinter : {ω | ∀ U ∈ u, ((f ω : Set X) ∩ U).Nonempty} =
      ⋂ U ∈ u, {ω | ((f ω : Set X) ∩ U).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter]
  have hall : MeasurableSet {ω | ∀ U ∈ u, ((f ω : Set X) ∩ U).Nonempty} := by
    rw [hinter]
    exact MeasurableSet.biInter hu.countable fun U hU' => hhit U (hU U hU')
  exact (hcontain _ (isOpen_sUnion hU)).inter hall

theorem int_measurable_gridEpi (μ : PtNorm 1) (t b q w : ℝ) (hq : 0 < q) (hw : 0 < w)
    (a c : ℤ) :
    @Measurable _ _ _ (borel intEpiSpace) (intGridEpi μ t b q w hq hw a c) :=
  int_measurable_nonemptyCompacts_of_open_hit
    (fun _ hU => int_measurableSet_gridEpi_open_hit μ t b q w hq hw a c hU)

end FPPLattice
