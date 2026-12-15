/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Topology.Algebra.IsUniformGroup.Basic
public import Mathlib.Topology.Metrizable.Uniformity
public import LeanPool.TopologyByExample.Spaces.SorgenfreyLine
public import LeanPool.TopologyByExample.Spaces.Telophase
public import LeanPool.TopologyByExample.Theorems.CompactHausdorffProperties
public import LeanPool.TopologyByExample.Theorems.PolishSpacesProperties

/-!
# Sharpenings and Counterexamples from Open-Problem Triage Batch 7

This module formalizes three knock-out results surfaced in Batch 7:

1. `firstCountable_t0_admitsGroup_metrizable` (Birkhoff–Kakutani): every first-countable `T₀`
   space admitting a topological group structure is metrizable.
2. `sorgenfreyLine_nowhereLocallyCompact`: the Sorgenfrey line is nowhere locally compact
   (together with `1`, knocking out `separable, zero-dimensional, nowhere-locally-compact =>
   admits-topological-group-structure` without `completely-metrizable`).
3. `telophase_hereditarilyParacompactSpace`: the telophase space is hereditarily paracompact
   (knocking out `hereditarily-paracompact, ccc, t1 => perfectly-normal` without `normal`).

This file was written by Antigravity (Google's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

/-! ## 1. Birkhoff–Kakutani: first-countable `T₀` groupable spaces are metrizable -/

/-- Every first-countable `T₀` space that admits a topological group structure is metrizable
(Birkhoff–Kakutani theorem). -/
theorem firstCountable_t0_admitsGroup_metrizable {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X] [T0Space X] [AdmitsTopologicalGroupStructure X] :
    MetrizableSpace X := by
  obtain ⟨g, htg⟩ := AdmitsTopologicalGroupStructure.out (X := X)
  let _ : Group X := g
  let _ : IsTopologicalGroup X := htg
  let _ : UniformSpace X := IsTopologicalGroup.rightUniformSpace X
  have : (uniformity X).IsCountablyGenerated := by
    change (Filter.comap (fun p : X × X ↦ p.2 * p.1⁻¹) (𝓝 (1 : X))).IsCountablyGenerated
    infer_instance
  exact UniformSpace.metrizableSpace

/-! ## 2. The Sorgenfrey line is nowhere locally compact -/

/-- The Sorgenfrey line is nowhere locally compact: every compact subset is countable, whereas
every nonempty open set contains an uncountable half-open interval. -/
theorem sorgenfreyLine_nowhereLocallyCompact : NowhereLocallyCompactSpace SorgenfreyLine where
  out K hK := by
    by_contra hne
    obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have hnhds : K ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx
    obtain ⟨b, hxb, hIco⟩ := (SorgenfreyLine.nhds_basis_Ico x).mem_iff.mp hnhds
    have hKcnt : K.Countable := SorgenfreyLine.countable_of_isCompact hK
    have hIoo_sub : Set.Ioo (SorgenfreyLine.toReal x) (SorgenfreyLine.toReal b) ⊆
        SorgenfreyLine.toReal '' K := by
      intro r hr
      refine ⟨SorgenfreyLine.toReal.symm r, hIco ⟨le_of_lt hr.1, hr.2⟩, by simp⟩
    have hcnt : (Set.Ioo (SorgenfreyLine.toReal x) (SorgenfreyLine.toReal b)).Countable :=
      (hKcnt.image _).mono hIoo_sub
    have hmk : Cardinal.mk (Set.Ioo (SorgenfreyLine.toReal x) (SorgenfreyLine.toReal b)) =
        Cardinal.continuum :=
      Cardinal.mk_Ioo_real (show SorgenfreyLine.toReal x < SorgenfreyLine.toReal b from hxb)
    have hle : Cardinal.mk (Set.Ioo (SorgenfreyLine.toReal x) (SorgenfreyLine.toReal b)) ≤
        Cardinal.aleph0 := by
      have : Countable (Set.Ioo (SorgenfreyLine.toReal x) (SorgenfreyLine.toReal b)) :=
        hcnt.to_subtype
      exact Cardinal.mk_le_aleph0
    rw [hmk] at hle
    exact Cardinal.aleph0_lt_continuum.not_ge hle

/-! ## 3. The telophase space is hereditarily paracompact -/

private theorem paracompactSpace_of_subset_compl_endpoint {S : Set Telophase} {b : Bool}
    (hb : WithOrigins.origin b ∉ S) : ParacompactSpace S := by
  have hsub : S ⊆ ({WithOrigins.origin b}ᶜ : Set Telophase) := fun z hz h ↦ hb (h ▸ hz)
  have hmet : MetrizableSpace ({WithOrigins.origin b}ᶜ : Set Telophase) := by
    cases b
    · exact (Homeomorph.metrizableSpace_iff
        Telophase.nonempty_homeomorph_compl_endpoint.2.some.symm).mp inferInstance
    · exact (Homeomorph.metrizableSpace_iff
        Telophase.nonempty_homeomorph_compl_endpoint.1.some.symm).mp inferInstance
  have : MetrizableSpace S := (Topology.IsEmbedding.inclusion hsub).metrizableSpace
  let _ : MetricSpace S := TopologicalSpace.metrizableSpaceMetric S
  infer_instance

/-- Every subspace of the telophase space is paracompact. -/
theorem telophase_hereditarilyParacompactSpace : HereditarilyParacompactSpace Telophase where
  out S := by
    classical
    by_cases h0 : WithOrigins.origin false ∈ S
    · by_cases h1 : WithOrigins.origin true ∈ S
      · refine ⟨fun α s hsOpen hsCov ↦ ?_⟩
        let p0 : S := ⟨WithOrigins.origin false, h0⟩
        let p1 : S := ⟨WithOrigins.origin true, h1⟩
        have hp0 : p0 ∈ ⋃ a, s a := hsCov ▸ mem_univ p0
        have hp1 : p1 ∈ ⋃ a, s a := hsCov ▸ mem_univ p1
        obtain ⟨a0, ha0⟩ := mem_iUnion.mp hp0
        obtain ⟨a1, ha1⟩ := mem_iUnion.mp hp1
        obtain ⟨V0, hV0o, hV0eq⟩ := isOpen_induced_iff.mp (hsOpen a0)
        obtain ⟨V1, hV1o, hV1eq⟩ := isOpen_induced_iff.mp (hsOpen a1)
        have hp0V0 : (WithOrigins.origin false : Telophase) ∈ V0 := by
          have : p0 ∈ Subtype.val ⁻¹' V0 := hV0eq.symm ▸ ha0
          exact this
        have hp1V1 : (WithOrigins.origin true : Telophase) ∈ V1 := by
          have : p1 ∈ Subtype.val ⁻¹' V1 := hV1eq.symm ▸ ha1
          exact this
        have hproj_cont :
            Continuous (fun z : S ↦ ((WithOrigins.proj z.val : unitInterval) : ℝ)) := by
          fun_prop
        have hex_r : ∃ r : ℝ, r < 1 ∧
            ∀ z : S, r < ((WithOrigins.proj z.val : unitInterval) : ℝ) → z ∈ s a0 ∪ s a1 := by
          have h0_nhds : (WithOrigins.chart false) ⁻¹' V0 ∈ 𝓝 (1 : unitInterval) :=
            (hV0o.preimage (WithOrigins.continuous_chart false)).mem_nhds hp0V0
          obtain ⟨δ0, hδ0, hball0⟩ := Metric.mem_nhds_iff.mp h0_nhds
          refine ⟨1 - δ0, by linarith, fun z hz ↦ ?_⟩
          obtain ⟨x, i, hx⟩ := WithOrigins.exists_mk z.val
          by_cases hx1 : x = 1
          · subst hx1
            cases i
            · exact Or.inl (by
                have : z = p0 := Subtype.ext hx.symm
                rwa [this])
            · exact Or.inr (by
                have : z = p1 := Subtype.ext hx.symm
                rwa [this])
          · have hmk : WithOrigins.chart false x = z.val := by
              rw [← hx, WithOrigins.chart_apply, WithOrigins.mk_eq_mk_iff]
              exact ⟨rfl, fun h ↦ (hx1 h).elim⟩
            have hproj_eq : WithOrigins.proj z.val = x := by
              rw [← hx, WithOrigins.proj_mk]
            have hdist : dist x (1 : unitInterval) < δ0 := by
              rw [Subtype.dist_eq, Real.dist_eq]
              have h1coe : ((1 : unitInterval) : ℝ) = 1 := rfl
              rw [h1coe]
              have hle : (x : ℝ) ≤ 1 := x.property.2
              rw [abs_of_nonpos (sub_nonpos.mpr hle)]
              rw [hproj_eq] at hz
              linarith
            have hzV0 : z.val ∈ V0 := hmk ▸ hball0 hdist
            exact Or.inl (by
              change z ∈ Subtype.val ⁻¹' V0 at hzV0
              rwa [hV0eq] at hzV0)
        obtain ⟨r, hr1, hrCov⟩ := hex_r
        let m : ℝ := (r + 1) / 2
        let m' : ℝ := (r + m) / 2
        have hrm' : r < m' := by dsimp [m', m]; linarith
        have hm'm : m' < m := by dsimp [m', m]; linarith
        have hm1 : m < 1 := by dsimp [m]; linarith
        let A : Set S := {z : S | ((WithOrigins.proj z.val : unitInterval) : ℝ) < m}
        have hAo : IsOpen A := isOpen_Iio.preimage hproj_cont
        have hA_para : ParacompactSpace A := by
          let A' : Set Telophase := (Subtype.val : S → Telophase) '' A
          have hnot1 : WithOrigins.origin true ∉ A' := by
            rintro ⟨z, hzA, hEq⟩
            have hlt : ((WithOrigins.proj z.val : unitInterval) : ℝ) < m := hzA
            rw [hEq] at hlt
            simp [WithOrigins.origin] at hlt
            linarith
          have : ParacompactSpace A' := paracompactSpace_of_subset_compl_endpoint hnot1
          let eA : A ≃ₜ A' :=
            { toFun := fun z ↦ ⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩
              invFun := fun w ↦ ⟨w.property.choose, w.property.choose_spec.1⟩
              left_inv := fun z ↦ Subtype.ext (Subtype.ext (by
                have h := (⟨z.val.val, ⟨z.val, z.property, rfl⟩⟩ : A').property.choose_spec.2
                exact h))
              right_inv := fun w ↦ Subtype.ext w.property.choose_spec.2
              continuous_toFun :=
                (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
              continuous_invFun := by
                refine Continuous.subtype_mk ?_ _
                refine Continuous.subtype_mk ?_ _
                convert (continuous_subtype_val (p := (· ∈ A'))) using 1
                funext w
                exact w.property.choose_spec.2 }
          exact (Homeomorph.paracompactSpace_iff eA).mpr inferInstance
        obtain ⟨β, t, htOpen, htCov, htLF, htSub⟩ :=
          ParacompactSpace.locallyFinite_refinement α (fun a ↦ (Subtype.val : A → S) ⁻¹' s a)
            (fun a ↦ (hsOpen a).preimage continuous_subtype_val)
            (by
              ext z
              simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
              have hmem : z.val ∈ ⋃ a, s a := hsCov ▸ mem_univ z.val
              exact mem_iUnion.mp hmem)
        let U' : β → Set S := fun b ↦
          ((Subtype.val : A → S) '' t b) ∩
            {z : S | ((WithOrigins.proj z.val : unitInterval) : ℝ) < m'}
        have hU'o : ∀ b, IsOpen (U' b) := fun b ↦
          (hAo.isOpenMap_subtype_val _ (htOpen b)).inter (isOpen_Iio.preimage hproj_cont)
        let ι := Option (Option β)
        let W : ι → Set S := fun
          | none => s a0
          | some none => s a1
          | some (some b) => U' b
        refine ⟨ι, W, ?_, ?_, ?_, ?_⟩
        · rintro (_ | _ | b)
          · exact hsOpen a0
          · exact hsOpen a1
          · exact hU'o b
        · ext z
          simp only [mem_iUnion, mem_univ, iff_true]
          by_cases hz : ((WithOrigins.proj z.val : unitInterval) : ℝ) < m'
          · have hzA : z ∈ A := lt_trans hz hm'm
            have hmem : (⟨z, hzA⟩ : A) ∈ ⋃ b, t b := htCov ▸ mem_univ _
            obtain ⟨b, hb⟩ := mem_iUnion.mp hmem
            exact ⟨some (some b), ⟨⟨z, hzA⟩, hb, rfl⟩, hz⟩
          · push Not at hz
            rcases hrCov z (lt_of_lt_of_le hrm' hz) with h | h
            · exact ⟨none, h⟩
            · exact ⟨some none, h⟩
        · intro z
          by_cases hzA : z ∈ A
          · obtain ⟨N, hNnhds, hNfin⟩ := htLF ⟨z, hzA⟩
            obtain ⟨O, hON, hOo, hzO⟩ := mem_nhds_iff.mp hNnhds
            refine ⟨(Subtype.val : A → S) '' O,
              (hAo.isOpenMap_subtype_val _ hOo).mem_nhds ⟨⟨z, hzA⟩, hzO, rfl⟩, ?_⟩
            have hsub_fin : {i : ι | (W i ∩ (Subtype.val : A → S) '' O).Nonempty} ⊆
                {none, some none} ∪ (fun b ↦ some (some b)) '' {b : β | (t b ∩ N).Nonempty} := by
              rintro (_ | _ | b) ⟨w, hwW, ⟨u, huO, rfl⟩⟩
              · exact Or.inl (Or.inl rfl)
              · exact Or.inl (Or.inr rfl)
              · refine Or.inr ⟨b, ?_, rfl⟩
                obtain ⟨⟨v, hvtb, hvEq⟩, -⟩ := hwW
                have hvu : v = u := Subtype.ext hvEq
                exact ⟨u, hvu ▸ hvtb, hON huO⟩
            exact (((Set.toFinite {none, some none}).union (hNfin.image _)).subset hsub_fin)
          · have hzo : m' < ((WithOrigins.proj z.val : unitInterval) : ℝ) := by
              have : m ≤ ((WithOrigins.proj z.val : unitInterval) : ℝ) := not_lt.mp hzA
              linarith
            let N : Set S := {w : S | m' < ((WithOrigins.proj w.val : unitInterval) : ℝ)}
            refine ⟨N, (isOpen_Ioi.preimage hproj_cont).mem_nhds hzo, ?_⟩
            have hsub_fin : {i : ι | (W i ∩ N).Nonempty} ⊆ {none, some none} := by
              rintro (_ | _ | b) ⟨w, hwW, hwN⟩
              · exact Or.inl rfl
              · exact Or.inr rfl
              · have hlt : ((WithOrigins.proj w.val : unitInterval) : ℝ) < m' := hwW.2
                have hgt : m' < ((WithOrigins.proj w.val : unitInterval) : ℝ) := hwN
                linarith
            exact (Set.toFinite {none, some none}).subset hsub_fin
        · rintro (_ | _ | b)
          · exact ⟨a0, Subset.rfl⟩
          · exact ⟨a1, Subset.rfl⟩
          · obtain ⟨a, ha⟩ := htSub b
            refine ⟨a, ?_⟩
            rintro z ⟨⟨u, hut, rfl⟩, -⟩
            exact ha hut
      · exact paracompactSpace_of_subset_compl_endpoint h1
    · exact paracompactSpace_of_subset_compl_endpoint h0

end TopologyByExample
