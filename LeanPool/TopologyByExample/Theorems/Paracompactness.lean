/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.EMetricSpace.Paracompact
public import Mathlib.Topology.Metrizable.Uniformity
public import LeanPool.TopologyByExample.Theorems.GridProperties

/-!
# Paracompactness, countable paracompactness and the countable chain condition

This file proves the implications between paracompactness, countable paracompactness, the
countable chain condition and the compactness properties, and three general theorems about
countable paracompactness. No separation axiom is built into any of the definitions, and none is
assumed below unless it is stated.

## Main statements

* `Topology.IsClosedEmbedding.countablyParacompactSpace`: a closed subspace of a countably
  paracompact space is countably paracompact.
* `TopologyByExample.paracompactSpace_iff_sets`: paracompactness stated for covers that are sets
  of open sets.
* `LocallyFinite.finite_nonempty_of_countablyCompactSpace`: in a countably
  compact space a locally finite family has only finitely many nonempty members; hence
  `TopologyByExample.compactSpace_of_paracompactSpace_of_countablyCompactSpace`.
* `LocallyFinite.countable_nonempty_of_ccc`: in a space with the countable chain
  condition a locally finite family of open sets has only countably many nonempty members; hence
  `TopologyByExample.lindelofSpace_of_paracompactSpace_of_ccc`.
* `TopologyByExample.paracompactSpace_of_regularSpace_of_lindelofSpace`: a regular Lindelöf space
  is paracompact.
* `TopologyByExample.paracompactSpace_of_lindelofSpace_of_countablyParacompactSpace`: a Lindelöf
  countably paracompact space is paracompact.
* `TopologyByExample.CountablyParacompactSpace.exists_open_iInter_closure_eq_empty`: in a countably
  paracompact space a decreasing sequence of closed sets with empty intersection is enlarged to a
  sequence of open sets whose closures have empty intersection (one direction of Ishikawa's
  characterisation).
* `IsClosed.not_countablyParacompactSpace_of_continuum_le_mk`: a separable space
  with a closed discrete subset of cardinality at least `𝔠` is not countably paracompact.
* `TopologyByExample.countablyParacompactSpace_of_isCountablyCompact`: a space whose points outside
  a countably compact set are isolated is countably paracompact.

## Tags

paracompact, countably paracompact, countable chain condition, Lindelöf, Jones's lemma

This file was written by Claude (Anthropic's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Filter Topology TopologicalSpace

namespace TopologyByExample

universe u v

variable {X : Type u} [TopologicalSpace X]

/-! ### Families of sets -/

/-- The family of members of a set of sets is locally finite if and only if every point has a
neighbourhood meeting only finitely many of the members. -/
theorem locallyFinite_subtype_iff {V : Set (Set X)} :
    LocallyFinite (fun v : V ↦ (v : Set X)) ↔
      ∀ x, ∃ t ∈ 𝓝 x, {v ∈ V | (v ∩ t).Nonempty}.Finite := by
  unfold LocallyFinite
  refine forall_congr' fun x ↦ exists_congr fun t ↦ and_congr_right fun _ ↦ ?_
  have : Subtype.val '' {v : V | ((v : Set X) ∩ t).Nonempty} = {v ∈ V | (v ∩ t).Nonempty} := by
    ext v
    simp [and_comm]
  rw [← this, finite_image_iff Subtype.val_injective.injOn]

/-- A space is paracompact if and only if every cover by a set of open sets has a locally finite
refinement that is a set of open sets covering the space. -/
theorem paracompactSpace_iff_sets : ParacompactSpace X ↔
    ∀ U : Set (Set X), (∀ u ∈ U, IsOpen u) → ⋃₀ U = univ →
      ∃ V : Set (Set X), (∀ v ∈ V, IsOpen v) ∧ ⋃₀ V = univ ∧
        LocallyFinite (fun v : V ↦ (v : Set X)) ∧ ∀ v ∈ V, ∃ u ∈ U, v ⊆ u := by
  refine ⟨fun h U hUo hU ↦ ?_, fun h ↦ ⟨fun α s hso hs ↦ ?_⟩⟩
  · obtain ⟨β, t, hto, ht, htf, hts⟩ := h.locallyFinite_refinement U Subtype.val
      (fun u ↦ hUo u u.property) (by rwa [← sUnion_eq_iUnion])
    refine ⟨range t, forall_mem_range.2 hto, by rwa [sUnion_range], htf.on_range,
      forall_mem_range.2 fun b ↦ ?_⟩
    obtain ⟨u, hu⟩ := hts b
    exact ⟨u, u.property, hu⟩
  · obtain ⟨V, hVo, hV, hVf, hVs⟩ :=
      h (range s) (forall_mem_range.2 hso) (by rwa [sUnion_range])
    refine ⟨V, Subtype.val, fun v ↦ hVo v v.property, by rwa [← sUnion_eq_iUnion], hVf, fun v ↦ ?_⟩
    obtain ⟨_, ⟨a, rfl⟩, hv⟩ := hVs v v.property
    exact ⟨a, hv⟩

/-! ### Implications that Mathlib already proves -/

/-- A compact space is paracompact. -/
theorem paracompactSpace_of_compactSpace [CompactSpace X] : ParacompactSpace X :=
  inferInstance

/-- A pseudometrizable (in particular, a metrizable) space is paracompact (A. H. Stone's
theorem). -/
theorem paracompactSpace_of_pseudoMetrizableSpace [PseudoMetrizableSpace X] :
    ParacompactSpace X := by
  let _ : PseudoMetricSpace X := pseudoMetrizableSpacePseudoMetric X
  infer_instance

/-- A paracompact Hausdorff space is normal (Dieudonné's theorem). -/
theorem normalSpace_of_paracompactSpace_of_t2Space [ParacompactSpace X] [T2Space X] :
    NormalSpace X :=
  inferInstance

/-- A paracompact regular space is normal. -/
theorem normalSpace_of_paracompactSpace_of_regularSpace [ParacompactSpace X] [RegularSpace X] :
    NormalSpace X :=
  inferInstance

/-- A paracompact space whose second factor is compact has a paracompact product. -/
theorem paracompactSpace_prod_of_compactSpace {Y : Type v} [TopologicalSpace Y]
    [ParacompactSpace X] [CompactSpace Y] : ParacompactSpace (X × Y) :=
  inferInstance

/-! ### Countable paracompactness -/

namespace CountablyParacompactSpace

/-- A paracompact space is countably paracompact. -/
instance (priority := 100) of_paracompactSpace [ParacompactSpace X] :
    CountablyParacompactSpace X :=
  ⟨fun U _ hUo hU ↦ paracompactSpace_iff_sets.1 ‹_› U hUo hU⟩

/-- A countably compact space is countably paracompact: a finite subcover is a locally finite
refinement. -/
instance (priority := 100) of_countablyCompactSpace [CountablyCompactSpace X] :
    CountablyParacompactSpace X := by
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  obtain ⟨t, htU, htf, ht⟩ :=
    (CountablyCompactSpace.isCountablyCompact_univ (E := X)).elim_finite_subcover_image hUc
      (U := id) hUo (by simp only [id, ← sUnion_eq_biUnion, hU, subset_univ])
  simp only [id] at ht
  have := htf.to_subtype
  refine ⟨t, fun v hv ↦ hUo v (htU hv), ?_, locallyFinite_of_finite _,
    fun v hv ↦ ⟨v, htU hv, subset_rfl⟩⟩
  rw [sUnion_eq_biUnion]
  exact univ_subset_iff.1 ht

end CountablyParacompactSpace

/-- A Lindelöf countably paracompact space is paracompact. -/
theorem paracompactSpace_of_lindelofSpace_of_countablyParacompactSpace [LindelofSpace X]
    [CountablyParacompactSpace X] : ParacompactSpace X := by
  refine paracompactSpace_iff_sets.2 fun U hUo hU ↦ ?_
  obtain ⟨c, hcU, hcc, hc⟩ := (isLindelof_univ (X := X)).elim_countable_subcover_image (c := id)
    hUo (by simp only [id, ← sUnion_eq_biUnion, hU, subset_univ])
  simp only [id] at hc
  obtain ⟨V, hVo, hV, hVf, hVc⟩ := CountablyParacompactSpace.locallyFinite_refinement c hcc
    (fun u hu ↦ hUo u (hcU hu)) (by rw [sUnion_eq_biUnion]; exact univ_subset_iff.1 hc)
  exact ⟨V, hVo, hV, hVf, fun v hv ↦
    let ⟨u, hu, hvu⟩ := hVc v hv
    ⟨u, hcU hu, hvu⟩⟩

/-! ### Countably compact paracompact spaces -/

/-- In a countably compact space a locally finite family of sets has only finitely many nonempty
members: points chosen in infinitely many of them would have a cluster point, every neighbourhood
of which meets infinitely many members. -/
theorem _root_.LocallyFinite.finite_nonempty_of_countablyCompactSpace [CountablyCompactSpace X]
    {ι : Type*} {f : ι → Set X} (hf : LocallyFinite f) : {i | (f i).Nonempty}.Finite := by
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  have hne : ∀ n, (f (e n)).Nonempty := fun n ↦ (e n).property
  choose x hx using hne
  obtain ⟨a, -, ha⟩ := (CountablyCompactSpace.isCountablyCompact_univ (E := X)).seq_clusterPt x
    (Eventually.of_forall fun _ ↦ mem_univ _)
  obtain ⟨t, ht, htf⟩ := hf a
  have hfreq : ∃ᶠ n in atTop, x n ∈ t := ha.frequently ht
  rw [Nat.frequently_atTop_iff_infinite] at hfreq
  refine hfreq ((htf.preimage (f := fun n ↦ (e n : ι))
    (Subtype.val_injective.comp e.injective).injOn).subset fun n hn ↦ ⟨x n, hx n, hn⟩)

/-- A paracompact countably compact space is compact. -/
theorem compactSpace_of_paracompactSpace_of_countablyCompactSpace [ParacompactSpace X]
    [CountablyCompactSpace X] : CompactSpace X := by
  refine ⟨isCompact_of_finite_subcover fun U hUo hU ↦ ?_⟩
  obtain ⟨V, -, hV, hVf, hVU⟩ := precise_refinement U hUo (univ_subset_iff.1 hU)
  refine ⟨hVf.finite_nonempty_of_countablyCompactSpace.toFinset, fun x _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.symm ▸ mem_univ x : x ∈ ⋃ i, V i)
  exact mem_iUnion₂.2 ⟨i, by simpa using ⟨x, hi⟩, hVU i hi⟩

/-! ### The countable chain condition -/

/-- In a space with the countable chain condition a locally finite family of open sets has only
countably many nonempty members. A maximal disjoint family of nonempty open sets each meeting only
finitely many members is countable, and its union is dense, so every nonempty member meets one of
its sets. -/
theorem _root_.LocallyFinite.countable_nonempty_of_ccc
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable)
    {ι : Type*} {f : ι → Set X} (hf : LocallyFinite f) (hfo : ∀ i, IsOpen (f i)) :
    {i | (f i).Nonempty}.Countable := by
  set W : Set (Set X) := {w | IsOpen w ∧ w.Nonempty ∧ {i | (f i ∩ w).Nonempty}.Finite}
  obtain ⟨D, hD⟩ := zorn_subset {D : Set (Set X) | D ⊆ W ∧ D.PairwiseDisjoint id}
    fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun D hD ↦ (hc hD).1,
      (pairwiseDisjoint_sUnion hchain.directedOn).2 fun D hD ↦ (hc hD).2⟩,
      fun s hs ↦ subset_sUnion_of_mem hs⟩
  have hDc : D.Countable :=
    hccc D (fun w hw ↦ ⟨(hD.prop.1 hw).1, (hD.prop.1 hw).2.1⟩) hD.prop.2
  refine (hDc.biUnion fun w hw ↦ (hD.prop.1 hw).2.2.countable).mono fun i hi ↦ ?_
  obtain ⟨x, hx⟩ := hi
  obtain ⟨t, ht, htf⟩ := hf x
  set w := f i ∩ interior t
  have hwW : w ∈ W := ⟨(hfo i).inter isOpen_interior,
    ⟨x, hx, mem_interior_iff_mem_nhds.2 ht⟩,
    htf.subset fun j ⟨y, hyj, hyw⟩ ↦ ⟨y, hyj, interior_subset hyw.2⟩⟩
  by_contra hne
  simp only [mem_iUnion, not_exists] at hne
  have hdisj : ∀ d ∈ D, Disjoint w d := fun d hd ↦
    disjoint_left.2 fun y hyw hyd ↦ hne d hd ⟨y, hyw.1, hyd⟩
  have hwD : w ∉ D := fun h ↦ hwW.2.1.ne_empty (disjoint_self.1 (hdisj w h))
  have hins : insert w D ∈ {D : Set (Set X) | D ⊆ W ∧ D.PairwiseDisjoint id} :=
    ⟨insert_subset hwW hD.prop.1, hD.prop.2.insert fun d hd _ ↦ hdisj d hd⟩
  exact hwD ((hD.eq_of_subset hins (subset_insert _ _)) ▸ mem_insert w D)

/-- A paracompact space with the countable chain condition is Lindelöf. -/
theorem lindelofSpace_of_paracompactSpace_of_ccc [ParacompactSpace X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : LindelofSpace X := by
  refine ⟨isLindelof_of_countable_subcover fun U hUo hU ↦ ?_⟩
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := precise_refinement U hUo (univ_subset_iff.1 hU)
  refine ⟨_, hVf.countable_nonempty_of_ccc hccc hVo, fun x _ ↦ ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hV.symm ▸ mem_univ x : x ∈ ⋃ i, V i)
  exact mem_iUnion₂.2 ⟨i, ⟨x, hi⟩, hVU i hi⟩

/-- A discrete space with the countable chain condition is countable. -/
theorem countable_of_ccc_of_discreteTopology [DiscreteTopology X]
    (hccc : ∀ S : Set (Set X), (∀ s ∈ S, IsOpen s ∧ s.Nonempty) → S.PairwiseDisjoint id →
      S.Countable) : Countable X := by
  have h := hccc (range fun x : X ↦ ({x} : Set X))
    (forall_mem_range.2 fun x ↦ ⟨isOpen_discrete _, singleton_nonempty x⟩) (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hxy
      exact disjoint_singleton.2 fun h ↦ hxy (h ▸ rfl))
  exact countable_univ_iff.1 <| MapsTo.countable_of_injOn (fun x _ ↦ mem_range_self x)
    singleton_injective.injOn h

/-! ### Regular Lindelöf spaces -/

/-- A regular Lindelöf space is paracompact. Each point has an open neighbourhood whose closure
lies in a member of the cover; countably many of these neighbourhoods `Vₙ` cover the space, and the
sets `Uₙ \ (cl V₀ ∪ ⋯ ∪ cl Vₙ₋₁)`, with `cl Vₙ ⊆ Uₙ`, form a locally finite open refinement. -/
theorem paracompactSpace_of_regularSpace_of_lindelofSpace [RegularSpace X] [LindelofSpace X] :
    ParacompactSpace X := by
  classical
  refine paracompactSpace_iff_sets.2 fun U hUo hU ↦ ?_
  have hx : ∀ x : X, ∃ u ∈ U, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ closure V ⊆ u := fun x ↦ by
    obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ x : x ∈ ⋃₀ U)
    obtain ⟨t, ht, htc, htu⟩ := exists_mem_nhds_isClosed_subset ((hUo u hu).mem_nhds hxu)
    exact ⟨u, hu, interior t, isOpen_interior, mem_interior_iff_mem_nhds.2 ht,
      (closure_minimal interior_subset htc).trans htu⟩
  choose u hu V hVo hxV hVu using hx
  obtain ⟨c, hcc, hc⟩ :=
    LindelofSpace.elim_nhds_subcover V fun x ↦ (hVo x).mem_nhds (hxV x)
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · refine ⟨∅, by simp, ?_, fun x ↦ isEmptyElim x, by simp⟩
    rw [sUnion_empty, univ_eq_empty_iff.2 hX]
  have hcne : c.Nonempty := by
    obtain ⟨x, hx, -⟩ := mem_iUnion₂.1 (hc.symm ▸ mem_univ x₀ : x₀ ∈ ⋃ x ∈ c, V x)
    exact ⟨x, hx⟩
  obtain ⟨e, rfl⟩ := hcc.exists_eq_range hcne
  have hcov : ∀ y, ∃ n, y ∈ V (e n) := fun y ↦ by
    have := hc.symm ▸ mem_univ y
    simpa only [biUnion_range, mem_iUnion] using this
  set A : ℕ → Set X := fun n ↦ u (e n) \ ⋃ i ∈ Iio n, closure (V (e i))
  have hAo : ∀ n, IsOpen (A n) := fun n ↦
    (hUo _ (hu _)).sdiff ((finite_Iio n).isClosed_biUnion fun _ _ ↦ isClosed_closure)
  have hAf : LocallyFinite A := fun y ↦ by
    obtain ⟨m, hm⟩ := hcov y
    refine ⟨V (e m), (hVo _).mem_nhds hm, (finite_Iic m).subset fun n ⟨z, hzA, hzV⟩ ↦ ?_⟩
    by_contra h
    exact hzA.2 (mem_biUnion (mem_Iio.2 (not_le.1 h)) (subset_closure hzV))
  refine ⟨range A, forall_mem_range.2 hAo, ?_, hAf.on_range,
    forall_mem_range.2 fun n ↦ ⟨u (e n), hu _, sdiff_subset⟩⟩
  refine eq_univ_of_forall fun y ↦ ?_
  have hex : ∃ n, y ∈ closure (V (e n)) := (hcov y).imp fun n hn ↦ subset_closure hn
  refine mem_sUnion.2 ⟨A (Nat.find hex), mem_range_self _, hVu _ (Nat.find_spec hex), ?_⟩
  simp only [mem_iUnion, mem_Iio, not_exists]
  exact fun i hi ↦ Nat.find_min hex hi

/-- A regular Lindelöf space is paracompact. -/
instance (priority := 100) ParacompactSpace.of_regularSpace_of_lindelofSpace [RegularSpace X]
    [LindelofSpace X] : ParacompactSpace X :=
  paracompactSpace_of_regularSpace_of_lindelofSpace

/-! ### Hyperconnected spaces -/

/-- In a hyperconnected space a locally finite family of open sets has only finitely many nonempty
members: a neighbourhood of any point meets every nonempty open set. -/
theorem _root_.LocallyFinite.finite_nonempty_of_preirreducibleSpace [PreirreducibleSpace X]
    {ι : Type*} {f : ι → Set X} (hf : LocallyFinite f) (hfo : ∀ i, IsOpen (f i)) :
    {i | (f i).Nonempty}.Finite := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x⟩⟩
  · exact finite_empty.subset fun i ⟨y, _⟩ ↦ isEmptyElim y
  obtain ⟨t, ht, htf⟩ := hf x
  exact htf.subset fun i hi ↦ (nonempty_preirreducible_inter (hfo i) isOpen_interior hi
    ⟨x, mem_interior_iff_mem_nhds.2 ht⟩).mono (inter_subset_inter_right _ interior_subset)

/-- A countably paracompact hyperconnected space is countably compact. -/
theorem countablyCompactSpace_of_countablyParacompactSpace_of_preirreducibleSpace
    [CountablyParacompactSpace X] [PreirreducibleSpace X] : CountablyCompactSpace X := by
  refine ⟨isCountablyCompact_iff_countable_open_cover'.2 fun U hUo hU ↦ ?_⟩
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := CountablyParacompactSpace.locallyFinite_refinement (range U)
    (countable_range U) (forall_mem_range.2 hUo) (by rw [sUnion_range]; exact univ_subset_iff.1 hU)
  have hfin := hVf.finite_nonempty_of_preirreducibleSpace fun v ↦ hVo v v.property
  have : ∀ v : V, ∃ n, (v : Set X) ⊆ U n := fun v ↦ by
    obtain ⟨_, ⟨n, rfl⟩, h⟩ := hVU v v.property
    exact ⟨n, h⟩
  choose m hm using this
  refine ⟨m '' {v | (v : Set X).Nonempty}, hfin.image m, fun x _ ↦ ?_⟩
  obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 (hV.symm ▸ mem_univ x : x ∈ ⋃₀ V)
  exact mem_iUnion₂.2 ⟨m ⟨v, hv⟩, mem_image_of_mem _ ⟨x, hxv⟩, hm _ hxv⟩

/-! ### Ishikawa's characterisation, the easy direction -/

/-- **Ishikawa's characterisation, one direction.** In a countably paracompact space, for every
decreasing sequence of closed sets `Fₙ` with empty intersection there are open sets `Gₙ ⊇ Fₙ`,
again decreasing, whose closures have empty intersection. Take `Gₙ` to be the union of the members
of a locally finite open refinement of the cover by the complements `Fₙᶜ` that meet `Fₙ`. -/
theorem CountablyParacompactSpace.exists_open_iInter_closure_eq_empty
    [CountablyParacompactSpace X] {F : ℕ → Set X} (hFc : ∀ n, IsClosed (F n)) (hFa : Antitone F)
    (hF : ⋂ n, F n = ∅) :
    ∃ G : ℕ → Set X, (∀ n, IsOpen (G n)) ∧ (∀ n, F n ⊆ G n) ∧ Antitone G ∧
      ⋂ n, closure (G n) = ∅ := by
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := CountablyParacompactSpace.locallyFinite_refinement
    (range fun n ↦ (F n)ᶜ) (countable_range _) (forall_mem_range.2 fun n ↦ (hFc n).isOpen_compl)
    (by rw [sUnion_range, ← compl_iInter, hF, compl_empty])
  have : ∀ v ∈ V, ∃ n, v ⊆ (F n)ᶜ := fun v hv ↦ by
    obtain ⟨_, ⟨n, rfl⟩, hvn⟩ := hVU v hv
    exact ⟨n, hvn⟩
  choose! m hm using this
  refine ⟨fun n ↦ ⋃₀ {v ∈ V | (v ∩ F n).Nonempty}, fun n ↦ isOpen_sUnion fun v hv ↦ hVo v hv.1,
    fun n x hx ↦ ?_, fun a b hab ↦ ?_, ?_⟩
  · obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 (hV.symm ▸ mem_univ x : x ∈ ⋃₀ V)
    exact mem_sUnion.2 ⟨v, ⟨hv, x, hxv, hx⟩, hxv⟩
  · exact sUnion_mono fun v hv ↦ ⟨hv.1, hv.2.mono (inter_subset_inter_right _ (hFa hab))⟩
  · refine eq_empty_of_forall_notMem fun x hx ↦ ?_
    obtain ⟨t, ht, htf⟩ := locallyFinite_subtype_iff.1 hVf x
    obtain ⟨N, hN⟩ := (htf.image m).bddAbove
    obtain ⟨y, hyt, v, ⟨hv, z, hzv, hzF⟩, hyv⟩ := mem_closure_iff_nhds.1 (mem_iInter.1 hx N) t ht
    have hmv : m v ≤ N := hN ⟨v, ⟨hv, y, hyv, hyt⟩, rfl⟩
    exact hm v hv hzv (hFa hmv hzF)

/-! ### Jones's lemma for countable paracompactness -/

open Cardinal in
/-- **Jones's lemma for countable paracompactness.** A separable space with a closed discrete
subset `s` of cardinality at least `𝔠` is not countably paracompact.

Let `d` be a countable dense set. For a function `φ : s → ℕ` the closed sets
`Fₙ = {z ∈ s | n ≤ φ z}` decrease to the empty set, so countable paracompactness gives open sets
`Gₙ ⊇ Fₙ` whose closures have empty intersection; then `φ z` is less than the first `n` with
`z ∉ cl Gₙ`. Since `cl Gₙ = cl (Gₙ ∩ d)`, this bound depends only on the traces `Gₙ ∩ d`, a subset
of `ℕ × d`, and there are at most `𝔠` of those. Indexing them by points of `s` and choosing `φ` to
equal at each point the bound indexed by that point gives a contradiction. -/
theorem _root_.IsClosed.not_countablyParacompactSpace_of_continuum_le_mk [SeparableSpace X]
    {s : Set X} (hs : IsClosed s) [DiscreteTopology s] (hmk : 𝔠 ≤ #s) :
    ¬CountablyParacompactSpace X := by
  classical
  intro hX
  obtain ⟨d, hdc, hdd⟩ := exists_countable_dense X
  have : Countable d := hdc.to_subtype
  let T : Set (ℕ × d) → ℕ → Set X := fun A n ↦ {y | ∃ hy : y ∈ d, (n, (⟨y, hy⟩ : d)) ∈ A}
  let ψ : Set (ℕ × d) → X → ℕ := fun A y ↦
    if h : ∃ n, y ∉ closure (T A n) then Nat.find h else 0
  have hI : #(Set (ℕ × d)) ≤ #s := by
    refine le_trans ?_ hmk
    rw [mk_set]
    calc (2 : Cardinal) ^ #(ℕ × d) ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero mk_le_aleph0
      _ = 𝔠 := two_power_aleph0
  obtain ⟨ι⟩ := (Cardinal.le_def _ _).1 hI
  let φ : s → ℕ := fun z ↦ ψ (Function.invFun ι z) z
  let F : ℕ → Set X := fun n ↦ Subtype.val '' {z : s | n ≤ φ z}
  have hFc : ∀ n, IsClosed (F n) := fun n ↦ hs.isClosedMap_subtype_val _ (isClosed_discrete _)
  have hFa : Antitone F := fun a b hab ↦ image_mono fun z hz ↦ hab.trans hz
  have hF : ⋂ n, F n = ∅ := eq_empty_of_forall_notMem fun y hy ↦ by
    obtain ⟨z, -, rfl⟩ := mem_iInter.1 hy 0
    obtain ⟨z', hz', hzz⟩ := mem_iInter.1 hy (φ z + 1)
    obtain rfl := Subtype.val_injective hzz
    exact Nat.not_succ_le_self _ hz'
  obtain ⟨G, hGo, hFG, -, hG⟩ := hX.exists_open_iInter_closure_eq_empty hFc hFa hF
  let A : Set (ℕ × d) := {p | (p.2 : X) ∈ G p.1}
  have hcl : ∀ n, closure (T A n) = closure (G n) := fun n ↦ by
    have hTA : T A n = G n ∩ d := by
      ext y
      simp [T, A, and_comm]
    rw [hTA]
    exact (closure_mono inter_subset_left).antisymm
      (closure_minimal (hdd.open_subset_closure_inter (hGo n)) isClosed_closure)
  set z := ι A
  have hex : ∃ n, (z : X) ∉ closure (T A n) := by
    by_contra! h
    exact (eq_empty_iff_forall_notMem.1 hG) z (mem_iInter.2 fun n ↦ hcl n ▸ h n)
  have hφ : φ z = Nat.find hex := by
    simp [φ, ψ, z, Function.leftInverse_invFun ι.injective A, hex]
  apply Nat.find_spec hex
  rw [hcl]
  exact subset_closure (hFG _ ⟨z, (hφ ▸ le_rfl : Nat.find hex ≤ φ z), rfl⟩)

/-! ### A countably compact set and isolated points -/

/-- A space in which every point outside a countably compact set `K` is isolated is countably
paracompact: finitely many members of a countable open cover cover `K`, and together with the
singletons of the remaining (isolated) points they form a locally finite open refinement. The set
`K` is automatically closed, its complement being a union of open singletons. -/
theorem countablyParacompactSpace_of_isCountablyCompact {K : Set X} (hK : IsCountablyCompact K)
    (hiso : ∀ x ∉ K, IsOpen ({x} : Set X)) : CountablyParacompactSpace X := by
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  obtain ⟨t, htU, htf, hKt⟩ := hK.elim_finite_subcover_image hUc (U := id) hUo
    (by simp only [id, ← sUnion_eq_biUnion, hU, subset_univ])
  simp only [id] at hKt
  have hcov : ∀ x, ∃ u ∈ U, x ∈ u := fun x ↦ mem_sUnion.1 (hU.symm ▸ mem_univ x : x ∈ ⋃₀ U)
  choose u hu hxu using hcov
  set W := ⋃₀ t
  have hKW : K ⊆ W := by simp only [W, sUnion_eq_biUnion]; exact hKt
  have hWo : IsOpen W := isOpen_sUnion fun v hv ↦ hUo v (htU hv)
  refine ⟨t ∪ (fun x ↦ {x}) '' Wᶜ, ?_, ?_, ?_, ?_⟩
  · rintro v (hv | ⟨x, hx, rfl⟩)
    · exact hUo v (htU hv)
    · exact hiso x fun h ↦ hx (hKW h)
  · refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ W
    · obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 hx
      exact mem_sUnion.2 ⟨v, Or.inl hv, hxv⟩
    · exact mem_sUnion.2 ⟨{x}, Or.inr ⟨x, hx, rfl⟩, rfl⟩
  · refine locallyFinite_subtype_iff.2 fun x ↦ ?_
    by_cases hx : x ∈ W
    · refine ⟨W, hWo.mem_nhds hx, htf.subset ?_⟩
      rintro v ⟨hv | ⟨y, hy, rfl⟩, hvW⟩
      · exact hv
      · exact absurd (singleton_inter_nonempty.1 hvW) hy
    · refine ⟨{x}, (hiso x fun h ↦ hx (hKW h)).mem_nhds rfl, (htf.insert {x}).subset ?_⟩
      rintro v ⟨hv | ⟨y, hy, rfl⟩, hvx⟩
      · exact Or.inr hv
      · obtain ⟨z, hzy, hzx⟩ := hvx
        rw [mem_singleton_iff] at hzy hzx
        subst hzy hzx
        exact Or.inl rfl
  · rintro v (hv | ⟨x, -, rfl⟩)
    · exact ⟨v, htU hv, subset_rfl⟩
    · exact ⟨u x, hu x, singleton_subset_iff.2 (hxu x)⟩

/-! ### Closed subspaces -/

section ClosedSubspace

open Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed subspace of a countably paracompact space is countably paracompact. -/
theorem _root_.Topology.IsClosedEmbedding.countablyParacompactSpace
    [CountablyParacompactSpace Y] {e : X → Y} (he : IsClosedEmbedding e) :
    CountablyParacompactSpace X := by
  refine ⟨fun U hUc hUo hU ↦ ?_⟩
  have : ∀ u ∈ U, ∃ u' : Set Y, IsOpen u' ∧ e ⁻¹' u' = u := fun u hu ↦ he.isOpen_iff.1 (hUo u hu)
  choose! g hgo hg using this
  obtain ⟨V, hVo, hV, hVf, hVU⟩ := CountablyParacompactSpace.locallyFinite_refinement
    (insert (range e)ᶜ (g '' U)) ((hUc.image g).insert _)
    (forall_mem_insert.2 ⟨he.isClosed_range.isOpen_compl, forall_mem_image.2 hgo⟩) (by
      refine eq_univ_of_forall fun y ↦ ?_
      by_cases hy : y ∈ range e
      · obtain ⟨x, rfl⟩ := hy
        obtain ⟨u, hu, hxu⟩ := mem_sUnion.1 (hU.symm ▸ mem_univ x : x ∈ ⋃₀ U)
        have : x ∈ e ⁻¹' g u := (hg u hu).symm ▸ hxu
        exact mem_sUnion.2 ⟨g u, mem_insert_of_mem _ (mem_image_of_mem _ hu), this⟩
      · exact mem_sUnion.2 ⟨_, mem_insert _ _, hy⟩)
  refine ⟨preimage e '' {v ∈ V | (e ⁻¹' v).Nonempty}, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
    exact (hVo v hv).preimage he.continuous
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨v, hv, hxv⟩ := mem_sUnion.1 (hV.symm ▸ mem_univ (e x) : e x ∈ ⋃₀ V)
    exact mem_sUnion.2 ⟨e ⁻¹' v, ⟨v, ⟨hv, x, hxv⟩, rfl⟩, hxv⟩
  · refine locallyFinite_subtype_iff.2 fun x ↦ ?_
    obtain ⟨t, ht, htf⟩ := locallyFinite_subtype_iff.1 hVf (e x)
    refine ⟨e ⁻¹' t, he.continuous.continuousAt.preimage_mem_nhds ht,
      (htf.image (preimage e)).subset ?_⟩
    rintro _ ⟨⟨v, ⟨hv, -⟩, rfl⟩, z, hzv, hzt⟩
    exact ⟨v, ⟨hv, e z, hzv, hzt⟩, rfl⟩
  · rintro _ ⟨v, ⟨hv, x, hx⟩, rfl⟩
    obtain ⟨u', hu', hvu⟩ := hVU v hv
    rcases mem_insert_iff.1 hu' with rfl | ⟨u, hu, rfl⟩
    · exact absurd (mem_range_self x) (hvu hx)
    · exact ⟨u, hu, (preimage_mono hvu).trans (hg u hu).le⟩

end ClosedSubspace

end TopologyByExample
