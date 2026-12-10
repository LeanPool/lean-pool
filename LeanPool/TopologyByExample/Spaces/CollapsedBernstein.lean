/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.BernsteinConnectedSet
public import LeanPool.TopologyByExample.Theorems.ClosedDiscreteSubset
public import LeanPool.TopologyByExample.Theorems.CollapseDispersion

/-!
# Collapsing a closed discrete set in Bernstein's connected set

Identifying the points of an infinite closed discrete subset produces a nonmetrizable,
perfectly normal space. Connectedness, local connectedness, and total path disconnectedness
survive the quotient. The quotient is Lindelöf but not compact: a compact collapse of a closed
σ-compact set in a metric space forces the space to be σ-compact
(`TopologyByExample.Collapse.sigmaCompactSpace_of_compactSpace`), and Bernstein's set is not.

This file was written by Codex (OpenAI's AI model) and Claude (Anthropic's AI model) working
under the direction of David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

noncomputable section

open Set Topology TopologicalSpace

namespace TopologyByExample

/-- Collapsing a nonempty closed subset of a totally path-disconnected T₁ space
preserves total path disconnectedness. Off the collapsed point every path is locally constant,
and the fibre of any point reached there is both open and closed in the interval. -/
theorem Collapse.totallyPathDisconnectedSpace {X : Type*} [TopologicalSpace X] [T1Space X]
    [TotallyPathDisconnectedSpace X] {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) :
    TotallyPathDisconnectedSpace (Collapse A) where
  eq_of_joined a b hab := by
    obtain ⟨p, hp⟩ := hne
    let := t1Space hA
    let : LocallyPathConnectedSpace unitInterval := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    obtain ⟨γ⟩ := hab
    let e := (isOpenEmbedding_compl hA).isEmbedding.toHomeomorph
    let V := range (fun x : ↥(Aᶜ) ↦ mk A x.val)
    have hV : IsOpen V := (isOpenEmbedding_compl hA).isOpen_range
    by_cases h : ∃ s : unitInterval, γ s ∈ V
    · obtain ⟨s, hs⟩ := h
      let K := γ ⁻¹' ({γ s} : Set (Collapse A))
      have hclosed : IsClosed K := isClosed_singleton.preimage γ.continuous
      have hopen : IsOpen K := by
        rw [isOpen_iff_mem_nhds]
        intro t ht
        have ht' : γ t = γ s := ht
        have htV : t ∈ γ ⁻¹' V := show γ t ∈ V from ht'.symm ▸ hs
        refine Filter.mem_of_superset
          (pathComponentIn_mem_nhds ((hV.preimage γ.continuous).mem_nhds htV)) ?_
        intro u hu
        have huV := pathComponentIn_subset hu
        let lift : ↥(γ ⁻¹' V) → X := fun v ↦ (e.symm ⟨γ v.val, v.property⟩).val
        have hlift : Continuous lift := continuous_subtype_val.comp (e.symm.continuous.comp
          ((γ.continuous.comp continuous_subtype_val).subtype_mk _))
        have hj : JoinedIn (γ ⁻¹' V) t u := hu
        have he := TotallyPathDisconnectedSpace.eq_of_joined _ _ (hj.joined_subtype.map hlift)
        have hinj : e.symm ⟨γ t, htV⟩ = e.symm ⟨γ u, huV⟩ := Subtype.ext he
        have heq : γ t = γ u := congrArg Subtype.val (e.symm.injective hinj)
        exact heq.symm.trans ht'
      have hall := IsClopen.eq_univ ⟨hclosed, hopen⟩ (show K.Nonempty from ⟨s, rfl⟩)
      have hzero : γ 0 = γ s := (hall ▸ Set.mem_univ (0 : unitInterval) : (0 : unitInterval) ∈ K)
      have hone : γ 1 = γ s := (hall ▸ Set.mem_univ (1 : unitInterval) : (1 : unitInterval) ∈ K)
      simpa using hzero.trans hone.symm
    · have hconst (s : unitInterval) : γ s = mk A p := by
        by_contra hs
        exact h ⟨s, by rw [show V = _ from range_compl hp]; exact hs⟩
      simpa using (hconst 0).trans (hconst 1).symm

/-- If collapsing a nonempty closed σ-compact subset `A` of a pseudometric space gives a compact
space, then the space itself is σ-compact. For each `n`, the points at distance at least
`1 / (n + 1)` from `A` form a closed set missing `A`; its image is closed in the compact quotient,
and the quotient map is an embedding away from `A`, so the set is compact. These sets and `A`
cover the space. -/
theorem Collapse.sigmaCompactSpace_of_compactSpace {X : Type*} [PseudoMetricSpace X]
    {A : Set X} (hA : IsClosed A) (hne : A.Nonempty) (hσ : IsSigmaCompact A)
    [CompactSpace (Collapse A)] : SigmaCompactSpace X := by
  let F : ℕ → Set X := fun n ↦ {x | 1 / ((n : ℝ) + 1) ≤ Metric.infDist x A}
  have hFA (n : ℕ) : F n ⊆ Aᶜ := fun x hx hxA ↦ by
    have hx : 1 / ((n : ℝ) + 1) ≤ Metric.infDist x A := hx
    rw [Metric.infDist_zero_of_mem hxA] at hx
    exact (not_le.2 (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1))) hx
  have hFc (n : ℕ) : IsCompact (F n) := by
    have hFcl : IsClosed (F n) := isClosed_le continuous_const (Metric.continuous_infDist_pt A)
    have hsat : Collapse.mk A ⁻¹' (Collapse.mk A '' F n) = F n := by
      refine Subset.antisymm ?_ (subset_preimage_image _ _)
      rintro y ⟨x, hx, hxy⟩
      exact Collapse.eq_of_mk_eq_mk_of_notMem hxy (hFA n hx) ▸ hx
    have himg : IsCompact (Collapse.mk A '' F n) := by
      refine (Collapse.isQuotientMap_mk.isClosed_preimage.mp ?_).isCompact
      rwa [hsat]
    have hsub : Collapse.mk A '' F n ⊆ range fun x : ↥(Aᶜ) ↦ Collapse.mk A x.val := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨⟨x, hFA n hx⟩, rfl⟩
    have hpre := ((Collapse.isOpenEmbedding_compl hA).isInducing.isCompact_preimage_iff
      hsub).mpr himg
    refine (hpre.image continuous_subtype_val).of_isClosed_subset hFcl fun x hx ↦ ?_
    exact ⟨⟨x, hFA n hx⟩, ⟨x, hx, rfl⟩, rfl⟩
  have hU : ⋃ o : Option ℕ, o.elim A F = univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    by_cases hx : x ∈ A
    · exact mem_iUnion.2 ⟨none, hx⟩
    · obtain ⟨n, hn⟩ := exists_nat_one_div_lt ((hA.notMem_iff_infDist_pos hne).1 hx)
      exact mem_iUnion.2 ⟨some n, hn.le⟩
  rw [← isSigmaCompact_univ_iff, ← hU]
  exact isSigmaCompact_iUnion _ fun
    | none => hσ
    | some n => (hFc n).isSigmaCompact

namespace CollapsedBernstein

/-- The Bernstein set contains an infinite closed discrete subset. -/
theorem exists_set :
    ∃ A : Set BernsteinPlane.carrier, A.Infinite ∧ IsClosed A ∧ IsDiscrete A := by
  obtain ⟨A, _, _, hi, hc, hd⟩ := exists_countable_infinite_closed_discrete_containing
    (X := BernsteinPlane.carrier) (fun h ↦ by
      let := h
      exact BernsteinPlane.not_sigmaCompactSpace inferInstance) (Classical.arbitrary _)
  exact ⟨A, hi, hc, hd⟩

/-- An infinite closed discrete subset of the planar Bernstein set. -/
def collapsedSet : Set BernsteinPlane.carrier := exists_set.choose

private theorem spec :
    collapsedSet.Infinite ∧ IsClosed collapsedSet ∧ IsDiscrete collapsedSet :=
  exists_set.choose_spec

/-- Bernstein's connected set with the chosen subset identified to a point. -/
abbrev Space := Collapse collapsedSet

instance : T1Space Space := Collapse.t1Space spec.2.1
instance : PerfectlyNormalSpace Space := Collapse.perfectlyNormalSpace spec.2.1
instance : ConnectedSpace Space := by
  let : ConnectedSpace BernsteinPlane.carrier := ⟨inferInstance⟩
  exact Collapse.surjective_mk.connectedSpace Collapse.continuous_mk
instance : LocallyConnectedSpace Space := by
  let := BernsteinPlane.locallyConnectedSpace
  exact Collapse.isQuotientMap_mk.isCoinducing.locallyConnectedSpace
instance : TotallyPathDisconnectedSpace Space := by
  let := BernsteinPlane.totally_path_disconnected
  exact Collapse.totallyPathDisconnectedSpace spec.2.1 spec.1.nonempty

/-- The collapsed set is countable, being closed and discrete in a Lindelöf space. -/
theorem countable_collapsedSet : collapsedSet.Countable :=
  spec.2.1.isLindelof.countable_of_isDiscrete spec.2.2

/-- The quotient is Lindelöf, as a continuous image of a second-countable space. -/
theorem lindelofSpace : LindelofSpace Space :=
  inferInstance

/-- The quotient is not compact: otherwise Bernstein's set would be σ-compact. -/
theorem not_compactSpace : ¬CompactSpace Space := fun _ ↦ by
  let : Countable collapsedSet := countable_collapsedSet.to_subtype
  have hσ : IsSigmaCompact collapsedSet := by
    simpa using isSigmaCompact_iUnion_of_isCompact (fun x : collapsedSet ↦ {x.val})
      fun _ ↦ isCompact_singleton
  exact BernsteinPlane.not_sigmaCompactSpace
    (Collapse.sigmaCompactSpace_of_compactSpace spec.2.1 spec.1.nonempty hσ)

/-- The collapsed point has no countable local base, so the quotient is nonmetrizable. -/
theorem not_metrizableSpace : ¬ MetrizableSpace Space := by
  intro h
  let := h
  let : Infinite BernsteinPlane.carrier :=
    Cardinal.infinite_iff.mpr (BernsteinPlane.cardinal_carrier ▸ Cardinal.aleph0_lt_continuum.le)
  let : ConnectedSpace BernsteinPlane.carrier := ⟨inferInstance⟩
  apply Collapse.not_firstCountableTopology spec.2.1 (Set.Subset.refl collapsedSet)
    spec.1 spec.2.1 spec.2.2 _ (inferInstance : FirstCountableTopology Space)
  rw [interior_eq_empty_of_isDiscrete spec.2.2]
  exact Set.disjoint_empty _

end CollapsedBernstein
end TopologyByExample
