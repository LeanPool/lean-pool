/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.WhitneyTwoIsomorphism
public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidBlocks

/-! # Whitney boundary splitting

Splitting a boundary vertex separates edge parts with at most one common vertex.
The resulting constructions provide separating partitions and transport
isomorphisms for incident subnetworks.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

section BoundarySplitting

variable {V E : Type*}

/-- Lift an endpoint to the split vertex set, sending one part’s incidences at the split vertex to
`none`. -/
noncomputable def whitneySplitEndpoint (S : Set E) (b : V)
    (e : E) (v : V) : Option V := by
  classical
  exact if e ∈ S ∧ v = b then none else some v

/-- Duplicate the specified vertex, assigning its incidences to the copies by edge membership. -/
noncomputable def whitneyBoundarySplit (G : Network V E)
    (S : Set E) (b : V) : Network (Option V) E where
  tail e := whitneySplitEndpoint S b e (G.tail e)
  head e := whitneySplitEndpoint S b e (G.head e)

theorem whitneySplitEndpoint_eq_none_iff
    (S : Set E) (b : V) (e : E) (v : V) :
    whitneySplitEndpoint S b e v = none ↔ e ∈ S ∧ v = b := by
  classical
  unfold whitneySplitEndpoint
  split <;> simp_all

theorem whitneySplitEndpoint_eq_some_iff
    (S : Set E) (b : V) (e : E) (v w : V) :
    whitneySplitEndpoint S b e v = some w ↔
      v = w ∧ ¬ (e ∈ S ∧ v = b) := by
  classical
  unfold whitneySplitEndpoint
  split <;> simp_all

theorem whitneySplitEndpoint_getD
    (S : Set E) (b : V) (e : E) (v : V) :
    (whitneySplitEndpoint S b e v).getD b = v := by
  classical
  unfold whitneySplitEndpoint
  split <;> simp_all

end BoundarySplitting

end Theorie.Reseaux

namespace Theorie.Reseaux

section BoundarySplittingDisjointness

variable {V E : Type*}

theorem whitneySplitEndpoint_ne_of_opposite_parts
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V))
    (e f : E) (he : e ∈ S) (hf : f ∉ S)
    (u v : V)
    (hu : G.tail e = u ∨ G.head e = u)
    (hv : G.tail f = v ∨ G.head f = v) :
    whitneySplitEndpoint S b e u ≠ whitneySplitEndpoint S b f v := by
  classical
  intro h
  have huv : u = v := by
    simpa only [whitneySplitEndpoint_getD] using
      congrArg (fun x : Option V => x.getD b) h
  subst v
  have hub : u = b := by
    apply Set.mem_singleton_iff.mp
    exact hB ⟨⟨e, he, hu⟩, ⟨f, hf, hv⟩⟩
  subst u
  simp [whitneySplitEndpoint, he, hf] at h

theorem whitneyBoundarySplit_boundary_eq_empty
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V)) :
    (whitneyBoundarySplit G S b).edgePartBoundary S = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro x ⟨⟨e, he, hx⟩, ⟨f, hf, hy⟩⟩
  change whitneySplitEndpoint S b e (G.tail e) = x ∨
    whitneySplitEndpoint S b e (G.head e) = x at hx
  change whitneySplitEndpoint S b f (G.tail f) = x ∨
    whitneySplitEndpoint S b f (G.head f) = x at hy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact whitneySplitEndpoint_ne_of_opposite_parts G S b hB e f he hf
      _ _ (Or.inl rfl) (Or.inl rfl) (hx.trans hy.symm)
  · exact whitneySplitEndpoint_ne_of_opposite_parts G S b hB e f he hf
      _ _ (Or.inl rfl) (Or.inr rfl) (hx.trans hy.symm)
  · exact whitneySplitEndpoint_ne_of_opposite_parts G S b hB e f he hf
      _ _ (Or.inr rfl) (Or.inl rfl) (hx.trans hy.symm)
  · exact whitneySplitEndpoint_ne_of_opposite_parts G S b hB e f he hf
      _ _ (Or.inr rfl) (Or.inr rfl) (hx.trans hy.symm)

end BoundarySplittingDisjointness

end Theorie.Reseaux

namespace Theorie.Reseaux

section BoundarySplittingReachability

variable {V E : Type*}

theorem whitneyBoundarySplit_not_reaches
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V)) :
    ¬ (whitneyBoundarySplit G S b).Reaches none (some b) := by
  classical
  let K := whitneyBoundarySplit G S b
  let U : Set (Option V) := K.edgePartVertices S ∪ {none}
  have hD : K.edgePartBoundary S = ∅ :=
    whitneyBoundarySplit_boundary_eq_empty G S b hB
  have hnone (e : E) (he : e ∉ S) :
      K.tail e ≠ none ∧ K.head e ≠ none := by
    constructor
    · intro h
      exact he ((whitneySplitEndpoint_eq_none_iff S b e (G.tail e)).mp h).1
    · intro h
      exact he ((whitneySplitEndpoint_eq_none_iff S b e (G.head e)).mp h).1
  have hinv (e : E) (x y : Option V)
      (hx : K.tail e = x ∨ K.head e = x)
      (hy : K.tail e = y ∨ K.head e = y)
      (hu : x ∈ U) : y ∈ U := by
    by_cases he : e ∈ S
    · exact Or.inl ⟨e, he, hy⟩
    · exfalso
      rcases hu with hu | hu
      · have hb : x ∈ K.edgePartBoundary S := ⟨hu, ⟨e, he, hx⟩⟩
        rw [hD] at hb
        exact hb
      · have hxn : x = none := Set.mem_singleton_iff.mp hu
        rcases hx with hx | hx
        · exact (hnone e he).1 (hx.trans hxn)
        · exact (hnone e he).2 (hx.trans hxn)
  have hstep (x y : Option V) (h : K.Adj x y) (hx : x ∈ U) : y ∈ U := by
    rcases h with h | h
    · obtain ⟨e, he, hf⟩ := h
      exact hinv e x y (Or.inl he) (Or.inr hf) hx
    · obtain ⟨e, he, hf⟩ := h
      exact hinv e x y (Or.inr hf) (Or.inl he) hx
  have hreach (y : Option V) (h : K.Reaches none y) : y ∈ U := by
    induction h with
    | refl => exact Or.inr rfl
    | tail _ hxy ih => exact hstep _ _ hxy ih
  intro h
  rcases hreach (some b) h with hb | hb
  · obtain ⟨e, he, ht | hh⟩ := hb
    · have hp := (whitneySplitEndpoint_eq_some_iff S b e (G.tail e) b).mp ht
      exact hp.2 ⟨he, hp.1⟩
    · have hp := (whitneySplitEndpoint_eq_some_iff S b e (G.head e) b).mp hh
      exact hp.2 ⟨he, hp.1⟩
  · have hbn : (some b : Option V) = none := Set.mem_singleton_iff.mp hb
    simp at hbn

end BoundarySplittingReachability

end Theorie.Reseaux

namespace Theorie.Reseaux

section BoundarySplittingIdentification

variable {V E : Type*}

/-- Identify the original vertices with the vertices other than the added split copy. -/
def whitneySplitVertexEquiv (b : V) :
    V ≃ {x : Option V // x ≠ none} where
  toFun v := ⟨some v, by simp⟩
  invFun x := x.val.getD b
  left_inv v := rfl
  right_inv x := by
    apply Subtype.ext
    obtain ⟨x, hx⟩ := x
    cases x with
    | none => exact False.elim (hx rfl)
    | some v => rfl

theorem whitneyIdentify_splitEndpoint
    (S : Set E) (b : V) (e : E) (v : V) :
    letI : DecidableEq (Option V) := Classical.decEq _
    whitneyIdentifyVertex (some b) none (by simp)
      (whitneySplitEndpoint S b e v) = whitneySplitVertexEquiv b v := by
  classical
  apply Subtype.ext
  by_cases h : e ∈ S ∧ v = b
  · have hn := (whitneySplitEndpoint_eq_none_iff S b e v).mpr h
    rw [hn]
    simp [whitneyIdentifyVertex, whitneySplitVertexEquiv, h.2]
  · have hs := (whitneySplitEndpoint_eq_some_iff S b e v v).mpr ⟨rfl, h⟩
    rw [hs]
    simp [whitneyIdentifyVertex, whitneySplitVertexEquiv]

end BoundarySplittingIdentification

end Theorie.Reseaux

namespace Theorie.Reseaux

section BoundarySplittingAdmissibility

variable {V E : Type*}

theorem whitneyIdentify_boundarySplit
    (G : Network V E) (S : Set E) (b : V) :
    letI : DecidableEq (Option V) := Classical.decEq _
    whitneyIdentify (whitneyBoundarySplit G S b) (some b) none (by simp) =
      G.reindexVertices (whitneySplitVertexEquiv b).symm := by
  classical
  unfold whitneyIdentify Network.reindexVertices
  congr 1 <;> funext e
  · exact whitneyIdentify_splitEndpoint S b e (G.tail e)
  · exact whitneyIdentify_splitEndpoint S b e (G.head e)

theorem whitneyBoundarySplit_isSplit
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V)) :
    letI : DecidableEq (Option V) := Classical.decEq _
    whitneyIsSplit (G.reindexVertices (whitneySplitVertexEquiv b).symm)
      (whitneyBoundarySplit G S b) (some b) (by simp) := by
  classical
  constructor
  · intro h
    exact whitneyBoundarySplit_not_reaches G S b hB ((whitneyBoundarySplit G S
        b).reaches_reverse_path h)
  · exact whitneyIdentify_boundarySplit G S b

end BoundarySplittingAdmissibility

end Theorie.Reseaux

namespace Theorie.Reseaux

section BoundarySplittingTwoIsomorphism

variable {V E : Type*} [Fintype V]

theorem whitneyBoundarySplit_twoIsomorphic
    (G : Network V E) (S : Set E) (b : V)
    (hB : G.edgePartBoundary S ⊆ ({b} : Set V)) :
    WhitneyTwoIsomorphic G (whitneyBoundarySplit G S b) (Equiv.refl E) := by
  classical
  let : DecidableEq (Option V) := Classical.decEq _
  let p := whitneySplitVertexEquiv b
  let L := G.reindexVertices p.symm
  have h₁ : WhitneyTwoIsomorphic G L (Equiv.refl E) := by
    apply whitneyTwoIsomorphic_of_graphicalIsomorphism G L p (Equiv.refl E)
    intro e
    exact Or.inl ⟨rfl, rfl⟩
  have h₂ : WhitneyTwoIsomorphic L (whitneyBoundarySplit G S b) (Equiv.refl E) := by
    unfold WhitneyTwoIsomorphic
    have hs := whitneyEquivalent_representativeSplit
      (some b) none (by simp) L (whitneyBoundarySplit G S b)
      (whitneyBoundarySplit_isSplit G S b hB)
    simpa [Network.reindexEdges] using hs
  simpa using whitneyTwoIsomorphic_trans h₁ h₂

end BoundarySplittingTwoIsomorphism

end Theorie.Reseaux

namespace Theorie.Reseaux

section BlockSeparatingPartition

variable {V E : Type*}

theorem whitney_nontrivial_partition_of_cutVertex
    (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hinc : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (b : V) (hb : IsCutVertex G hl b) :
    ∃ S : Set E, S.Nonempty ∧ (Sᶜ : Set E).Nonempty ∧
      G.edgePartBoundary S ⊆ ({b} : Set V) := by
  obtain ⟨S, hB, u, v, _, _, hu, hv⟩ :=
    cutVertex_exists_partition G hl b hb
  obtain ⟨e, he⟩ := hinc u
  obtain ⟨f, hf⟩ := hinc v
  exact ⟨S, ⟨e, hu e he⟩, ⟨f, hv f hf⟩, hB⟩

end BlockSeparatingPartition

end Theorie.Reseaux

namespace Theorie.Reseaux

section LoopSeparatingPartition

variable {V E : Type*}

theorem whitney_loop_boundary_subset
    (G : Network V E) (e : E)
    (hl : G.tail e = G.head e) :
    G.edgePartBoundary ({e} : Set E) ⊆ ({G.tail e} : Set V) := by
  rintro v ⟨⟨f, hf, hv⟩, _⟩
  have hfe : f = e := Set.mem_singleton_iff.mp hf
  subst f
  apply Set.mem_singleton_iff.mpr
  rcases hv with ht | hh
  · exact ht.symm
  · exact hh.symm.trans hl.symm

theorem whitney_nontrivial_partition_of_loop
    (G : Network V E) (e f : E)
    (hl : G.tail e = G.head e) (hf : f ≠ e) :
    ∃ S : Set E, S.Nonempty ∧ (Sᶜ : Set E).Nonempty ∧
      G.edgePartBoundary S ⊆ ({G.tail e} : Set V) := by
  refine ⟨{e}, ⟨e, rfl⟩, ⟨f, ?_⟩, whitney_loop_boundary_subset G e hl⟩
  exact fun h => hf (Set.mem_singleton_iff.mp h)

end LoopSeparatingPartition

end Theorie.Reseaux

namespace Theorie.Reseaux

section DisconnectedSeparatingPartition

variable {V E : Type*}

theorem whitney_reaches_tail_iff_head
    (G : Network V E) (a : V) (e : E) :
    G.Reaches a (G.tail e) ↔ G.Reaches a (G.head e) := by
  have hs : G.Step (G.tail e) (G.head e) := ⟨e, rfl, rfl⟩
  constructor
  · intro h
    exact h.trans (Relation.ReflTransGen.single (Or.inl hs))
  · intro h
    exact h.trans (Relation.ReflTransGen.single (Or.inr hs))

theorem whitney_nontrivial_partition_of_disconnected
    (G : Network V E)
    (hinc : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (a b : V) (hab : ¬ G.Reaches a b) :
    ∃ S : Set E, S.Nonempty ∧ (Sᶜ : Set E).Nonempty ∧
      G.edgePartBoundary S = ∅ := by
  let S : Set E := {e | G.Reaches a (G.tail e)}
  have hmem (e : E) (v : V)
      (hv : G.tail e = v ∨ G.head e = v) :
      e ∈ S ↔ G.Reaches a v := by
    change G.Reaches a (G.tail e) ↔ G.Reaches a v
    rcases hv with ht | hh
    · rw [ht]
    · rw [← hh]
      exact whitney_reaches_tail_iff_head G a e
  obtain ⟨e, he⟩ := hinc a
  obtain ⟨f, hf⟩ := hinc b
  refine ⟨S, ⟨e, (hmem e a he).mpr Relation.ReflTransGen.refl⟩,
    ⟨f, fun h => hab ((hmem f b hf).mp h)⟩, ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro v ⟨⟨i, hi, hiv⟩, ⟨j, hj, hjv⟩⟩
  exact hj ((hmem j v hjv).mpr ((hmem i v hiv).mp hi))

end DisconnectedSeparatingPartition

end Theorie.Reseaux

namespace Theorie.Reseaux

section GeneralBlockSeparatingPartition

variable {V E : Type*}

theorem whitney_nontrivial_partition_of_not_nonseparable
    (G : Network V E)
    (hinc : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hedges : ∃ e f : E, e ≠ f)
    (hn : ¬ ∃ hl : ∀ e : E, G.tail e ≠ G.head e,
      (∀ u v : V, G.Reaches u v) ∧ IsNonseparable G hl) :
    ∃ (S : Set E) (b : V), S.Nonempty ∧ (Sᶜ : Set E).Nonempty ∧
      G.edgePartBoundary S ⊆ ({b} : Set V) := by
  classical
  by_cases hl : ∀ e : E, G.tail e ≠ G.head e
  · by_cases hc : ∀ u v : V, G.Reaches u v
    · have hns : ¬ IsNonseparable G hl := fun h => hn ⟨hl, hc, h⟩
      unfold IsNonseparable at hns
      push Not at hns
      obtain ⟨b, hb⟩ := hns
      obtain ⟨S, hS, hSc, hB⟩ :=
        whitney_nontrivial_partition_of_cutVertex G hl hinc b hb
      exact ⟨S, b, hS, hSc, hB⟩
    · push Not at hc
      obtain ⟨a, b, hab⟩ := hc
      obtain ⟨S, hS, hSc, hB⟩ :=
        whitney_nontrivial_partition_of_disconnected G hinc a b hab
      refine ⟨S, a, hS, hSc, ?_⟩
      rw [hB]
      exact Set.empty_subset _
  · push Not at hl
    obtain ⟨e, he⟩ := hl
    obtain ⟨i, j, hij⟩ := hedges
    have hf : ∃ f : E, f ≠ e := by
      by_cases hi : i = e
      · exact ⟨j, fun hj => hij (hi.trans hj.symm)⟩
      · exact ⟨i, hi⟩
    obtain ⟨f, hf⟩ := hf
    obtain ⟨S, hS, hSc, hB⟩ :=
      whitney_nontrivial_partition_of_loop G e f he hf
    exact ⟨S, G.tail e, hS, hSc, hB⟩

end GeneralBlockSeparatingPartition

end Theorie.Reseaux

namespace Theorie.Reseaux

section IncidentBlockSeparatingPartition

variable {V E : Type*} [Fintype V] [DecidableEq E]

omit [DecidableEq E] in
theorem whitney_incident_partition_of_not_blockCandidate
    (G : Network V E) (S : Finset E)
    (hS : S.Nonempty) (hn : ¬ G.IsGraphicBlockCandidate S) :
    ∃ (T : Set (↥S)) (b : ↥(incidentVerticesFinset G S)),
      T.Nonempty ∧ (Tᶜ : Set (↥S)).Nonempty ∧
      (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({b} : Set _ ) := by
  classical
  let H := G.incidentSubnetwork S
  have hc : S.card ≠ 1 := fun h => hn ⟨hS, Or.inl h⟩
  have hedges : ∃ e f : ↥S, e ≠ f := by
    by_contra h
    push Not at h
    obtain ⟨e, he⟩ := hS
    apply hc
    apply Finset.card_eq_one.mpr
    refine ⟨e, ?_⟩
    ext f
    constructor
    · intro hf
      exact Finset.mem_singleton.mpr (congrArg Subtype.val (h ⟨f, hf⟩ ⟨e, he⟩))
    · intro hf
      have hfe := Finset.mem_singleton.mp hf
      simpa [hfe] using he
  have hns : ¬ ∃ hl : ∀ e : ↥S, H.tail e ≠ H.head e,
      (∀ u v, H.Reaches u v) ∧ IsNonseparable H hl := by
    intro h
    exact hn ⟨hS, Or.inr h⟩
  exact whitney_nontrivial_partition_of_not_nonseparable H
    (G.incidentSubnetwork_every_vertex_incident S) hedges hns

end IncidentBlockSeparatingPartition

end Theorie.Reseaux

namespace Theorie.Reseaux

section BlockPartitionCardinality

variable {E : Type*} [DecidableEq E]

theorem whitney_partition_finsets_card_lt
    (S : Finset E) (T : Set (↥S))
    (hT : T.Nonempty) (hTc : (Tᶜ : Set (↥S)).Nonempty) :
    ∃ A B : Finset E, A.Nonempty ∧ B.Nonempty ∧
      A ∪ B = S ∧ Disjoint A B ∧
      A.card < S.card ∧ B.card < S.card ∧
      ∀ e : ↥S, (e.val ∈ A ↔ e ∈ T) ∧
        (e.val ∈ B ↔ e ∉ T) := by
  classical
  let A := S.filter (fun e => ∃ h : e ∈ S, (⟨e, h⟩ : ↥S) ∈ T)
  let B := S.filter (fun e => ¬ ∃ h : e ∈ S, (⟨e, h⟩ : ↥S) ∈ T)
  have ha (e : ↥S) : e.val ∈ A ↔ e ∈ T := by
    simp [A, e.property]
  have hb (e : ↥S) : e.val ∈ B ↔ e ∉ T := by
    simp [B, e.property]
  obtain ⟨a, hat⟩ := hT
  obtain ⟨b, hbt⟩ := hTc
  have hAS : A ⊆ S := Finset.filter_subset _ _
  have hBS : B ⊆ S := Finset.filter_subset _ _
  have hAu : A ∪ B = S := by
    ext e
    constructor
    · intro he
      rcases Finset.mem_union.mp he with he | he
      · exact hAS he
      · exact hBS he
    · intro he
      apply Finset.mem_union.mpr
      by_cases ht : (⟨e, he⟩ : ↥S) ∈ T
      · exact Or.inl ((ha ⟨e, he⟩).mpr ht)
      · exact Or.inr ((hb ⟨e, he⟩).mpr ht)
  have hAB : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro e hea heb
    exact ((hb ⟨e, hAS hea⟩).mp heb) ((ha ⟨e, hAS hea⟩).mp hea)
  have hAl : A.card < S.card := by
    apply Finset.card_lt_card
    exact lt_of_le_of_ne hAS (fun h => hbt ((ha b).mp (h.symm ▸ b.property)))
  have hBl : B.card < S.card := by
    apply Finset.card_lt_card
    exact lt_of_le_of_ne hBS (fun h => ((hb a).mp (h.symm ▸ a.property)) hat)
  exact ⟨A, B, ⟨a.val, (ha a).mpr hat⟩, ⟨b.val, (hb b).mpr hbt⟩,
    hAu, hAB, hAl, hBl, fun e => ⟨ha e, hb e⟩⟩

end BlockPartitionCardinality

end Theorie.Reseaux

namespace Theorie.Reseaux

section IncidentBlockDecompositionStep

variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitney_incident_block_decomposition_step
    (G : Network V E) (S : Finset E)
    (hS : S.Nonempty) (hn : ¬ G.IsGraphicBlockCandidate S) :
    ∃ (T : Set (↥S)) (b : ↥(incidentVerticesFinset G S))
      (A B : Finset E),
      A.Nonempty ∧ B.Nonempty ∧ A ∪ B = S ∧ Disjoint A B ∧
      A.card < S.card ∧ B.card < S.card ∧
      (∀ e : ↥S, (e.val ∈ A ↔ e ∈ T) ∧ (e.val ∈ B ↔ e ∉ T)) ∧
      (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({b} : Set _) ∧
      (whitneyBoundarySplit (G.incidentSubnetwork S) T b).edgePartBoundary T = ∅ ∧
      WhitneyTwoIsomorphic (G.incidentSubnetwork S)
        (whitneyBoundarySplit (G.incidentSubnetwork S) T b)
        (Equiv.refl (↥S)) := by
  obtain ⟨T, b, hT, hTc, hBoundary⟩ :=
    whitney_incident_partition_of_not_blockCandidate G S hS hn
  obtain ⟨A, B, hA, hB, hUnion, hDisj, hAl, hBl, hmem⟩ :=
    whitney_partition_finsets_card_lt S T hT hTc
  exact ⟨T, b, A, B, hA, hB, hUnion, hDisj, hAl, hBl, hmem,
    hBoundary,
    whitneyBoundarySplit_boundary_eq_empty (G.incidentSubnetwork S) T b hBoundary,
    whitneyBoundarySplit_twoIsomorphic (G.incidentSubnetwork S) T b hBoundary⟩

end IncidentBlockDecompositionStep

end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneySplitPartEndpoints
variable {V E : Type*}

theorem whitneySplitEndpoint_of_mem
    (S : Set E) (b : V) (e : E) (v : V) (he : e ∈ S) :
    whitneySplitEndpoint S b e v = (by classical exact if v = b then none else some v) := by
  classical
  by_cases hv : v = b
  · simp [whitneySplitEndpoint, he, hv]
  · simp [whitneySplitEndpoint, he, hv]

theorem whitneySplitEndpoint_of_not_mem
    (S : Set E) (b : V) (e : E) (v : V) (he : e ∉ S) :
    whitneySplitEndpoint S b e v = some v := by
  classical
  simp [whitneySplitEndpoint, he]

end WhitneySplitPartEndpoints
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySplitPartInjectivity
variable {V E : Type*}

theorem whitneySplitEndpoint_injective (S : Set E) (b : V) (e : E) :
    Function.Injective (whitneySplitEndpoint S b e) := by
  intro u v huv
  have h := congrArg (fun z : Option V => z.getD b) huv
  simpa only [whitneySplitEndpoint_getD] using h

theorem whitneySplitEndpoint_eq_of_same_part
    (S : Set E) (b : V) (e f : E) (v : V)
    (h : e ∈ S ↔ f ∈ S) :
    whitneySplitEndpoint S b e v = whitneySplitEndpoint S b f v := by
  classical
  by_cases he : e ∈ S
  · rw [whitneySplitEndpoint_of_mem S b e v he,
      whitneySplitEndpoint_of_mem S b f v (h.mp he)]
  · have hf : f ∉ S := fun hf => he (h.mpr hf)
    rw [whitneySplitEndpoint_of_not_mem S b e v he,
      whitneySplitEndpoint_of_not_mem S b f v hf]

end WhitneySplitPartInjectivity
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyIncidentVertexTransport
variable {V W E : Type*} [Fintype V] [Fintype W]

/-- An endpoint-preserving vertex injection identifies the vertices incident to the chosen edges. -/
noncomputable def whitneyIncidentVertexTransport
    (G : Network V E) (H : Network W E) (S : Finset E)
    (p : V → W) (hp : Function.Injective p)
    (ht : ∀ e ∈ S, p (G.tail e) = H.tail e)
    (hh : ∀ e ∈ S, p (G.head e) = H.head e) :
    ↥(incidentVerticesFinset G S) ≃ ↥(incidentVerticesFinset H S) := by
  classical
  let q : ↥(incidentVerticesFinset G S) → ↥(incidentVerticesFinset H S) := fun v =>
    ⟨p v.val, by
      obtain ⟨e, he, hv⟩ := (mem_incidentVerticesFinset G S v.val).mp v.property
      apply (mem_incidentVerticesFinset H S (p v.val)).mpr
      refine ⟨e, he, ?_⟩
      rcases hv with hv | hv
      · exact Or.inl ((ht e he).symm.trans (congrArg p hv))
      · exact Or.inr ((hh e he).symm.trans (congrArg p hv))⟩
  apply Equiv.ofBijective q
  constructor
  · intro a b hab
    apply Subtype.ext
    apply hp
    exact congrArg (fun z : ↥(incidentVerticesFinset H S) => z.val) hab
  · intro w
    obtain ⟨e, he, hw⟩ := (mem_incidentVerticesFinset H S w.val).mp w.property
    rcases hw with hw | hw
    · refine ⟨⟨G.tail e, (mem_incidentVerticesFinset G S _).mpr ⟨e, he, Or.inl rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact (ht e he).trans hw
    · refine ⟨⟨G.head e, (mem_incidentVerticesFinset G S _).mpr ⟨e, he, Or.inr rfl⟩⟩, ?_⟩
      apply Subtype.ext
      exact (hh e he).trans hw

end WhitneyIncidentVertexTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyIncidentTransportIsomorphism
variable {V W E : Type*} [Fintype V] [Fintype W]

theorem whitneyIncidentTransport_twoIsomorphic
    (G : Network V E) (H : Network W E) (S : Finset E)
    (p : V → W) (hp : Function.Injective p)
    (ht : ∀ e ∈ S, p (G.tail e) = H.tail e)
    (hh : ∀ e ∈ S, p (G.head e) = H.head e) :
    WhitneyTwoIsomorphic (G.incidentSubnetwork S)
      (H.incidentSubnetwork S) (Equiv.refl (↥S)) := by
  classical
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _
    (whitneyIncidentVertexTransport G H S p hp ht hh) (Equiv.refl (↥S))
  intro e
  left
  constructor
  · apply Subtype.ext
    exact ht e.val e.property
  · apply Subtype.ext
    exact hh e.val e.property

theorem whitneyBoundarySplit_incident_twoIsomorphic
    (G : Network V E) (S : Set E) (b : V) (A : Finset E)
    (e₀ : E) (hA : ∀ e ∈ A, e ∈ S ↔ e₀ ∈ S) :
    WhitneyTwoIsomorphic (G.incidentSubnetwork A)
      ((whitneyBoundarySplit G S b).incidentSubnetwork A)
      (Equiv.refl (↥A)) := by
  classical
  apply whitneyIncidentTransport_twoIsomorphic G (whitneyBoundarySplit G S b) A
    (whitneySplitEndpoint S b e₀) (whitneySplitEndpoint_injective S b e₀)
  · intro e he
    exact whitneySplitEndpoint_eq_of_same_part S b e₀ e (G.tail e) (hA e he).symm
  · intro e he
    exact whitneySplitEndpoint_eq_of_same_part S b e₀ e (G.head e) (hA e he).symm

end WhitneyIncidentTransportIsomorphism
end Theorie.Reseaux
