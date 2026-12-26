/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Matroides.MatroidSeparations
public import LeanPool.WhitneyTwoIsomorphism.Graphes.EdgeSeparations
public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidTransport
public import LeanPool.WhitneyTwoIsomorphism.Graphes.EdgeVertexConnectivity
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicTreeBases
public import LeanPool.WhitneyTwoIsomorphism.Graphes.GraphicLatticeIndecomposability

/-! # Connectivity of graphic matroids -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
open Theorie.Matroides

open scoped Matroid

section GraphicConnectivity
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem Network.graphicMatroid_connected_iff_noCircuitSeparatingPartition [Finite E]
    (G : Network V E) :
    MatroidCircuitConnected G.graphicMatroid ↔ HasNoCircuitSeparatingPartition G := by
  classical
  let := Fintype.ofFinite E
  rw [matroidCircuitConnected_iff_no_separatingPartition]
  constructor
  · rintro hn ⟨S, hS, hSc, hs⟩
    apply hn
    refine ⟨S, Sᶜ, hS, hSc, ?_, ?_, ?_⟩
    · rw [Set.disjoint_left]
      exact fun _ hx hy => hy hx
    · simp
    · intro C hC
      let T : Finset E := C.toFinite.toFinset
      have hT : (T : Set E) = C := Set.Finite.coe_toFinset _
      have ht : IsCircuit G T := (G.graphicMatroid_isCircuit_iff T).mp (hT.symm ▸ hC)
      simpa only [hT] using hs T ht
  · rintro hn ⟨X, Y, hX, hY, hd, hu, hs⟩
    have hYu : Y = Xᶜ := by
      ext e
      constructor
      · intro heY heX
        exact Set.disjoint_left.mp hd heX heY
      · intro heX
        have he : e ∈ X ∪ Y := by
          rw [hu, Network.graphicMatroid_ground]
          exact Set.mem_univ e
        exact he.elim (fun h => False.elim (heX h)) id
    apply hn
    refine ⟨X, hX, hYu ▸ hY, ?_⟩
    intro C hC
    have ht := (G.graphicMatroid_isCircuit_iff C).mpr hC
    simpa only [hYu] using hs (C : Set E) ht

end GraphicConnectivity

section ReachabilityConfinement
variable {V E : Type*}

theorem network_reaches_mem_of_stable (G : Network V E)
    (U : Set V) (hs : ∀ e : E, G.tail e ∈ U ↔ G.head e ∈ U)
    {a b : V} (ha : a ∈ U) (hr : G.Reaches a b) : b ∈ U := by
  induction hr with
  | refl => exact ha
  | tail _ hadj ih =>
    rcases hadj with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · rw [← hh]
      exact (hs e).mp (ht.symm ▸ ih)
    · rw [← ht]
      exact (hs e).mpr (hh.symm ▸ ih)

theorem network_reaches_restrict_filter_of_stable
    (G : Network V E) (S : Finset E) (U : Set V)
    [DecidablePred (fun v : V => v ∈ U)]
    (hs : ∀ e : E, G.tail e ∈ U ↔ G.head e ∈ U)
    {a b : V} (ha : a ∈ U)
    (hr : (G.restrictEdges S).Reaches a b) :
    (G.restrictEdges (S.filter (fun e => G.tail e ∈ U))).Reaches a b := by
  classical
  have hl : b ∈ U ∧
      (G.restrictEdges (S.filter (fun e => G.tail e ∈ U))).Reaches a b := by
    induction hr with
    | refl => exact ⟨ha, Relation.ReflTransGen.refl⟩
    | tail _ hadj ih =>
      rcases hadj with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
      · have he : G.tail e.val ∈ U := ht.symm ▸ ih.1
        let f : ↥(S.filter (fun e => G.tail e ∈ U)) :=
          ⟨e.val, Finset.mem_filter.mpr ⟨e.property, he⟩⟩
        exact ⟨hh ▸ (hs e.val).mp he, ih.2.tail (Or.inl ⟨f, ht, hh⟩)⟩
      · have he : G.head e.val ∈ U := hh.symm ▸ ih.1
        have htU := (hs e.val).mpr he
        let f : ↥(S.filter (fun e => G.tail e ∈ U)) :=
          ⟨e.val, Finset.mem_filter.mpr ⟨e.property, htU⟩⟩
        exact ⟨ht ▸ htU, ih.2.tail (Or.inr ⟨f, ht, hh⟩)⟩
  exact hl.2

end ReachabilityConfinement

section GraphicConnectedness
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [Fintype V] in
theorem network_circuit_confined_of_stable [Finite V] (G : Network V E)
    (U : Set V) (hs : ∀ e : E, G.tail e ∈ U ↔ G.head e ∈ U)
    (C : Finset E) (hC : IsCircuit G C) :
    (∀ e ∈ C, G.tail e ∈ U) ∨ (∀ e ∈ C, G.tail e ∉ U) := by
  classical
  let := Fintype.ofFinite V
  by_cases h : ∃ e ∈ C, G.tail e ∈ U
  · obtain ⟨e, he, heU⟩ := h
    left
    let T := C.filter (fun f => G.tail f ∈ U)
    have heT : e ∈ T := Finset.mem_filter.mpr ⟨he, heU⟩
    have hr := network_reaches_restrict_filter_of_stable G (C.erase e) U hs heU
      (D1_circuit_edge_reaches G hC he)
    have hsub : (C.erase e).filter (fun f => G.tail f ∈ U) ⊆ T.erase e := by
      intro f hf
      obtain ⟨hfC, hfU⟩ := Finset.mem_filter.mp hf
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hfC
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_filter.mpr ⟨hmem, hfU⟩⟩
    have hn : ¬ G.IsEdgeForest T := by
      intro hforest
      exact hforest e heT (G.reaches_restrictEdges_mono hsub hr)
    have hTC : T ⊆ C := Finset.filter_subset _ _
    have heq : T = C := by
      by_contra hne
      exact hn (hC.2 T (lt_of_le_of_ne hTC hne))
    intro f hf
    have hfT : f ∈ T := heq.symm ▸ hf
    exact (Finset.mem_filter.mp hfT).2
  · right
    intro e he heU
    exact h ⟨e, he, heU⟩

omit [Fintype E] in
theorem Network.reaches_all_of_graphicMatroid_connected [Finite E] (G : Network V E)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hc : MatroidCircuitConnected G.graphicMatroid) :
    ∀ u v : V, G.Reaches u v := by
  classical
  let := Fintype.ofFinite E
  intro u v
  by_contra hn
  let U : Set V := {w | G.Reaches u w}
  have hs : ∀ e : E, G.tail e ∈ U ↔ G.head e ∈ U := by
    intro e
    constructor
    · intro h
      exact h.tail (Or.inl ⟨e, rfl, rfl⟩)
    · intro h
      exact h.tail (Or.inr ⟨e, rfl, rfl⟩)
  let S : Set E := {e | G.tail e ∈ U}
  have hu : u ∈ U := Relation.ReflTransGen.refl
  obtain ⟨e, he⟩ := hi u
  obtain ⟨f, hf⟩ := hi v
  have heS : e ∈ S := by
    change G.tail e ∈ U
    rcases he with h | h
    · exact h.symm ▸ hu
    · exact (hs e).mpr (h.symm ▸ hu)
  have hfS : f ∉ S := by
    intro h
    change G.tail f ∈ U at h
    apply hn
    rcases hf with ht | hh
    · exact ht ▸ h
    · exact hh ▸ (hs f).mp h
  apply (G.graphicMatroid_connected_iff_noCircuitSeparatingPartition.mp hc)
  refine ⟨S, ⟨e, heS⟩, ⟨f, hfS⟩, ?_⟩
  intro C hC
  exact network_circuit_confined_of_stable G U hs C hC

end GraphicConnectedness

section NontrivialGraphicConnectedness
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem Network.loopless_bridgeless_of_graphicMatroid_connected
    (G : Network V E) (hc : MatroidCircuitConnected G.graphicMatroid)
    (hn : ∃ a b : E, a ≠ b) :
    (∀ e : E, G.tail e ≠ G.head e) ∧
      (∀ e : E, (G.restrictEdges (Finset.univ.erase e)).Reaches
        (G.tail e) (G.head e)) := by
  classical
  have h (e : E) : ¬ G.graphicMatroid.IsLoop e ∧ ¬ G.graphicMatroid.IsColoop e := by
    obtain ⟨a, b, hab⟩ := hn
    have hf : ∃ f : E, e ≠ f := by
      by_cases he : e = a
      · exact ⟨b, he ▸ hab⟩
      · exact ⟨a, he⟩
    obtain ⟨f, hef⟩ := hf
    let x : G.graphicMatroid.E := ⟨e, by simp⟩
    let y : G.graphicMatroid.E := ⟨f, by simp⟩
    have hxy : x ≠ y := fun he => hef (congrArg Subtype.val he)
    exact matroid_noLoop_noColoop_of_connected G.graphicMatroid hc x y hxy
  constructor
  · intro e he
    exact (h e).1 ((G.graphicMatroid_isLoop_iff e).mpr he)
  · intro e
    by_contra he
    exact (h e).2 ((G.graphicMatroid_isColoop_iff e).mpr he)

end NontrivialGraphicConnectedness

section IndexedPendant
variable {V E : Type*} [Fintype E]

theorem indexedDegree_eq_one_unique_incident (G : Network V E)
    (v : V) (hd : indexedDegree G v = 1) :
    ∃ e : E, (G.tail e = v ∨ G.head e = v) ∧
      ∀ f : E, (G.tail f = v ∨ G.head f = v) → f = e := by
  classical
  let w : E → ℕ := fun e =>
    (if G.tail e = v then 1 else 0) + (if G.head e = v then 1 else 0)
  have hs : ∑ e : E, w e = 1 := by
    have hh : ((∑ e : E, w e : ℕ) : ℤ) = 1 := by
      simpa only [indexedDegree, restrictedDegree, w] using hd
    exact_mod_cast hh
  have hw (e : E) (he : G.tail e = v ∨ G.head e = v) : 1 ≤ w e := by
    rcases he with h | h <;> simp [w, h]
  have hex : ∃ e : E, G.tail e = v ∨ G.head e = v := by
    by_contra hn
    push Not at hn
    have hz : ∑ e : E, w e = 0 := by
      apply Finset.sum_eq_zero
      intro e _
      simp [w, (hn e).1, (hn e).2]
    omega
  obtain ⟨e, he⟩ := hex
  refine ⟨e, he, ?_⟩
  intro f hf
  by_contra hne
  have hle : ∑ x ∈ ({e, f} : Finset E), w x ≤ ∑ x : E, w x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_insert (by simpa using Ne.symm hne), Finset.sum_singleton, hs] at hle
  have hwe := hw e he
  have hwf := hw f hf
  omega

end IndexedPendant

section PendantBridge
variable {V E : Type*} [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem network_reaches_eq_of_no_incident (G : Network V E)
    (v : V) (hn : ∀ e : E, G.tail e ≠ v ∧ G.head e ≠ v)
    {w : V} (hr : G.Reaches v w) : w = v := by
  induction hr with
  | refl => rfl
  | tail _ hadj ih =>
    rcases hadj with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
    · exact False.elim ((hn e).1 (ht.trans ih))
    · exact False.elim ((hn e).2 (hh.trans ih))

theorem Network.noPendantVertices_of_loopless_bridgeless
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hb : ∀ e : E, (G.restrictEdges (Finset.univ.erase e)).Reaches
      (G.tail e) (G.head e)) : NoPendantVertices G := by
  intro v hd
  obtain ⟨e, he, hu⟩ := indexedDegree_eq_one_unique_incident G v hd
  let K := G.restrictEdges (Finset.univ.erase e)
  have hn : ∀ f : ↥(Finset.univ.erase e), K.tail f ≠ v ∧ K.head f ≠ v := by
    intro f
    have hne := (Finset.mem_erase.mp f.property).1
    exact ⟨fun h => hne (hu f.val (Or.inl h)), fun h => hne (hu f.val (Or.inr h))⟩
  have hr : K.Reaches (G.tail e) (G.head e) := hb e
  rcases he with ht | hh
  · rw [ht] at hr
    have heq := network_reaches_eq_of_no_incident K v hn hr
    exact hl e (ht.trans heq.symm)
  · rw [hh] at hr
    have heq := network_reaches_eq_of_no_incident K v hn (K.reaches_reverse_path hr)
    exact hl e (heq.trans hh.symm)

end PendantBridge

section GraphicNonseparability
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem Network.graphicMatroid_connected_of_nonseparable [Finite E]
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hn : IsNonseparable G hl) :
    MatroidCircuitConnected G.graphicMatroid := by
  let := Fintype.ofFinite E
  apply G.graphicMatroid_connected_iff_noCircuitSeparatingPartition.mpr
  rintro ⟨S, hS, hSc, hs⟩
  exact F4_cut_indecomposable_of_nonseparable G hl hc hn
    (cut_decomposable_of_cycle_stable_partition G hl S hS hSc
      (stable_projection_of_circuits_confined G S hs))

omit [Fintype E] in
theorem Network.nonseparable_of_graphicMatroid_connected [Finite E]
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (he : ∃ a b : E, a ≠ b)
    (hm : MatroidCircuitConnected G.graphicMatroid) :
    IsNonseparable G hl := by
  let := Fintype.ofFinite E
  have hc := G.reaches_all_of_graphicMatroid_connected hi hm
  have hb := (G.loopless_bridgeless_of_graphicMatroid_connected hm he).2
  have hp := G.noPendantVertices_of_loopless_bridgeless hl hb
  exact (F6_noCircuitSeparatingPartition_iff_nonseparable G hl hc hp).mp
    (G.graphicMatroid_connected_iff_noCircuitSeparatingPartition.mp hm)

omit [Fintype E] in
theorem Network.graphicMatroid_connected_iff_connected_nonseparable [Finite E]
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (he : ∃ a b : E, a ≠ b) :
    MatroidCircuitConnected G.graphicMatroid ↔
      (∀ u v : V, G.Reaches u v) ∧ IsNonseparable G hl := by
  let := Fintype.ofFinite E
  constructor
  · intro hm
    exact ⟨G.reaches_all_of_graphicMatroid_connected hi hm,
      G.nonseparable_of_graphicMatroid_connected hl hi he hm⟩
  · rintro ⟨hc, hn⟩
    exact G.graphicMatroid_connected_of_nonseparable hl hc hn

end GraphicNonseparability

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides

open scoped Matroid

section GraphicTwoConnectedness
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [DecidableEq E] [Fintype E] in
theorem Network.exists_distinct_edges_of_noIsolated_threeVertices [Finite E]
    (G : Network V E)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hv : 3 ≤ Fintype.card V) : ∃ a b : E, a ≠ b := by
  classical
  let := Fintype.ofFinite E
  by_contra hn
  have heq : ∀ a b : E, a = b := by
    intro a b
    by_contra hab
    exact hn ⟨a, b, hab⟩
  have hV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v⟩ := hV
  obtain ⟨e, _⟩ := hi v
  have hall : (Finset.univ : Finset V) ⊆ {G.tail e, G.head e} := by
    intro w _
    obtain ⟨f, hf⟩ := hi w
    rw [heq f e] at hf
    rcases hf with ht | hh
    · simp [← ht]
    · simp [← hh]
  have hle := Finset.card_le_card hall
  have htwo : ({G.tail e, G.head e} : Finset V).card ≤ 2 := by
    by_cases h : G.tail e = G.head e <;> simp [h]
  rw [Finset.card_univ] at hle
  omega

omit [Fintype E] in
/-- The network is connected and remains connected after deletion of a vertex. -/
def Network.IsTwoVertexConnected (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) : Prop :=
  3 ≤ Fintype.card V ∧ (∀ u v : V, G.Reaches u v) ∧ IsNonseparable G hl

omit [Fintype E] in
theorem Network.graphicMatroid_connected_iff_twoVertexConnected [Finite E]
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hv : 3 ≤ Fintype.card V) :
    MatroidCircuitConnected G.graphicMatroid ↔ G.IsTwoVertexConnected hl := by
  let := Fintype.ofFinite E
  have he := G.exists_distinct_edges_of_noIsolated_threeVertices hi hv
  rw [G.graphicMatroid_connected_iff_connected_nonseparable hl hi he]
  exact ⟨fun h => ⟨hv, h.1, h.2⟩, fun h => h.2⟩

end GraphicTwoConnectedness

section GraphicLambda
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem Network.graphicMatroid_natRank [Finite E] (G : Network V E) (S : Finset E) :
    matroidNatRank G.graphicMatroid (S : Set E) = G.edgeRank S := by
  let := Fintype.ofFinite E
  unfold matroidNatRank
  rw [G.graphicMatroid_eRk]
  simp

theorem Network.graphicMatroid_lambda (G : Network V E) (S : Finset E) :
    matroidLambda G.graphicMatroid (S : Set E) =
      G.edgeRank S + G.edgeRank (Finset.univ \ S) - G.edgeRank Finset.univ := by
  have hE : G.graphicMatroid.E = ((Finset.univ : Finset E) : Set E) := by simp
  have hC : G.graphicMatroid.E \ (S : Set E) =
      ((Finset.univ \ S : Finset E) : Set E) := by simp
  unfold matroidLambda
  rw [hC, hE, G.graphicMatroid_natRank, G.graphicMatroid_natRank,
    G.graphicMatroid_natRank]

end GraphicLambda

section GraphicHistoricalConnectivity
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem Network.graphicMatroid_connected_iff_historical_nonseparable
    (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) :
    MatroidCircuitConnected G.graphicMatroid ↔ IsNonseparable G hl :=
  G.graphicMatroid_connected_iff_noCircuitSeparatingPartition.trans
    (F6_noCircuitSeparatingPartition_iff_nonseparable G hl hc hp)

theorem Network.graphicMatroid_connected_iff_cut_indecomposable
    (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) :
    MatroidCircuitConnected G.graphicMatroid ↔
      IsOrthogonallyIndecomposable G.intCutLattice :=
  G.graphicMatroid_connected_iff_noCircuitSeparatingPartition.trans
    (F6_noCircuitSeparatingPartition_iff_cut_indecomposable G hl hc hp)

theorem Network.graphicMatroid_connected_iff_cycle_indecomposable
    (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hp : NoPendantVertices G) :
    MatroidCircuitConnected G.graphicMatroid ↔
      IsOrthogonallyIndecomposable G.intCycleLattice :=
  G.graphicMatroid_connected_iff_noCircuitSeparatingPartition.trans
    (F6_noCircuitSeparatingPartition_iff_cycle_indecomposable G hl hc hp)

omit [Fintype E] in
theorem Network.graphicMatroid_no_oneSeparation_iff_historical [Finite E]
    (G : Network V E) :
    (¬ ∃ X : Set E, MatroidKSeparation G.graphicMatroid 1 X) ↔
      HasNoCircuitSeparatingPartition G := by
  let := Fintype.ofFinite E
  exact (matroidCircuitConnected_iff_no_oneSeparation G.graphicMatroid).symm.trans
    G.graphicMatroid_connected_iff_noCircuitSeparatingPartition

end GraphicHistoricalConnectivity

section GraphicBoundaryConnectivity
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem Network.coe_incidentVerticesFinset_eq_edgePartVertices
    (G : Network V E) (S : Finset E) :
    (incidentVerticesFinset G S : Set V) = G.edgePartVertices (S : Set E) := by
  ext v
  exact mem_incidentVerticesFinset G S v

theorem Network.graphicMatroid_lambda_add_one_le_boundary
    (G : Network V E) (S : Finset E)
    (hS : S.Nonempty) (hT : (Finset.univ \ S).Nonempty)
    (hc : ∀ u v : V, G.Reaches u v)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v) :
    matroidLambda G.graphicMatroid (S : Set E) + 1 ≤
      (G.edgePartBoundary (S : Set E)).ncard := by
  classical
  let T : Finset E := Finset.univ \ S
  let A := incidentVerticesFinset G S
  let B := incidentVerticesFinset G T
  have hAB : A ∪ B = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    obtain ⟨e, he⟩ := hi v
    by_cases hs : e ∈ S
    · exact Or.inl ((mem_incidentVerticesFinset G S v).mpr ⟨e, hs, he⟩)
    · exact Or.inr ((mem_incidentVerticesFinset G T v).mpr
        ⟨e, by simp [T, hs], he⟩)
  have hboundary : (↑(A ∩ B) : Set V) = G.edgePartBoundary (S : Set E) := by
    have ht : (T : Set E) = (S : Set E)ᶜ := by
      ext e
      simp [T]
    change (↑(incidentVerticesFinset G S ∩ incidentVerticesFinset G T) : Set V) = _
    rw [Finset.coe_inter, G.coe_incidentVerticesFinset_eq_edgePartVertices,
      G.coe_incidentVerticesFinset_eq_edgePartVertices, ht]
    rfl
  have hb : (G.edgePartBoundary (S : Set E)).ncard = (A ∩ B).card := by
    rw [← hboundary, Set.ncard_coe_finset]
  have hcards := Finset.card_union_add_card_inter A B
  rw [hAB, Finset.card_univ] at hcards
  have hrS : G.edgeRank S < A.card := edgeRank_lt_incident_card G S hS
  have hrT : G.edgeRank T < B.card := edgeRank_lt_incident_card G T hT
  obtain ⟨e, he⟩ := hS
  have hrU : G.edgeRank Finset.univ = Fintype.card V - 1 := by
    apply G.edgeRank_eq_card_sub_one_of_reaches Finset.univ (G.tail e)
    intro v
    exact G.reaches_transfer_of_edgePaths (G.restrictEdges Finset.univ)
      (fun f => by
        let g : ↥(Finset.univ : Finset E) := ⟨f, Finset.mem_univ f⟩
        exact Relation.ReflTransGen.single (Or.inl ⟨g, rfl, rfl⟩)) (hc v (G.tail e))
  have hv : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨G.tail e⟩
  have hX : (S : Set E) ⊆ G.graphicMatroid.E := by simp
  have hl := matroidLambda_add_rank G.graphicMatroid (S : Set E) hX
  have hE : G.graphicMatroid.E = ((Finset.univ : Finset E) : Set E) := by simp
  have hC : G.graphicMatroid.E \ (S : Set E) = (T : Set E) := by simp [T]
  rw [hC, hE, G.graphicMatroid_natRank, G.graphicMatroid_natRank,
    G.graphicMatroid_natRank, hrU] at hl
  omega

end GraphicBoundaryConnectivity

section GraphicSeparationComparison
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem Network.graphicMatroid_twoSeparation_of_edgeSeparation [Finite E]
    (G : Network V E) (X : Set E)
    (hc : ∀ u v : V, G.Reaches u v)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hs : G.IsEdgeSeparation X 2) :
    MatroidKSeparation G.graphicMatroid 2 X := by
  classical
  let := Fintype.ofFinite E
  obtain ⟨⟨e, he, f, hf, hef⟩, ⟨g, hg, h, hh, hgh⟩, U, hU, hB⟩ := hs
  let S := X.toFinite.toFinset
  let T : Finset E := Finset.univ \ S
  have hS : (S : Set E) = X := by simp [S]
  have hT : (T : Set E) = Xᶜ := by
    ext a
    simp [T, S]
  have heS : e ∈ S := by simpa [S] using he
  have hfS : f ∈ S := by simpa [S] using hf
  have hgT : g ∈ T := by simpa [T, S] using hg
  have hhT : h ∈ T := by simpa [T, S] using hh
  have hpairS : ({e, f} : Finset E) ⊆ S := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact heS
    · exact hfS
  have hpairT : ({g, h} : Finset E) ⊆ T := by
    intro a ha
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact hgT
    · exact hhT
  have hcardS : 2 ≤ S.card := by
    simpa [hef] using Finset.card_le_card hpairS
  have hcardT : 2 ≤ T.card := by
    simpa [hgh] using Finset.card_le_card hpairT
  have hl := G.graphicMatroid_lambda_add_one_le_boundary S
    ⟨e, heS⟩ ⟨g, hgT⟩ hc hi
  rw [hS] at hl
  have hb : (G.edgePartBoundary X).ncard ≤ U.card := by
    simpa only [Set.ncard_coe_finset] using Set.ncard_le_ncard hB
  have hX : X ⊆ G.graphicMatroid.E := by simp
  have hY : G.graphicMatroid.E \ X = Xᶜ := by
    ext a
    simp
  refine ⟨hX, ?_, ?_, by omega⟩
  · rw [← hS, Set.ncard_coe_finset]
    exact hcardS
  · rw [hY, ← hT, Set.ncard_coe_finset]
    exact hcardT

omit [Fintype E] in
theorem Network.graphicMatroid_exists_twoSeparation_of_hasEdgeSeparation [Finite E]
    (G : Network V E)
    (hc : ∀ u v : V, G.Reaches u v)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hs : G.HasEdgeSeparation 2) :
    ∃ X : Set E, MatroidKSeparation G.graphicMatroid 2 X := by
  let := Fintype.ofFinite E
  obtain ⟨X, hX⟩ := hs
  exact ⟨X, G.graphicMatroid_twoSeparation_of_edgeSeparation X hc hi hX⟩

omit [Fintype E] in
theorem Network.no_edgeSeparation_of_graphicMatroid_no_twoSeparation [Finite E]
    (G : Network V E)
    (hc : ∀ u v : V, G.Reaches u v)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hn : ¬ ∃ X : Set E, MatroidKSeparation G.graphicMatroid 2 X) :
    ¬ G.HasEdgeSeparation 2 := by
  let := Fintype.ofFinite E
  exact fun hs => hn (G.graphicMatroid_exists_twoSeparation_of_hasEdgeSeparation hc hi hs)

end GraphicSeparationComparison

section GraphicVertexConnectivityComparison
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] in
theorem Network.threeVertexConnected_of_graphicMatroid_no_twoSeparation [Finite E]
    (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hc : ∀ u v : V, G.Reaches u v)
    (hV : 3 < Nat.card V)
    (hi : ∀ v : V, ∃ e f : E, e ≠ f ∧
      (G.tail e = v ∨ G.head e = v) ∧
      (G.tail f = v ∨ G.head f = v))
    (hn : ¬ ∃ X : Set E, MatroidKSeparation G.graphicMatroid 2 X) :
    IsVertexConnected (G.simpleSupport hl) 3 := by
  let := Fintype.ofFinite E
  have hinc : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v := by
    intro v
    obtain ⟨e, f, hef, he, hf⟩ := hi v
    exact ⟨e, he⟩
  exact G.three_connected_of_no_edgeSeparation hl hV hi
    (G.no_edgeSeparation_of_graphicMatroid_no_twoSeparation hc hinc hn)

omit [Fintype E] in
theorem Network.graphicMatroid_exactTwoSeparation_of_edgeSeparation [Finite E]
    (G : Network V E) (X : Set E)
    (hc : ∀ u v : V, G.Reaches u v)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hm : MatroidCircuitConnected G.graphicMatroid)
    (hs : G.IsEdgeSeparation X 2) :
    MatroidExactKSeparation G.graphicMatroid 2 X := by
  let := Fintype.ofFinite E
  exact matroid_twoSeparation_exact_of_connected G.graphicMatroid hm X
    (G.graphicMatroid_twoSeparation_of_edgeSeparation X hc hi hs)

end GraphicVertexConnectivityComparison

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides

section HistoricalTwoVertexConnectivity
variable {V E : Type*} [Fintype V]

/-- The network formulation of two-vertex connectivity agrees with the
historical vertex-deletion definition on its simple support. -/
theorem Network.isTwoVertexConnected_iff_isVertexConnected
    (G : Network V E)
    (hl : ∀ e : E, G.tail e ≠ G.head e) :
    G.IsTwoVertexConnected hl ↔ IsVertexConnected (G.simpleSupport hl) 2 := by
  classical
  let H := G.simpleSupport hl
  have hcard : Nat.card V = Fintype.card V := Nat.card_eq_fintype_card
  have hzero : (H.induce ((∅ : Set V)ᶜ)).Connected ↔ H.Connected := by
    constructor
    · intro h
      let f : H.induce ((∅ : Set V)ᶜ) →g H :=
        { toFun := Subtype.val, map_rel' := fun h => h }
      exact SimpleGraph.Connected.map f (fun v => ⟨⟨v, by simp⟩, rfl⟩) h
    · intro h
      let f : H →g H.induce ((∅ : Set V)ᶜ) :=
        { toFun := fun v => ⟨v, by simp⟩, map_rel' := fun h => h }
      exact SimpleGraph.Connected.map f (fun v => ⟨v.val, Subtype.ext rfl⟩) h
  constructor
  · rintro ⟨hv, hr, hn⟩
    have hc : H.Connected := by
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card V)
      exact H.connected_iff_exists_forall_reachable.mpr
        ⟨v, fun w => (G.simpleSupport_reachable hl v w).mpr (hr v w)⟩
    refine ⟨by omega, ?_⟩
    intro S hS
    by_cases hz : S.card = 0
    · have he := Finset.card_eq_zero.mp hz
      subst S
      rw [Finset.coe_empty]
      exact hzero.mpr hc
    · obtain ⟨b, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
      rw [Finset.coe_singleton]
      change (H.induce ({b} : Set V)ᶜ).Connected
      by_contra hd
      have hs : (({b} : Set V)ᶜ).Nonempty := by
        by_contra! h
        have he : ∀ v : V, v = b := by
          intro v
          have hm : v ∈ ({b} : Set V) := by
            by_contra hn
            have hc : v ∈ ({b} : Set V)ᶜ := hn
            rw [h] at hc
            exact Set.notMem_empty v hc
          exact Set.mem_singleton_iff.mp hm
        have hh := Fintype.card_eq_one_of_forall_eq he
        omega
      exact hn b (exists_distinct_induced_components H _ hs hd)
  · intro h
    have hc : H.Connected := by
      have he := h.2 ∅ (by simp)
      rw [Finset.coe_empty] at he
      exact hzero.mp he
    have hv := h.1
    rw [hcard] at hv
    refine ⟨by omega, ?_, ?_⟩
    · intro u v
      exact (G.simpleSupport_reachable hl u v).mp (hc.preconnected u v)
    · intro b hb
      have hd : (H.induce ({b} : Set V)ᶜ).Connected := by
        have he := h.2 {b} (by simp)
        rw [Finset.coe_singleton] at he
        exact he
      obtain ⟨C, D, hCD⟩ := hb
      obtain ⟨u, hu⟩ := C.nonempty_supp
      obtain ⟨v, hv⟩ := D.nonempty_supp
      have huv := SimpleGraph.ConnectedComponent.sound (hd.preconnected u v)
      have hCu := SimpleGraph.ConnectedComponent.eq_of_common_vertex hu
        (show u ∈ ((H.induce ({b} : Set V)ᶜ).connectedComponentMk u).supp
          from by simp)
      have hDv := SimpleGraph.ConnectedComponent.eq_of_common_vertex hv
        (show v ∈ ((H.induce ({b} : Set V)ᶜ).connectedComponentMk v).supp
          from by simp)
      exact hCD (hCu.trans (huv.trans hDv.symm))

end HistoricalTwoVertexConnectivity

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides

/-- A loopless network without isolated vertices and with at least three vertices
has a connected graphic matroid exactly when its simple support is two-vertex-connected. -/
theorem Network.graphicMatroid_connected_iff_isVertexConnected
    {V E : Type*} [Fintype V] [Finite E] [DecidableEq E]
    (G : Network V E) (hl : ∀ e : E, G.tail e ≠ G.head e)
    (hi : ∀ v : V, ∃ e : E, G.tail e = v ∨ G.head e = v)
    (hv : 3 ≤ Fintype.card V) :
    MatroidCircuitConnected G.graphicMatroid ↔ IsVertexConnected (G.simpleSupport hl) 2 := by
  let := Fintype.ofFinite E
  exact (G.graphicMatroid_connected_iff_twoVertexConnected hl hi hv).trans
    (G.isTwoVertexConnected_iff_isVertexConnected hl)

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides

theorem Network.univ_independent_of_reaches_card_sub_one
    {V E : Type*} [Fintype V] [Fintype E]
    (G : Network V E) (a : V) (hc : ∀ v, G.Reaches v a)
    (hn : Fintype.card E = Fintype.card V - 1) :
    G.IsEdgeIndependent Finset.univ := by
  classical
  have hr : ∀ v, (G.restrictEdges Finset.univ).Reaches v a := by
    intro v
    apply G.reaches_transfer_of_edgePaths (G.restrictEdges Finset.univ) _ (hc v)
    intro e
    exact Relation.ReflTransGen.single (Or.inl ⟨⟨e, Finset.mem_univ e⟩, rfl, rfl⟩)
  unfold Network.IsEdgeIndependent
  rw [G.edgeRank_eq_card_sub_one_of_reaches Finset.univ a hr, Finset.card_univ]
  exact hn.symm

end Theorie.Reseaux

namespace Theorie.Reseaux
open Theorie.Matroides
open scoped Matroid
section WhitneyContactReachabilityTransport
variable {V W E F : Type*} [Fintype V] [Fintype W] [Fintype E] [Fintype F] [DecidableEq E] [dF :
    DecidableEq F]
omit [Fintype E] [Fintype F] in
theorem whitney_edgeRank_map_eq [Finite E] [Finite F]
    (G : Network V E) (H : Network W F) (f : E ≃ F)
    (hm : G.graphicMatroid.mapEquiv f = H.graphicMatroid) (S : Finset E) :
    G.edgeRank S = H.edgeRank (S.map f.toEmbedding) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  rw [← G.graphicMatroid_natRank, ← H.graphicMatroid_natRank]
  unfold matroidNatRank
  have h := (G.graphicMatroid_map_eq_iff_rank H f).mp hm (S : Set E)
  rw [Finset.coe_map]
  exact congrArg ENat.toNat h

end WhitneyContactReachabilityTransport
end Theorie.Reseaux
