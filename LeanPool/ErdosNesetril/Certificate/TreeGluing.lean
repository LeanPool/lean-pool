/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.FlagForest

/-! Gluing two trees along a common labelled subgraph. The auxiliary roots
of the flag forests belong to the common subgraph, so it is nonempty. -/

@[expose] public section

namespace EN.Certificate

section TreeGluing

variable {R X Y : Type*}

/-- Map the rooted vertices and left extension into the combined vertex type. -/
def combineLeft : R ⊕ X ↪ R ⊕ (X ⊕ Y) where
  toFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  inj' := by rintro (a | a) (b | b) h <;> cases h <;> rfl

/-- Map the rooted vertices and right extension into the combined vertex type. -/
def combineRight : R ⊕ Y ↪ R ⊕ (X ⊕ Y) where
  toFun := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  inj' := by rintro (a | a) (b | b) h <;> cases h <;> rfl

/-- Embed the root vertices into the graph on the combined extensions. -/
def rootIn (X : Type*) : R ↪ R ⊕ X :=
  Function.Embedding.inl

/-- The root inclusion for the graph formed by gluing the flags. -/
def combinedRoot : R ↪ R ⊕ (X ⊕ Y) := rootIn _

/-- The graph consisting of cross edges between the two unshared sides. -/
def crossGraph (cross : X → Y → Prop) : SimpleGraph (R ⊕ (X ⊕ Y)) where
  Adj
    | .inr (.inl x), .inr (.inr y) => cross x y
    | .inr (.inr y), .inr (.inl x) => cross x y
    | _, _ => False
  symm := ⟨by rintro (r | (x | y)) (r' | (x' | y')) h <;> exact h⟩
  loopless := ⟨by rintro (r | (x | y)) h <;> exact h⟩

/-- Retain both rooted subgraphs and insert the specified cross edges. -/
def combineGraphs (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) : SimpleGraph (R ⊕ (X ⊕ Y)) :=
  (F.map combineLeft ⊔ G.map combineRight) ⊔ crossGraph cross

private theorem combine_connected [Nonempty R] (F : SimpleGraph (R ⊕ X))
    (G : SimpleGraph (R ⊕ Y)) (cross : X → Y → Prop)
    (hF : F.Connected) (hG : G.Connected) : (combineGraphs F G cross).Connected := by
  obtain ⟨r⟩ := ‹Nonempty R›
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  use Sum.inl r
  have leftLE : F.map (combineLeft (Y := Y)) ≤ combineGraphs F G cross :=
    le_sup_left.trans le_sup_left
  have rightLE : G.map (combineRight (X := X)) ≤ combineGraphs F G cross :=
    le_sup_right.trans le_sup_left
  have hleft (v : R ⊕ X) :
      (combineGraphs F G cross).Reachable (Sum.inl r) (combineLeft v) :=
    (hF (Sum.inl r) v).map (SimpleGraph.Embedding.map combineLeft F).toHom |>.mono leftLE
  have hright (v : R ⊕ Y) :
      (combineGraphs F G cross).Reachable (Sum.inl r) (combineRight v) :=
    (hG (Sum.inl r) v).map (SimpleGraph.Embedding.map combineRight G).toHom |>.mono rightLE
  rintro (a | (b | c))
  · exact hleft (.inl a)
  · exact hleft (.inr b)
  · exact hright (.inr c)

private theorem common_image (u : R ⊕ X) (v : R ⊕ Y) (h : combineLeft u = combineRight v) :
    ∃ r : R, u = .inl r ∧ v = .inl r := by
  cases u <;> cases v <;> cases h
  exact ⟨_, rfl, rfl⟩

private theorem combine_inter (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (agree : F.comap (rootIn X) = G.comap (rootIn Y)) :
    F.map (combineLeft (Y := Y)) ⊓ G.map combineRight =
      (F.comap (rootIn X)).map combinedRoot := by
  ext a b
  simp only [SimpleGraph.inf_adj, SimpleGraph.map_adj]
  constructor
  · rintro ⟨⟨u, v, he, rfl, rfl⟩, u', v', he', h₁, h₂⟩
    obtain ⟨r, rfl, rfl⟩ := common_image u u' h₁.symm
    obtain ⟨s, rfl, rfl⟩ := common_image v v' h₂.symm
    exact ⟨r, s, he, rfl, rfl⟩
  · rintro ⟨u, v, he, rfl, rfl⟩
    refine ⟨⟨.inl u, .inl v, he, rfl, rfl⟩, .inl u, .inl v, ?_, rfl, rfl⟩
    change (G.comap (rootIn Y)).Adj u v
    rwa [← agree]

/-- An edge within the left flag is unchanged by the gluing. -/
theorem combine_adj_left (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) (agree : F.comap (rootIn X) = G.comap (rootIn Y))
    (u v : R ⊕ X) :
    (combineGraphs F G cross).Adj (combineLeft u) (combineLeft v) ↔ F.Adj u v := by
  have left := (SimpleGraph.Embedding.map (combineLeft (Y := Y)) F).map_adj_iff (v := u) (w := v)
  constructor
  · rintro ((h | h) | h)
    · exact left.mp h
    · obtain ⟨u', v', he, hu, hv⟩ := (SimpleGraph.map_adj ..).mp h
      obtain ⟨a, rfl, rfl⟩ := common_image u u' hu.symm
      obtain ⟨b, rfl, rfl⟩ := common_image v v' hv.symm
      change (F.comap (rootIn X)).Adj a b
      rwa [agree]
    · cases u <;> cases v <;> exact h.elim
  · exact fun h => .inl (.inl (left.mpr h))

/-- An edge within the right flag is unchanged by the gluing. -/
theorem combine_adj_right (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) (agree : F.comap (rootIn X) = G.comap (rootIn Y))
    (u v : R ⊕ Y) :
    (combineGraphs F G cross).Adj (combineRight u) (combineRight v) ↔ G.Adj u v := by
  have right := (SimpleGraph.Embedding.map (combineRight (X := X)) G).map_adj_iff (v := u) (w := v)
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨u', v', he, hu, hv⟩ := (SimpleGraph.map_adj ..).mp h
      obtain ⟨a, rfl, rfl⟩ := common_image u' u hu
      obtain ⟨b, rfl, rfl⟩ := common_image v' v hv
      change (G.comap (rootIn Y)).Adj a b
      rwa [← agree]
    · exact right.mp h
    · cases u <;> cases v <;> exact h.elim
  · exact fun h => .inl (.inr (right.mpr h))

/-- An edge between the two unshared sides is precisely a cross edge. -/
theorem combine_adj_cross (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) (x : X) (y : Y) :
    (combineGraphs F G cross).Adj (.inr (.inl x)) (.inr (.inr y)) ↔ cross x y := by
  constructor
  · rintro ((h | h) | h)
    · obtain ⟨_, v, _, _, hv⟩ := (SimpleGraph.map_adj ..).mp h
      cases v <;> cases hv
    · obtain ⟨u, _, _, hu, _⟩ := (SimpleGraph.map_adj ..).mp h
      cases u <;> cases hu
    · exact h
  · exact Or.inr

private theorem cross_disjoint (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) :
    (F.map combineLeft ⊔ G.map combineRight) ⊓ (crossGraph (R := R) cross) = ⊥ := by
  ext a b
  simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
  rintro ⟨h, hc⟩
  rcases h with hl | hr
  · obtain ⟨u, v, _, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp hl
    cases u <;> cases v <;> exact hc
  · obtain ⟨u, v, _, rfl, rfl⟩ := (SimpleGraph.map_adj ..).mp hr
    cases u <;> cases v <;> exact hc

private theorem map_edge_card {U W : Type*} (L : SimpleGraph U) (f : U ↪ W) :
    Nat.card (L.map f).edgeSet = Nat.card L.edgeSet := by
  rw [SimpleGraph.edgeSet_map]
  exact Nat.card_congr (Equiv.Set.imageOfInjOn f.sym2Map L.edgeSet f.sym2Map.injective.injOn).symm

variable [Fintype R] [Fintype X] [Fintype Y]

omit [Fintype R] [Fintype X] [Fintype Y] in
/-- The shared root edges are counted once in the glued graph. -/
theorem combine_edge_count [Finite R] [Finite Y] [Finite X] (F : SimpleGraph (R ⊕ X)) (G :
  SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) (agree : F.comap (rootIn X) = G.comap (rootIn Y)) :
    Nat.card (combineGraphs F G cross).edgeSet + Nat.card (F.comap (rootIn X)).edgeSet =
      Nat.card F.edgeSet + Nat.card G.edgeSet + Nat.card (crossGraph (R := R) cross).edgeSet := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let FL := F.map (combineLeft (Y := Y))
  let GR := G.map (combineRight (X := X))
  let C := crossGraph (R := R) cross
  have hunion := Finset.card_union_add_card_inter FL.edgeFinset GR.edgeFinset
  rw [← SimpleGraph.edgeFinset_sup, ← SimpleGraph.edgeFinset_inf] at hunion
  have hcross := Finset.card_union_add_card_inter (FL ⊔ GR).edgeFinset C.edgeFinset
  rw [← SimpleGraph.edgeFinset_sup, ← SimpleGraph.edgeFinset_inf] at hcross
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hunion hcross
  rw [combine_inter F G agree] at hunion
  rw [cross_disjoint F G cross] at hcross
  rw [map_edge_card, show Nat.card FL.edgeSet = Nat.card F.edgeSet from map_edge_card F _,
    show Nat.card GR.edgeSet = Nat.card G.edgeSet from map_edge_card G _] at hunion
  have hzero : Nat.card (⊥ : SimpleGraph (R ⊕ (X ⊕ Y))).edgeSet = 0 := by
    simp [SimpleGraph.edgeSet_bot]
  rw [hzero, add_zero] at hcross
  change Nat.card ((FL ⊔ GR) ⊔ C).edgeSet + _ = _ + Nat.card C.edgeSet
  omega

omit [Fintype R] [Fintype X] [Fintype Y] in
/-- A gluing of two rooted trees is a tree exactly when their intersection
is a tree and the cross graph is empty. -/
theorem combine_isTree_iff [Nonempty R] [Finite Y] [Finite X] [Finite R] (F : SimpleGraph (R ⊕ X))
    (G : SimpleGraph (R ⊕ Y)) (cross : X → Y → Prop)
    (agree : F.comap (rootIn X) = G.comap (rootIn Y))
    (hF : F.IsTree) (hG : G.IsTree) :
    (combineGraphs F G cross).IsTree ↔
      (F.comap (rootIn X)).IsTree ∧ Nat.card (crossGraph (R := R) cross).edgeSet = 0 := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  let root := F.comap (rootIn X)
  have hforest : root.IsAcyclic :=
    hF.isAcyclic.of_comap (rootIn X)
  have hr := acyclic_card_bound root hforest
  have hb := combine_edge_count F G cross agree
  have hFc : Nat.card F.edgeSet + 1 = Fintype.card R + Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum] using
      (SimpleGraph.isTree_iff_connected_and_card.mp hF).2
  have hGc : Nat.card G.edgeSet + 1 = Fintype.card R + Fintype.card Y := by
    simpa only [Nat.card_eq_fintype_card, Fintype.card_sum] using
      (SimpleGraph.isTree_iff_connected_and_card.mp hG).2
  rw [SimpleGraph.isTree_iff_connected_and_card]
  constructor
  · rintro ⟨_, hc⟩
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum] at hc
    rw [← Nat.card_eq_fintype_card] at hc
    have hroot : Nat.card root.edgeSet + 1 = Fintype.card R := by
      change Nat.card root.edgeSet + 1 ≤ Fintype.card R at hr
      change Nat.card (combineGraphs F G cross).edgeSet + Nat.card root.edgeSet = _ at hb
      omega
    refine ⟨acyclic_isTree_of_card_eq root hforest hroot, ?_⟩
    change Nat.card (combineGraphs F G cross).edgeSet + Nat.card root.edgeSet = _ at hb
    omega
  · rintro ⟨ht, hzero⟩
    refine ⟨combine_connected F G cross hF.connected hG.connected, ?_⟩
    have hroot : Nat.card root.edgeSet + 1 = Fintype.card R := by
      simpa only [Nat.card_eq_fintype_card] using
        (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
    change Nat.card (combineGraphs F G cross).edgeSet + Nat.card root.edgeSet = _ at hb
    simp only [Nat.card_eq_fintype_card, Fintype.card_sum]
    rw [← Nat.card_eq_fintype_card]
    omega

/-- Reindex active-status data along the specified equivalence. -/
def statusEquiv (R X : Type*) : Option (R ⊕ X) ≃ Option R ⊕ X where
  toFun
    | none => .inl none
    | some (.inl r) => .inl (some r)
    | some (.inr x) => .inr x
  invFun
    | .inl none => none
    | .inl (some r) => some (.inl r)
    | .inr x => some (.inr x)
  left_inv := by rintro (_ | (r | x)) <;> rfl
  right_inv := by rintro ((_ | r) | x) <;> rfl

/-- Transfer active-status data to the equivalent numbering. -/
def statusTransport (F : SimpleGraph (R ⊕ X)) (active : R ⊕ X → Bool) :
    SimpleGraph (Option R ⊕ X) :=
  (statusForest F active).comap (statusEquiv R X).symm

omit [Fintype R] [Fintype X] [Fintype Y] in
private theorem statusTransport_tree (F : SimpleGraph (R ⊕ X)) (active : R ⊕ X → Bool) :
    (statusTransport F active).IsTree ↔ (statusForest F active).IsTree :=
  (SimpleGraph.Iso.comap (statusEquiv R X).symm (statusForest F active)).isTree_iff

omit [Fintype R] [Fintype X] [Fintype Y] in
private theorem transport_root (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (r : R → Bool) (x : X → Bool) (y : Y → Bool)
    (agree : F.comap (rootIn X) = G.comap (rootIn Y)) :
    (statusTransport F (Sum.elim r x)).comap (rootIn X) =
      (statusTransport G (Sum.elim r y)).comap (rootIn Y) := by
  ext u v
  cases u <;> cases v
  · rfl
  · rfl
  · rfl
  · rename_i a b
    change (F.Adj (.inl a) (.inl b) ∧ _) ↔ (G.Adj (.inl a) (.inl b) ∧ _)
    exact and_congr_left fun _ => Iff.of_eq (congrArg (fun L : SimpleGraph R => L.Adj a b) agree)

omit [Fintype R] [Fintype X] [Fintype Y] in
private theorem statusTransport_combine
    (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y)) (cross : X → Y → Prop)
    (r : R → Bool) (x : X → Bool) (y : Y → Bool)
    (agree : F.comap (rootIn X) = G.comap (rootIn Y)) :
    statusTransport (combineGraphs F G cross) (Sum.elim r (Sum.elim x y)) =
      combineGraphs (statusTransport F (Sum.elim r x)) (statusTransport G (Sum.elim r y))
        (fun a b => cross a b ∧ ¬ (x a = true ∧ y b = true)) := by
  let F' := statusTransport F (Sum.elim r x)
  let G' := statusTransport G (Sum.elim r y)
  let cross' (a : X) (b : Y) := cross a b ∧ ¬ (x a = true ∧ y b = true)
  let L := statusTransport (combineGraphs F G cross) (Sum.elim r (Sum.elim x y))
  have hroot := transport_root F G r x y agree
  have hleft (u v : Option R ⊕ X) :
      L.Adj (combineLeft u) (combineLeft v) ↔
        (combineGraphs F' G' cross').Adj (combineLeft u) (combineLeft v) := by
    rw [combine_adj_left F' G' cross' hroot]
    rcases u with (_ | a) | b <;> rcases v with (_ | a') | b'
    · rfl
    · rfl
    · rfl
    · rfl
    · exact and_congr_left fun _ => combine_adj_left F G cross agree (.inl a) (.inl a')
    · exact and_congr_left fun _ => combine_adj_left F G cross agree (.inl a) (.inr b')
    · rfl
    · exact and_congr_left fun _ => combine_adj_left F G cross agree (.inr b) (.inl a')
    · exact and_congr_left fun _ => combine_adj_left F G cross agree (.inr b) (.inr b')
  have hright (u v : Option R ⊕ Y) :
      L.Adj (combineRight u) (combineRight v) ↔
        (combineGraphs F' G' cross').Adj (combineRight u) (combineRight v) := by
    rw [combine_adj_right F' G' cross' hroot]
    rcases u with (_ | a) | b <;> rcases v with (_ | a') | b'
    · rfl
    · rfl
    · rfl
    · rfl
    · exact and_congr_left fun _ => combine_adj_right F G cross agree (.inl a) (.inl a')
    · exact and_congr_left fun _ => combine_adj_right F G cross agree (.inl a) (.inr b')
    · rfl
    · exact and_congr_left fun _ => combine_adj_right F G cross agree (.inr b) (.inl a')
    · exact and_congr_left fun _ => combine_adj_right F G cross agree (.inr b) (.inr b')
  have hcross (a : X) (b : Y) : L.Adj (.inr (.inl a)) (.inr (.inr b)) ↔
      (combineGraphs F' G' cross').Adj (.inr (.inl a)) (.inr (.inr b)) := by
    rw [combine_adj_cross F' G' cross']
    exact and_congr_left fun _ => combine_adj_cross F G cross a b
  ext (a | (b | c)) (a' | (b' | c'))
  · exact hleft (.inl a) (.inl a')
  · exact hleft (.inl a) (.inr b')
  · exact hright (.inl a) (.inr c')
  · exact hleft (.inr b) (.inl a')
  · exact hleft (.inr b) (.inr b')
  · exact hcross b c'
  · exact hright (.inr c) (.inl a')
  · exact (L.adj_comm (u := .inr (.inr c)) (v := .inr (.inl b'))).trans
      ((hcross b' c).trans ((combineGraphs F' G' cross').adj_comm
        (u := .inr (.inl b')) (v := .inr (.inr c))))
  · exact hright (.inr c) (.inr c')

omit [Fintype R] [Fintype X] [Fintype Y] in
private theorem transport_induce_root (F : SimpleGraph (R ⊕ X)) (r : R → Bool) (x : X → Bool) :
    (statusTransport F (Sum.elim r x)).comap (rootIn X) = statusForest (F.comap (rootIn X)) r := by
  ext u v
  cases u <;> cases v <;> rfl

omit [Fintype R] [Fintype X] [Fintype Y] in
/-- The inactive part of a glued flag is admissible exactly when the common
type has its own attached forest and no cross edge touches an inactive vertex. -/
theorem glued_status_isTree_iff [Finite R] [Finite Y] [Finite X] (F : SimpleGraph (R ⊕ X)) (G :
  SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) (r : R → Bool) (x : X → Bool) (y : Y → Bool)
    (agree : F.comap (rootIn X) = G.comap (rootIn Y))
    (hF : (statusForest F (Sum.elim r x)).IsTree) (hG : (statusForest G (Sum.elim r y)).IsTree) :
    (statusForest (combineGraphs F G cross) (Sum.elim r (Sum.elim x y))).IsTree ↔
      (statusForest (F.comap (rootIn X)) r).IsTree ∧
        Nat.card (crossGraph (R := Option R)
          (fun a b => cross a b ∧ ¬ (x a = true ∧ y b = true))).edgeSet = 0 := by
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  rw [← statusTransport_tree, statusTransport_combine F G cross r x y agree,
    combine_isTree_iff _ _ _ (transport_root F G r x y agree)
      ((statusTransport_tree F _).mpr hF) ((statusTransport_tree G _).mpr hG),
    transport_induce_root]

/-- The active graph is connected, and the auxiliary graph of edges
touching inactive positions is a tree. -/
def flagAdmissible {U : Type*} (F : SimpleGraph U) (active : U → Bool) : Prop :=
  (F.induce {u | active u = true}).Connected ∧ (statusForest F active).IsTree

omit [Fintype R] in
private theorem statusForest_has_active [Nonempty R] (F : SimpleGraph R) (r : R → Bool)
    (h : (statusForest F r).Connected) : ∃ a, r a = true := by
  obtain ⟨a⟩ := ‹Nonempty R›
  let : Nontrivial (Option R) := ⟨⟨none, some a, by simp⟩⟩
  obtain ⟨(_ | v), hv⟩ := h.preconnected.exists_adj_of_nontrivial none
  · exact hv.elim
  · exact ⟨v, hv⟩

omit [Fintype R] [Fintype X] [Fintype Y] in
private theorem combined_active_connected (F : SimpleGraph (R ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) (r : R → Bool) (x : X → Bool) (y : Y → Bool)
    (agree : F.comap (rootIn X) = G.comap (rootIn Y)) (a : R) (ha : r a = true)
    (hF : (F.induce {u | Sum.elim r x u = true}).Connected)
    (hG : (G.induce {u | Sum.elim r y u = true}).Connected) :
    ((combineGraphs F G cross).induce {u | Sum.elim r (Sum.elim x y) u = true}).Connected := by
  let U : Set (R ⊕ (X ⊕ Y)) := {u | Sum.elim r (Sum.elim x y) u = true}
  let left : F.induce {u | Sum.elim r x u = true} →g (combineGraphs F G cross).induce U :=
    ⟨fun u => ⟨combineLeft u.val, by
      obtain ⟨u, h⟩ := u
      cases u <;> exact h⟩,
      fun {u v} h => (combine_adj_left F G cross agree u.val v.val).mpr h⟩
  let right : G.induce {u | Sum.elim r y u = true} →g (combineGraphs F G cross).induce U :=
    ⟨fun u => ⟨combineRight u.val, by
      obtain ⟨u, h⟩ := u
      cases u <;> exact h⟩,
      fun {u v} h => (combine_adj_right F G cross agree u.val v.val).mpr h⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  use ⟨.inl a, ha⟩
  rintro ⟨u | (u | u), hu⟩
  · exact (hF ⟨.inl a, ha⟩ ⟨.inl u, hu⟩).map left
  · exact (hF ⟨.inl a, ha⟩ ⟨.inr u, hu⟩).map left
  · exact (hG ⟨.inl a, ha⟩ ⟨.inr u, hu⟩).map right

omit [Fintype X] [Fintype Y] in
private theorem cross_card_zero_iff {W : Type*} [Finite Y] [Finite X] [Finite W] (cross : X → Y
  → Prop) :
    Nat.card (crossGraph (R := W) cross).edgeSet = 0 ↔ ∀ x y, ¬ cross x y := by
  classical
  let _ := Fintype.ofFinite W
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have empty (h : ∀ x y, ¬ cross x y) : (crossGraph (R := W) cross) = ⊥ := by
    ext (u | (u | u)) (v | (v | v)) <;> simp [crossGraph, h]
  constructor
  · intro hz x y h
    let e : (crossGraph (R := W) cross).edgeSet :=
      ⟨s(.inr (.inl x), .inr (.inr y)), (crossGraph (R := W) cross).mem_edgeSet.mpr h⟩
    have : Nonempty (crossGraph (R := W) cross).edgeSet := ⟨e⟩
    exact (Nat.card_pos.ne' hz).elim
  · intro h
    simp [empty h, SimpleGraph.edgeSet_bot]

omit [Fintype R] [Fintype X] [Fintype Y] in
/-- For admissible flags over a common nonempty type, the admissible
gluings are obtained by freely inserting active cross edges when the
shared type already has an attached forest. -/
theorem admissible_gluing_iff [Nonempty R] [Finite Y] [Finite X] [Finite R] (F : SimpleGraph (R
  ⊕ X)) (G : SimpleGraph (R ⊕ Y))
    (cross : X → Y → Prop) (r : R → Bool) (x : X → Bool) (y : Y → Bool)
    (agree : F.comap (rootIn X) = G.comap (rootIn Y))
    (hF : flagAdmissible F (Sum.elim r x)) (hG : flagAdmissible G (Sum.elim r y)) :
    flagAdmissible (combineGraphs F G cross) (Sum.elim r (Sum.elim x y)) ↔
      (statusForest (F.comap (rootIn X)) r).IsTree ∧
        (∀ a b, cross a b → x a = true ∧ y b = true) := by
  classical
  let _ := Fintype.ofFinite R
  let _ := Fintype.ofFinite X
  let _ := Fintype.ofFinite Y
  have hg := glued_status_isTree_iff F G cross r x y agree hF.2 hG.2
  rw [cross_card_zero_iff] at hg
  constructor
  · intro h
    obtain ⟨hroot, hall⟩ := hg.mp h.2
    exact ⟨hroot, fun a b hc => by by_contra hbad; exact hall a b ⟨hc, hbad⟩⟩
  · rintro ⟨hroot, hall⟩
    obtain ⟨a, ha⟩ := statusForest_has_active _ _ hroot.connected
    exact ⟨combined_active_connected F G cross r x y agree a ha hF.1 hG.1,
      hg.mpr ⟨hroot, fun a b ⟨hc, hbad⟩ => hbad (hall a b hc)⟩⟩

end TreeGluing

end EN.Certificate
