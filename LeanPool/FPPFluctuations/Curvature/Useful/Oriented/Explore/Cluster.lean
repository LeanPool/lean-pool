/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Useful.Oriented.Basic.Walks
public import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Percolation.Exploration

/-!
# Locality of an oriented cluster inside a finite set

The last exit of a walk from the cluster uses a forward edge leaving the finite
set. The cluster event itself reads only edges inside the set touching the cluster.

Ported from FPPVariance@95ee324: CurvatureVariance/Infra/Percolation/Exploration.lean
-/

public section

open MeasureTheory ProbabilityTheory unitInterval
open scoped ENNReal
open CurvatureVariance CurvatureVariance.Infra.Percolation

namespace FPPCurvature.Oriented

/-- An oriented walk begins with a positive coordinate step and has an oriented tail. -/
theorem oriented_walk_cons_iff {x y z : Vertex 1} {h : (latticeGraph 1).Adj x y}
    {q : (latticeGraph 1).Walk y z} :
    IsOrientedWalk (.cons h q) ↔ IsOrientedStep x y ∧ IsOrientedWalk q := by
  simp only [IsOrientedWalk, SimpleGraph.Walk.darts_cons, List.forall_mem_cons]

theorem OrientedConnected.refl (ω : Edge 1 → Bool) (A : Set (Sym2 (Vertex 1))) (x : Vertex 1) :
    OrientedConnected ω A x x :=
  ⟨.nil, fun _ hd => False.elim (List.not_mem_nil hd), isOpenIn_nil⟩

theorem OrientedConnected.of_step {ω : Edge 1 → Bool} {A : Set (Sym2 (Vertex 1))}
    {x y : Vertex 1} (h : IsOrientedStep x y) (he : s(x, y) ∈ A)
    (ho : ω ⟨s(x, y), isOrientedStep_adj h⟩ = true) : OrientedConnected ω A x y :=
  ⟨.cons (isOrientedStep_adj h) .nil,
    oriented_walk_cons_iff.2 ⟨h, fun _ hd => False.elim (List.not_mem_nil hd)⟩,
    isOpenIn_cons.2 ⟨⟨he, ho⟩, isOpenIn_nil⟩⟩

theorem OrientedConnected.trans {ω : Edge 1 → Bool} {A : Set (Sym2 (Vertex 1))}
    {x y z : Vertex 1} (hxy : OrientedConnected ω A x y) (hyz : OrientedConnected ω A y z) :
    OrientedConnected ω A x z := by
  obtain ⟨p, hp, hpo⟩ := hxy
  obtain ⟨q, hq, hqo⟩ := hyz
  refine ⟨p.append q, ?_, isOpenIn_append.2 ⟨hpo, hqo⟩⟩
  intro d hd
  rw [SimpleGraph.Walk.darts_append, List.mem_append] at hd
  exact hd.elim (hp d) (hq d)

theorem OrientedConnected.mono_edges {ω : Edge 1 → Bool} {A B : Set (Sym2 (Vertex 1))}
    {x y : Vertex 1} (h : OrientedConnected ω A x y) (hAB : A ⊆ B) :
    OrientedConnected ω B x y := by
  obtain ⟨q, hq, hqo⟩ := h
  exact ⟨q, hq, hqo.mono_edges hAB⟩

/-- Oriented connectivity is a countable union of open-walk events. -/
theorem measurableSet_orientedConnected_in (A : Set (Sym2 (Vertex 1))) (x y : Vertex 1) :
    MeasurableSet {ω : Edge 1 → Bool | OrientedConnected ω A x y} := by
  have h : {ω : Edge 1 → Bool | OrientedConnected ω A x y} =
      ⋃ q : {q : (latticeGraph 1).Walk x y // IsOrientedWalk q},
        {ω | IsOpenIn ω A q.val} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop, OrientedConnected]
  rw [h]
  exact MeasurableSet.iUnion fun q => measurableSet_isOpenIn _ q.val

theorem measurableSet_exists_orientedConnected (A : Set (Sym2 (Vertex 1))) (x : Vertex 1)
    (W : Set (Vertex 1)) :
    MeasurableSet {ω : Edge 1 → Bool | ∃ w ∈ W, OrientedConnected ω A x w} := by
  have h : {ω : Edge 1 → Bool | ∃ w ∈ W, OrientedConnected ω A x w} =
      ⋃ w : W, {ω | OrientedConnected ω A x w.val} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Subtype.exists, exists_prop]
  rw [h]
  exact MeasurableSet.iUnion fun w : W => measurableSet_orientedConnected_in A x w.val

theorem dependsOn_orientedConnected (A : Set (Sym2 (Vertex 1))) (x y : Vertex 1) :
    DependsOn (· ∈ {ω : Edge 1 → Bool | OrientedConnected ω A x y}) {e : Edge 1 | e.val ∈ A} := by
  intro ω ω' h
  exact propext ⟨fun ⟨q, hq, ho⟩ => ⟨q, hq, ho.congr h⟩,
    fun ⟨q, hq, ho⟩ => ⟨q, hq, ho.congr fun e he => (h e he).symm⟩⟩

theorem dependsOn_exists_orientedConnected (A : Set (Sym2 (Vertex 1))) (x : Vertex 1)
    (W : Set (Vertex 1)) :
    DependsOn (· ∈ {ω : Edge 1 → Bool | ∃ w ∈ W, OrientedConnected ω A x w})
      {e : Edge 1 | e.val ∈ A} := by
  intro ω ω' h
  exact propext ⟨fun ⟨w, hw, hc⟩ => ⟨w, hw, (iff_of_eq (dependsOn_orientedConnected A x w h)).1 hc⟩,
    fun ⟨w, hw, hc⟩ => ⟨w, hw, (iff_of_eq (dependsOn_orientedConnected A x w h)).2 hc⟩⟩

/-! ## The cluster inside a finite set -/

/-- The vertices of `S` joined to `v` by an open oriented walk inside `S`. -/
@[expose] noncomputable def orientedClusterIn (ω : Edge 1 → Bool) (S : Finset (Vertex 1))
    (v : Vertex 1) : Finset (Vertex 1) := by
  classical
  exact S.filter fun z => OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v z

theorem mem_orientedClusterIn {ω : Edge 1 → Bool} {S : Finset (Vertex 1)} {v z : Vertex 1} :
    z ∈ orientedClusterIn ω S v ↔ z ∈ S ∧ OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v
      z := by
  classical
  simp [orientedClusterIn]

theorem orientedClusterIn_subset (ω : Edge 1 → Bool) (S : Finset (Vertex 1)) (v : Vertex 1) :
    orientedClusterIn ω S v ⊆ S :=
  fun _ hz => (mem_orientedClusterIn.1 hz).1

/-- The cluster inside `S` is closed under open edges inside `S`. -/
theorem mem_orientedClusterIn_of_step {ω : Edge 1 → Bool} {S : Finset (Vertex 1)} {v a b : Vertex 1}
    (ha : a ∈ orientedClusterIn ω S v) (h : IsOrientedStep a b) (hb : b ∈ S) (hω : ω ⟨s(a, b),
      isOrientedStep_adj h⟩ = true) :
    b ∈ orientedClusterIn ω S v := by
  rw [mem_orientedClusterIn] at ha ⊢
  exact ⟨hb, ha.2.trans (OrientedConnected.of_step h (mk_mem_edgesWithin.2 ⟨ha.1, hb⟩) hω)⟩

/-! ### The walk decomposition -/

/-- A walk whose vertices all lie in `T` uses only edges with both endpoints in `T`. -/
theorem oriented_isOpenIn_edgesWithin_of_support {ω : Edge 1 → Bool} {A : Set (Sym2 (Vertex 1))} {T
  : Set (Vertex 1)}
    {a b : Vertex 1} {p : (latticeGraph 1).Walk a b} (hp : IsOpenIn ω A p) (hT : ∀ z ∈ p.support,
      z ∈ T) :
    IsOpenIn ω (edgesWithin T) p := by
  intro d hd
  refine ⟨?_, (hp d hd).2⟩
  rw [SimpleGraph.Dart.edge, mk_mem_edgesWithin]
  exact ⟨hT _ (p.dart_fst_mem_support_of_mem_darts hd),
    hT _ (p.dart_snd_mem_support_of_mem_darts hd)⟩

/-- **The last exit from the cluster.** An open walk ending outside `𝒞` either avoids `𝒞` or
leaves it through an open edge `{x, y}` with `x ∈ 𝒞`, `y ∉ S`, after which it avoids `𝒞`. -/
theorem oriented_avoids_or_exits {ω : Edge 1 → Bool} {S : Finset (Vertex 1)} {v : Vertex 1} :
    ∀ {a w : Vertex 1} (p : (latticeGraph 1).Walk a w), IsOrientedWalk p → IsOpenIn ω Set.univ p → w
    ∉ orientedClusterIn ω S v →
      (∀ z ∈ p.support, z ∉ orientedClusterIn ω S v) ∨
      ∃ x y, x ∈ orientedClusterIn ω S v ∧ IsOrientedStep x y ∧ y ∉ S ∧ IsOpenEdge (latticeGraph 1)
      ω s(x, y) ∧
        OrientedConnected ω (edgesWithin (↑(orientedClusterIn ω S v) : Set (Vertex 1))ᶜ) y w
  | _, _, .nil, _, _, hw => .inl fun z hz => by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ hw
  | a, _, .cons (v := b) h q, ho, hp, hw => by
      obtain ⟨hs, ht⟩ := oriented_walk_cons_iff.1 ho
      rw [isOpenIn_cons] at hp
      rcases oriented_avoids_or_exits q ht hp.2 hw with hq | hq
      · by_cases ha : a ∈ orientedClusterIn ω S v
        · right
          have hb : b ∉ orientedClusterIn ω S v := hq b q.start_mem_support
          have hbS : b ∉ S := fun hbS => hb (mem_orientedClusterIn_of_step ha hs hbS hp.1.2)
          exact ⟨a, b, ha, hs, hbS, ⟨h, hp.1.2⟩, q, ht,
            oriented_isOpenIn_edgesWithin_of_support hp.2 hq⟩
        · left
          intro z hz
          rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz
          · exact ha
          · exact hq z hz
      · exact .inr hq

/-! ### Locality of the cluster event -/

/-- Along an open walk inside `S` starting in a set `T ⊆ S` closed under the open edges of `ω`
inside `S`, the walk stays in `T`, and is open in every `ω'` that agrees with `ω` on the edges
inside `S` touching `T`. -/
theorem oriented_walk_stays {ω ω' : Edge 1 → Bool} {S : Finset (Vertex 1)} {T : Set (Vertex 1)}
    (hT : ∀ a b (h : IsOrientedStep a b), a ∈ T → b ∈ S → ω ⟨s(a, b), isOrientedStep_adj h⟩ = true →
    b ∈ T)
    (hagree : ∀ e : Edge 1, e.val ∈ edgesWithin (S : Set (Vertex 1)) → (∃ z ∈ e.val, z ∈ T) → ω e =
        ω'
    e) :
    ∀ {a b : Vertex 1} (p : (latticeGraph 1).Walk a b), IsOrientedWalk p → IsOpenIn ω (edgesWithin
    (S : Set (Vertex 1))) p → a ∈ T →
      b ∈ T ∧ IsOpenIn ω' (edgesWithin (S : Set (Vertex 1))) p
  | _, _, .nil, _, _, ha => ⟨ha, isOpenIn_nil⟩
  | a, _, .cons (v := c) h q, ho, hp, ha => by
      obtain ⟨hs, ht⟩ := oriented_walk_cons_iff.1 ho
      rw [isOpenIn_cons] at hp
      have hcS : c ∈ S := (mk_mem_edgesWithin.1 hp.1.1).2
      have hc : c ∈ T := hT a c hs ha hcS hp.1.2
      obtain ⟨hb, hq⟩ := oriented_walk_stays hT hagree q ht hp.2 hc
      refine ⟨hb, isOpenIn_cons.2 ⟨⟨hp.1.1, ?_⟩, hq⟩⟩
      rw [← hagree ⟨s(a, c), h⟩ hp.1.1 ⟨a, Sym2.mem_mk_left a c, ha⟩]
      exact hp.1.2

/-- The cluster inside `S` is determined by the edges inside `S` that touch it. -/
theorem orientedClusterIn_eq_of_agree {ω ω' : Edge 1 → Bool} {S : Finset (Vertex 1)} {v : Vertex 1}
(hv : v ∈ S)
    {A : Finset (Vertex 1)} (hA : orientedClusterIn ω S v = A)
    (hagree : ∀ e : Edge 1, e.val ∈ edgesWithin (S : Set (Vertex 1)) → (∃ z ∈ e.val, z ∈ A) →
      ω e = ω' e) :
    orientedClusterIn ω' S v = A := by
  have hclosed : ∀ a b (h : IsOrientedStep a b), a ∈ (A : Set (Vertex 1)) → b ∈ S → ω ⟨s(a, b),
  isOrientedStep_adj h⟩ = true →
      b ∈ (A : Set (Vertex 1)) := by
    intro a b h ha hb hω
    rw [Finset.mem_coe, ← hA] at ha ⊢
    exact mem_orientedClusterIn_of_step ha h hb hω
  have hvA : v ∈ A := hA ▸ mem_orientedClusterIn.2 ⟨hv, OrientedConnected.refl _ _ _⟩
  ext z
  constructor
  · intro hz
    obtain ⟨-, q, ho, hq⟩ := mem_orientedClusterIn.1 hz
    -- walk in `ω'` from `v ∈ A`; `A` is closed for `ω'` on the agreeing edges
    have hclosed' : ∀ a b (h : IsOrientedStep a b), a ∈ (A : Set (Vertex 1)) → b ∈ S →
        ω' ⟨s(a, b), isOrientedStep_adj h⟩ = true → b ∈ (A : Set (Vertex 1)) := by
      intro a b h ha hb hω
      refine hclosed a b h ha hb ?_
      rw [hagree ⟨s(a, b), isOrientedStep_adj h⟩ (mk_mem_edgesWithin.2 ⟨?_, hb⟩) ⟨a,
      Sym2.mem_mk_left a b, ha⟩]
      · exact hω
      · rw [Finset.mem_coe, ← hA] at ha; exact (mem_orientedClusterIn.1 ha).1
    exact (oriented_walk_stays (ω := ω') (ω' := ω) hclosed'
      (fun e he hz => (hagree e he hz).symm) q ho hq hvA).1
  · intro hz
    have hz' := hz
    rw [← hA, mem_orientedClusterIn] at hz'
    obtain ⟨hzS, q, ho, hq⟩ := hz'
    exact mem_orientedClusterIn.2 ⟨hzS, q, ho, (oriented_walk_stays hclosed hagree q ho hq hvA).2⟩

/-- The edges determining the event `{𝒞 = A}`: the edges inside `S` touching `A`. -/
@[expose] def orientedClusterEdges (S A : Finset (Vertex 1)) : Set (Sym2 (Vertex 1)) :=
  {e | e ∈ edgesWithin (S : Set (Vertex 1)) ∧ ∃ z ∈ e, z ∈ A}

theorem dependsOn_orientedClusterIn_eq {S : Finset (Vertex 1)} {v : Vertex 1} (hv : v ∈ S) (A :
Finset (Vertex 1)) :
    DependsOn (· ∈ {ω : Edge 1 → Bool | orientedClusterIn ω S v = A})
      {e : Edge 1 | e.val ∈ orientedClusterEdges S A} := by
  intro ω ω' h
  simp only [Set.mem_ofPred_eq]
  exact propext ⟨fun hA => orientedClusterIn_eq_of_agree hv hA fun e he hz => h e ⟨he, hz⟩,
    fun hA => orientedClusterIn_eq_of_agree hv hA fun e he hz => (h e ⟨he, hz⟩).symm⟩


theorem measurableSet_orientedClusterIn_eq (S : Finset (Vertex 1)) (v : Vertex 1) (A : Finset
(Vertex 1)) :
    MeasurableSet {ω : Edge 1 → Bool | orientedClusterIn ω S v = A} := by
  have : {ω : Edge 1 → Bool | orientedClusterIn ω S v = A} =
      {_ω | A ⊆ S} ∩ ⋂ z ∈ (S : Set (Vertex 1)),
        {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v z ↔ z ∈ A} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_coe]
    constructor
    · rintro rfl
      exact ⟨fun z hz => (mem_orientedClusterIn.1 hz).1,
        fun z hz => ⟨fun h => mem_orientedClusterIn.2 ⟨hz, h⟩, fun h => (mem_orientedClusterIn.1
        h).2⟩⟩
    · rintro ⟨hAS, h⟩
      ext z
      rw [mem_orientedClusterIn]
      exact ⟨fun hz => (h z hz.1).1 hz.2, fun hz => ⟨hAS hz, (h z (hAS hz)).2 hz⟩⟩
  rw [this]
  refine MeasurableSet.inter ?_ (MeasurableSet.biInter (Set.to_countable _) fun z _ => ?_)
  · by_cases hAS : A ⊆ S <;> simp [hAS]
  · by_cases hz : z ∈ A
    · have : {ω : Edge 1 → Bool | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v z ↔ z ∈
    A} =
          {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v z} := by
        ext ω; simp [hz]
      rw [this]; exact measurableSet_orientedConnected_in _ v z
    · have : {ω : Edge 1 → Bool | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v z ↔ z ∈
    A} =
          {ω | OrientedConnected ω (edgesWithin (S : Set (Vertex 1))) v z}ᶜ := by
        ext ω; simp [hz]
      rw [this]; exact (measurableSet_orientedConnected_in _ v z).compl

end FPPCurvature.Oriented

end
