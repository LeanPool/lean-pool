/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.WhitneyBoundarySplit

/-!
# Disjoint unions and partition recomposition for Whitney 2-isomorphism

Disjoint unions of networks, compatibility with Whitney transformations,
and recomposition of incident subnetworks along edge partitions.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux

section WhitneyDisjointUnion

variable {V W E F : Type*}

/-- Disjoint union of Whitney networks, using sum types for vertices and edges. -/
def whitneyDisjointUnion (G : Network V E) (H : Network W F) :
    Network (V ⊕ W) (E ⊕ F) where
  tail := Sum.elim (fun e => Sum.inl (G.tail e))
    (fun f => Sum.inr (H.tail f))
  head := Sum.elim (fun e => Sum.inl (G.head e))
    (fun f => Sum.inr (H.head f))

@[simp] theorem whitneyDisjointUnion_tail_inl
    (G : Network V E) (H : Network W F) (e : E) :
    (whitneyDisjointUnion G H).tail (Sum.inl e) = Sum.inl (G.tail e) := rfl

@[simp] theorem whitneyDisjointUnion_head_inl
    (G : Network V E) (H : Network W F) (e : E) :
    (whitneyDisjointUnion G H).head (Sum.inl e) = Sum.inl (G.head e) := rfl

@[simp] theorem whitneyDisjointUnion_tail_inr
    (G : Network V E) (H : Network W F) (f : F) :
    (whitneyDisjointUnion G H).tail (Sum.inr f) = Sum.inr (H.tail f) := rfl

@[simp] theorem whitneyDisjointUnion_head_inr
    (G : Network V E) (H : Network W F) (f : F) :
    (whitneyDisjointUnion G H).head (Sum.inr f) = Sum.inr (H.head f) := rfl

end WhitneyDisjointUnion

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointAdjacency

variable {V W E F : Type*}

theorem whitneyDisjointUnion_adj_inl_iff
    (G : Network V E) (H : Network W F) (a b : V) :
    (whitneyDisjointUnion G H).Adj (Sum.inl a) (Sum.inl b) ↔ G.Adj a b := by
  constructor
  · rintro (⟨e, he, hf⟩ | ⟨e, he, hf⟩)
    · cases e with
      | inl x =>
        exact Or.inl ⟨x, Sum.inl.inj he, Sum.inl.inj hf⟩
      | inr x => simp at he
    · cases e with
      | inl x =>
        exact Or.inr ⟨x, Sum.inl.inj he, Sum.inl.inj hf⟩
      | inr x => simp at he
  · rintro (⟨e, he, hf⟩ | ⟨e, he, hf⟩)
    · exact Or.inl ⟨Sum.inl e, congrArg Sum.inl he, congrArg Sum.inl hf⟩
    · exact Or.inr ⟨Sum.inl e, congrArg Sum.inl he, congrArg Sum.inl hf⟩

theorem whitneyDisjointUnion_adj_inr_iff
    (G : Network V E) (H : Network W F) (a b : W) :
    (whitneyDisjointUnion G H).Adj (Sum.inr a) (Sum.inr b) ↔ H.Adj a b := by
  constructor
  · rintro (⟨e, he, hf⟩ | ⟨e, he, hf⟩)
    · cases e with
      | inl x => simp at he
      | inr x =>
        exact Or.inl ⟨x, Sum.inr.inj he, Sum.inr.inj hf⟩
    · cases e with
      | inl x => simp at he
      | inr x =>
        exact Or.inr ⟨x, Sum.inr.inj he, Sum.inr.inj hf⟩
  · rintro (⟨e, he, hf⟩ | ⟨e, he, hf⟩)
    · exact Or.inl ⟨Sum.inr e, congrArg Sum.inr he, congrArg Sum.inr hf⟩
    · exact Or.inr ⟨Sum.inr e, congrArg Sum.inr he, congrArg Sum.inr hf⟩

theorem whitneyDisjointUnion_not_adj_inl_inr
    (G : Network V E) (H : Network W F) (a : V) (b : W) :
    ¬ (whitneyDisjointUnion G H).Adj (Sum.inl a) (Sum.inr b) := by
  rintro (⟨e, he, hf⟩ | ⟨e, he, hf⟩) <;>
    cases e <;> simp_all

end WhitneyDisjointAdjacency

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointReachability

variable {V W E F : Type*}

theorem whitneyDisjointUnion_reaches_inl_confined
    (G : Network V E) (H : Network W F) (a : V)
    (z : V ⊕ W)
    (h : (whitneyDisjointUnion G H).Reaches (Sum.inl a) z) :
    ∃ b : V, z = Sum.inl b ∧ G.Reaches a b := by
  induction h with
  | refl =>
    exact ⟨a, rfl, Relation.ReflTransGen.refl⟩
  | @tail x y hxy hstep ih =>
    obtain ⟨b, hb, hab⟩ := ih
    subst x
    cases y with
    | inl c =>
      exact ⟨c, rfl, Relation.ReflTransGen.tail hab
        ((whitneyDisjointUnion_adj_inl_iff G H b c).mp hstep)⟩
    | inr c =>
      exact False.elim (whitneyDisjointUnion_not_adj_inl_inr G H b c hstep)

end WhitneyDisjointReachability

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointReachabilityEquivalence

variable {V W E F : Type*}

theorem whitneyDisjointUnion_reaches_inl_iff
    (G : Network V E) (H : Network W F) (a b : V) :
    (whitneyDisjointUnion G H).Reaches (Sum.inl a) (Sum.inl b) ↔
      G.Reaches a b := by
  constructor
  · intro h
    obtain ⟨c, hc, hac⟩ :=
      whitneyDisjointUnion_reaches_inl_confined G H a (Sum.inl b) h
    have heq : b = c := Sum.inl.inj hc
    subst c
    exact hac
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail x y hxy hstep ih =>
      exact Relation.ReflTransGen.tail ih
        ((whitneyDisjointUnion_adj_inl_iff G H x y).mpr hstep)

theorem whitneyDisjointUnion_not_reaches_inl_inr
    (G : Network V E) (H : Network W F) (a : V) (b : W) :
    ¬ (whitneyDisjointUnion G H).Reaches (Sum.inl a) (Sum.inr b) := by
  intro h
  obtain ⟨c, hc, _⟩ :=
    whitneyDisjointUnion_reaches_inl_confined G H a (Sum.inr b) h
  cases hc

end WhitneyDisjointReachabilityEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointReindex

variable {U V W E F : Type*}

theorem whitneyDisjointUnion_reindexVertices
    (G : Network V E) (H : Network W F) (p : U ≃ V) :
    whitneyDisjointUnion (G.reindexVertices p) H =
      (whitneyDisjointUnion G H).reindexVertices
        (Equiv.sumCongr p (Equiv.refl W)) := by
  unfold whitneyDisjointUnion Network.reindexVertices
  congr 1 <;> funext e <;> cases e <;> rfl

end WhitneyDisjointReindex

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointReorient

variable {V W E F : Type*}

theorem whitneyDisjointUnion_reorient
    (G : Network V E) (H : Network W F) (m : E → Bool) :
    whitneyDisjointUnion (G.reorient m) H =
      (whitneyDisjointUnion G H).reorient
        (Sum.elim m (fun _ => false)) := by
  unfold whitneyDisjointUnion Network.reorient
  congr 1 <;> funext e
  all_goals
    cases e with
    | inl x => cases hm : m x <;> simp [hm]
    | inr x => rfl

end WhitneyDisjointReorient

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointIsolated

variable {V W E F : Type*}

theorem whitneyDisjointUnion_isolated_inl_iff
    (G : Network V E) (H : Network W F) (a : V) :
    whitneyIsolated (whitneyDisjointUnion G H) (Sum.inl a) ↔
      whitneyIsolated G a := by
  constructor
  · intro h e
    simpa using h (Sum.inl e)
  · intro h e
    cases e with
    | inl e => simpa using h e
    | inr e => simp

theorem whitneyDisjointUnion_isolated_inr_iff
    (G : Network V E) (H : Network W F) (b : W) :
    whitneyIsolated (whitneyDisjointUnion G H) (Sum.inr b) ↔
      whitneyIsolated H b := by
  constructor
  · intro h e
    simpa using h (Sum.inr e)
  · intro h e
    cases e with
    | inl e => simp
    | inr e => simpa using h e

end WhitneyDisjointIsolated

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointNonisolatedEquiv

variable {V W E F : Type*}

/-- The nonisolated vertices of a disjoint union form the sum of the nonisolated vertex sets. -/
def whitneyDisjointUnionNonisolatedEquiv
    (G : Network V E) (H : Network W F) :
    ({a : V // ¬ whitneyIsolated G a} ⊕
      {b : W // ¬ whitneyIsolated H b}) ≃
      {z : V ⊕ W // ¬ whitneyIsolated (whitneyDisjointUnion G H) z} where
  toFun := fun z => match z with
    | Sum.inl a => ⟨Sum.inl a.val, fun h =>
        a.property ((whitneyDisjointUnion_isolated_inl_iff G H a.val).mp h)⟩
    | Sum.inr b => ⟨Sum.inr b.val, fun h =>
        b.property ((whitneyDisjointUnion_isolated_inr_iff G H b.val).mp h)⟩
  invFun := fun z => match z with
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, fun ha =>
        h ((whitneyDisjointUnion_isolated_inl_iff G H a).mpr ha)⟩
    | ⟨Sum.inr b, h⟩ => Sum.inr ⟨b, fun hb =>
        h ((whitneyDisjointUnion_isolated_inr_iff G H b).mpr hb)⟩
  left_inv := by
    intro z
    cases z <;> rfl
  right_inv := by
    rintro ⟨z, hz⟩
    cases z <;> rfl

end WhitneyDisjointNonisolatedEquiv

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointRemoval

variable {V W E F : Type*}

theorem whitneyDisjointUnion_removeIsolated
    (G : Network V E) (H : Network W F) :
    whitneyDisjointUnion (whitneyRemoveIsolated G) (whitneyRemoveIsolated H) =
      (whitneyRemoveIsolated (whitneyDisjointUnion G H)).reindexVertices
        (whitneyDisjointUnionNonisolatedEquiv G H) := by
  unfold whitneyDisjointUnion whitneyRemoveIsolated Network.reindexVertices
  congr 1 <;> funext e <;> cases e <;> rfl

end WhitneyDisjointRemoval

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyRemovalIdempotence

variable {V E : Type*}

theorem whitneyRemoveIsolated_not_isolated
    (G : Network V E) (v : {a : V // ¬ whitneyIsolated G a}) :
    ¬ whitneyIsolated (whitneyRemoveIsolated G) v := by
  intro h
  apply v.property
  intro e
  constructor
  · intro he
    exact (h e).1 (Subtype.ext he)
  · intro he
    exact (h e).2 (Subtype.ext he)

/-- Removing isolated vertices a second time gives a canonically equivalent vertex set. -/
noncomputable def whitneyRemoveIsolatedIdempotentEquiv
    (G : Network V E) :
    {v : V // ¬ whitneyIsolated G v} ≃
      {v : {a : V // ¬ whitneyIsolated G a} //
        ¬ whitneyIsolated (whitneyRemoveIsolated G) v} where
  toFun v := ⟨v, whitneyRemoveIsolated_not_isolated G v⟩
  invFun v := v.val
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

end WhitneyRemovalIdempotence

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyRemovalIdempotentNetwork

variable {V E : Type*}

theorem whitneyRemoveIsolated_idempotent
    (G : Network V E) :
    whitneyRemoveIsolated G =
      (whitneyRemoveIsolated (whitneyRemoveIsolated G)).reindexVertices
        (whitneyRemoveIsolatedIdempotentEquiv G) := by
  rfl

end WhitneyRemovalIdempotentNetwork

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointRemovalLift

variable {V W E F : Type*} [Fintype V] [Fintype W]

theorem whitneyDisjointUnion_removeIsolated_left
    (G : Network V E) (H : Network W F) :
    WhitneyTwoIsomorphic (whitneyDisjointUnion G H)
      (whitneyDisjointUnion (whitneyRemoveIsolated G) H)
      (Equiv.refl (E ⊕ F)) := by
  classical
  let A := whitneyDisjointUnion G H
  let B := whitneyDisjointUnion (whitneyRemoveIsolated G) H
  let C := whitneyDisjointUnion (whitneyRemoveIsolated G) (whitneyRemoveIsolated H)
  have hA : WhitneyEquivalent.{0, _, 0} (E ⊕ F)
      (whitneyPack (whitneyVertexRepresentative.{0} A))
      (whitneyPack (whitneyVertexRepresentative.{0} C)) := by
    apply Relation.EqvGen.trans _ (whitneyPack (whitneyVertexRepresentative.{0}
        (whitneyRemoveIsolated A))) _
    · exact whitneyEquivalent_representativeRemoveIsolated A
    · exact Relation.EqvGen.symm _ _ (by
        dsimp [C, A]
        rw [whitneyDisjointUnion_removeIsolated]
        exact Relation.EqvGen.symm _ _ (whitneyEquivalent_representativeRelabelling _ _))
  have hB : WhitneyEquivalent.{0, _, 0} (E ⊕ F)
      (whitneyPack (whitneyVertexRepresentative.{0} B))
      (whitneyPack (whitneyVertexRepresentative.{0} C)) := by
    apply Relation.EqvGen.trans _ (whitneyPack (whitneyVertexRepresentative.{0}
        (whitneyRemoveIsolated B))) _
    · exact whitneyEquivalent_representativeRemoveIsolated B
    · have h₁ := whitneyDisjointUnion_removeIsolated (whitneyRemoveIsolated G) H
      have h₂ := whitneyDisjointUnion_reindexVertices
        (whitneyRemoveIsolated (whitneyRemoveIsolated G))
        (whitneyRemoveIsolated H) (whitneyRemoveIsolatedIdempotentEquiv G)
      rw [← whitneyRemoveIsolated_idempotent G] at h₂
      apply Relation.EqvGen.trans _
        (whitneyPack (whitneyVertexRepresentative.{0}
          (whitneyDisjointUnion (whitneyRemoveIsolated (whitneyRemoveIsolated G))
              (whitneyRemoveIsolated H)))) _
      · rw [h₁]
        exact whitneyEquivalent_representativeRelabelling _ _
      · dsimp [C]
        rw [h₂]
        exact whitneyEquivalent_representativeRelabelling _ _
  unfold WhitneyTwoIsomorphic
  simpa only [A, B, whitneyReindex_refl] using
    (Relation.EqvGen.trans _ _ _ hA (Relation.EqvGen.symm _ _ hB))

end WhitneyDisjointRemovalLift

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointIdentifyEquiv

variable {V W : Type*}

/-- Deleting a vertex in the left summand agrees with forming the sum after deleting it. -/
def whitneyDisjointUnionIdentifyEquiv (b : V) :
    ({v : V // v ≠ b} ⊕ W) ≃
      {z : V ⊕ W // z ≠ Sum.inl b} where
  toFun := fun z => match z with
    | Sum.inl v => ⟨Sum.inl v.val, fun h => v.property (Sum.inl.inj h)⟩
    | Sum.inr w => ⟨Sum.inr w, by simp⟩
  invFun := fun z => match z with
    | ⟨Sum.inl v, h⟩ => Sum.inl ⟨v, fun hv => h (congrArg Sum.inl hv)⟩
    | ⟨Sum.inr w, _⟩ => Sum.inr w
  left_inv := by
    intro z
    cases z <;> rfl
  right_inv := by
    rintro ⟨z, hz⟩
    cases z <;> rfl

end WhitneyDisjointIdentifyEquiv

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointIdentifyNetwork

variable {V W E F : Type*} [DecidableEq V] [DecidableEq W]

theorem whitneyDisjointUnion_identify
    (G : Network V E) (H : Network W F)
    (a b : V) (hne : a ≠ b) :
    whitneyDisjointUnion (whitneyIdentify G a b hne) H =
      (whitneyIdentify (whitneyDisjointUnion G H)
        (Sum.inl a) (Sum.inl b) (fun h => hne (Sum.inl.inj h))).reindexVertices
          (whitneyDisjointUnionIdentifyEquiv (W := W) b) := by
  unfold whitneyDisjointUnion whitneyIdentify Network.reindexVertices
  congr 1 <;> funext e <;> cases e with
  | inl x =>
    unfold whitneyIdentifyVertex
    by_cases ht : G.tail x = b <;> by_cases hh : G.head x = b <;> simp [ht, hh,
        whitneyDisjointUnionIdentifyEquiv]
  | inr x =>
    simp [whitneyIdentifyVertex, whitneyDisjointUnionIdentifyEquiv]

end WhitneyDisjointIdentifyNetwork

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointIdentifyLift

variable {V W E F : Type*} [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W]

omit [DecidableEq W] in
theorem whitneyDisjointUnion_identify_left
    (G : Network V E) (H : Network W F)
    (a b : V) (hne : a ≠ b) (hc : ¬ G.Reaches a b) :
    WhitneyTwoIsomorphic (whitneyDisjointUnion G H)
      (whitneyDisjointUnion (whitneyIdentify G a b hne) H)
      (Equiv.refl (E ⊕ F)) := by
  classical
  have hn : (Sum.inl a : V ⊕ W) ≠ Sum.inl b :=
    fun h => hne (Sum.inl.inj h)
  have hr : ¬ (whitneyDisjointUnion G H).Reaches (Sum.inl a) (Sum.inl b) :=
    fun h => hc ((whitneyDisjointUnion_reaches_inl_iff G H a b).mp h)
  unfold WhitneyTwoIsomorphic
  rw [whitneyReindex_refl, whitneyDisjointUnion_identify]
  exact Relation.EqvGen.trans _ _ _
    (whitneyEquivalent_representativeIdentify (whitneyDisjointUnion G H)
      (Sum.inl a) (Sum.inl b) hn hr)
    (whitneyEquivalent_representativeRelabelling _ _)

end WhitneyDisjointIdentifyLift

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointSplitLift

variable {V W E F : Type*} [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W]

omit [DecidableEq W] in
theorem whitneyDisjointUnion_split_left
    (a b : V) (hne : a ≠ b)
    (G : Network {v : V // v ≠ b} E)
    (H : Network V E) (J : Network W F)
    (hs : whitneyIsSplit G H a hne) :
    WhitneyTwoIsomorphic (whitneyDisjointUnion G J)
      (whitneyDisjointUnion H J) (Equiv.refl (E ⊕ F)) := by
  classical
  obtain ⟨hc, heq⟩ := hs
  have hi := whitneyDisjointUnion_identify_left H J a b hne hc
  rw [heq] at hi
  simpa using whitneyTwoIsomorphic_symm hi

end WhitneyDisjointSplitLift

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneySumPermutation

variable {A B C : Type*}

/-- Exchange the last two summands in a three-part sum type. -/
def whitneySumSwapLast : (A ⊕ B) ⊕ C ≃ (A ⊕ C) ⊕ B :=
  (Equiv.sumAssoc A B C).trans
    ((Equiv.sumCongr (Equiv.refl A) (Equiv.sumComm B C)).trans
      (Equiv.sumAssoc A C B).symm)

@[simp] theorem whitneySumSwapLast_inl_inl (a : A) :
    whitneySumSwapLast (B := B) (C := C) (Sum.inl (Sum.inl a)) =
      Sum.inl (Sum.inl a) := rfl

@[simp] theorem whitneySumSwapLast_inl_inr (b : B) :
    whitneySumSwapLast (A := A) (C := C) (Sum.inl (Sum.inr b)) =
      Sum.inr b := rfl

@[simp] theorem whitneySumSwapLast_inr (c : C) :
    whitneySumSwapLast (A := A) (B := B) (Sum.inr c) =
      Sum.inl (Sum.inr c) := rfl

end WhitneySumPermutation

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointGluing

variable {A B C E F K : Type*} [DecidableEq B]

theorem whitneyDisjointUnion_glue
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a₀ a₁ : A) (b₀ b₁ : B) :
    whitneyDisjointUnion (whitneyGlue P Q a₀ a₁ b₀ b₁) R =
      ((whitneyGlue (whitneyDisjointUnion P R) Q
        (Sum.inl a₀) (Sum.inl a₁) b₀ b₁).reindexEdges
          (whitneySumSwapLast (A := E) (B := F) (C := K))).reindexVertices
            (whitneySumSwapLast (A := A)
              (B := {v : B // v ≠ b₀ ∧ v ≠ b₁}) (C := C)) := by
  unfold whitneyDisjointUnion whitneyGlue Network.reindexEdges Network.reindexVertices
  congr 1 <;> funext e
  all_goals
    rcases e with (e | f) | k
    · rfl
    · unfold whitneyGlueRight
      dsimp only [whitneySumSwapLast_inl_inr, Sum.elim]
      split
      · rfl
      · split <;> rfl
    · rfl

end WhitneyDisjointGluing

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointEdgeTransport

variable {V W E F K : Type*}

theorem whitneyDisjointUnion_reindexEdges
    (G : Network V E) (H : Network W F) (p : K ≃ E) :
    whitneyDisjointUnion (G.reindexEdges p) H =
      (whitneyDisjointUnion G H).reindexEdges
        (Equiv.sumCongr p (Equiv.refl F)) := by
  unfold whitneyDisjointUnion Network.reindexEdges
  congr 1 <;> funext e <;> cases e <;> rfl

end WhitneyDisjointEdgeTransport

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointTwistLift

universe u v
variable {A B C : Type u} {E F K : Type v}
variable [Fintype A] [Fintype B] [Fintype C]
variable [Fintype E] [Fintype F] [Fintype K]
variable [DecidableEq B] [DecidableEq E] [DecidableEq F] [DecidableEq K]

omit [DecidableEq E] [DecidableEq F] [DecidableEq K] [Fintype E] [Fintype F] [Fintype K] in
theorem whitneyDisjointUnion_twist_left [Finite E] [Finite F] [Finite K]
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion (whitneyDirect P Q a₀ a₁ b₀ b₁) R)
      (whitneyDisjointUnion (whitneyCrossed P Q a₀ a₁ b₀ b₁) R)
      (Equiv.refl ((E ⊕ F) ⊕ K)) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  unfold WhitneyTwoIsomorphic
  rw [whitneyReindex_refl]
  unfold whitneyDirect whitneyCrossed
  rw [whitneyDisjointUnion_glue, whitneyDisjointUnion_glue]
  apply Relation.EqvGen.trans _ _ _
  · exact Relation.EqvGen.symm _ _ (whitneyEquivalent_representativeRelabelling _ _)
  · apply Relation.EqvGen.trans _ _ _
    · apply (whitneyEquivalent_auxUniverse_iff.{0, v, v, 0} _ _).mp
      exact whitneyEquivalent_representativeTwist
        (whitneyDisjointUnion P R) Q
        (Sum.inl a₀) (Sum.inl a₁) b₀ b₁
        (fun h => ha (Sum.inl.inj h)) hb whitneySumSwapLast
    · exact whitneyEquivalent_representativeRelabelling _ _

end WhitneyDisjointTwistLift

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointReindexedTwist

universe u v w
variable {A B C : Type u} {E F K : Type v} {L : Type w}
variable [Fintype A] [Fintype B] [Fintype C]
variable [Fintype E] [Fintype F] [Fintype K]
variable [DecidableEq B] [DecidableEq E] [DecidableEq F] [DecidableEq K]

omit [DecidableEq E] [DecidableEq F] [DecidableEq K] [Fintype E] [Fintype F] [Fintype K] in
theorem whitneyDisjointUnion_reindexedTwist_left [Finite E] [Finite F] [Finite K]
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) (p : L ≃ E ⊕ F) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion ((whitneyDirect P Q a₀ a₁ b₀ b₁).reindexEdges p) R)
      (whitneyDisjointUnion ((whitneyCrossed P Q a₀ a₁ b₀ b₁).reindexEdges p) R)
      (Equiv.refl (L ⊕ K)) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  rw [whitneyDisjointUnion_reindexEdges, whitneyDisjointUnion_reindexEdges]
  exact whitneyTwoIsomorphic_reindex_both _ _
    (Equiv.sumCongr p (Equiv.refl K))
    (whitneyDisjointUnion_twist_left P Q R a₀ a₁ b₀ b₁ ha hb)

end WhitneyDisjointReindexedTwist

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyElementaryDisjointLift

universe u v w
variable {K : Type v} {C : Type u} {L : Type w}
variable [Fintype C] [Fintype L] [DecidableEq L]

omit [DecidableEq L] [Fintype L] in
theorem whitneyElementary_disjointUnion_left
    [Finite L] {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyElementary.{u, v, w} K X Y)
    (R : Network C L) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion X.network R)
      (whitneyDisjointUnion Y.network R)
      (Equiv.refl (K ⊕ L)) := by
  classical
  let := Fintype.ofFinite L
  cases h with
  | removeIsolated G =>
      exact whitneyDisjointUnion_removeIsolated_left G R
  | identify G a b hne hc =>
      exact whitneyDisjointUnion_identify_left G R a b hne hc
  | split a b hne G H hs =>
      exact whitneyDisjointUnion_split_left a b hne G H R hs
  | twist P Q a₀ a₁ b₀ b₁ ha hb p =>
      exact whitneyDisjointUnion_reindexedTwist_left P Q R a₀ a₁ b₀ b₁ ha hb p
  | reindexVertices G p =>
      simp only [whitneyPack]
      rw [whitneyDisjointUnion_reindexVertices]
      exact whitneyTwoIsomorphic_reindexVertices _ _
  | reorient G m =>
      simp only [whitneyPack]
      rw [whitneyDisjointUnion_reorient]
      exact whitneyTwoIsomorphic_reorient _ _

end WhitneyElementaryDisjointLift

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyEquivalentDisjointLift

universe u v w
variable {K : Type v} {C : Type u} {L : Type w}
variable [Fintype C] [Fintype L] [DecidableEq L]

omit [DecidableEq L] [Fintype L] in
theorem whitneyEquivalent_disjointUnion_left
    [Finite L] {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyEquivalent.{u, v, w} K X Y)
    (R : Network C L) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion X.network R)
      (whitneyDisjointUnion Y.network R)
      (Equiv.refl (K ⊕ L)) := by
  classical
  let := Fintype.ofFinite L
  apply whitneyEquivalent_minimal
    (fun A B => WhitneyTwoIsomorphic
      (whitneyDisjointUnion A.network R)
      (whitneyDisjointUnion B.network R)
      (Equiv.refl (K ⊕ L))) _ _ h
  · constructor
    · intro A
      exact whitneyTwoIsomorphic_refl _
    · intro A B hab
      simpa using whitneyTwoIsomorphic_symm hab
    · intro A B D hab hbd
      simpa using whitneyTwoIsomorphic_trans hab hbd
  · intro A B hab
    exact whitneyElementary_disjointUnion_left hab R

end WhitneyEquivalentDisjointLift

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyGeneralDisjointLift

universe u v w z t
variable {K : Type v} {C : Type z} {L : Type t}
variable [Fintype C] [Fintype L] [DecidableEq L]

omit [DecidableEq L] [Fintype L] in
theorem whitneyEquivalent_disjointUnion_left_general
    [Finite L] {X Y : WhitneyNetwork.{u, v} K}
    (h : WhitneyEquivalent.{u, v, w} K X Y)
    (R : Network C L) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion X.network R)
      (whitneyDisjointUnion Y.network R)
      (Equiv.refl (K ⊕ L)) := by
  classical
  let := Fintype.ofFinite L
  have ht : WhitneyEquivalent.{z, v, t} K
      X.vertexRepresentative Y.vertexRepresentative :=
    whitneyEquivalent_changeAuxUniverse
      (whitneyEquivalent_vertexRepresentative_transport h)
  have hm := whitneyEquivalent_disjointUnion_left ht R
  have hx := whitneyTwoIsomorphic_reindexVertices
    (whitneyDisjointUnion X.network R)
    (Equiv.sumCongr (Equiv.ulift.trans (Fintype.equivFin X.Vertices).symm)
      (Equiv.refl C))
  have hy := whitneyTwoIsomorphic_reindexVertices
    (whitneyDisjointUnion Y.network R)
    (Equiv.sumCongr (Equiv.ulift.trans (Fintype.equivFin Y.Vertices).symm)
      (Equiv.refl C))
  rw [← whitneyDisjointUnion_reindexVertices] at hx hy
  simpa only [Equiv.trans_refl, Equiv.refl_symm] using
    whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_trans hx hm)
      (whitneyTwoIsomorphic_symm hy)

end WhitneyGeneralDisjointLift

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointGeneralCompatibility

variable {V W C E F L : Type*}
variable [Fintype V] [Fintype W] [Fintype C]
variable [Fintype L] [DecidableEq L]

omit [DecidableEq L] [Fintype L] in
theorem whitneyTwoIsomorphic_disjointUnion_left [Finite L]
    (G : Network V E) (H : Network W F) (R : Network C L)
    (f : E ≃ F) (h : WhitneyTwoIsomorphic G H f) :
    WhitneyTwoIsomorphic (whitneyDisjointUnion G R)
      (whitneyDisjointUnion H R) (Equiv.sumCongr f (Equiv.refl L)) := by
  classical
  let := Fintype.ofFinite L
  unfold WhitneyTwoIsomorphic at h
  have hm := whitneyEquivalent_disjointUnion_left_general h R
  have hg := whitneyTwoIsomorphic_reindexVertices
    (whitneyDisjointUnion G R)
    (Equiv.sumCongr (Equiv.ulift.trans (Fintype.equivFin V).symm)
      (Equiv.refl C))
  have hh := whitneyTwoIsomorphic_reindexVertices
    (whitneyDisjointUnion H R)
    (Equiv.sumCongr (Equiv.ulift.trans (Fintype.equivFin W).symm)
      (Equiv.refl C))
  rw [← whitneyDisjointUnion_reindexVertices] at hg hh
  change WhitneyTwoIsomorphic
    (whitneyDisjointUnion (whitneyVertexRepresentative.{0} G) R)
    (whitneyDisjointUnion ((whitneyVertexRepresentative.{0} H).reindexEdges f) R)
    (Equiv.refl (E ⊕ L)) at hm
  rw [whitneyDisjointUnion_reindexEdges] at hm
  have he := whitneyTwoIsomorphic_reindexEdges
    (whitneyDisjointUnion (whitneyVertexRepresentative.{0} H) R)
    (Equiv.sumCongr f (Equiv.refl L))
  simpa only [Equiv.refl_trans, Equiv.trans_refl, Equiv.refl_symm] using
    whitneyTwoIsomorphic_trans
      (whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_trans hg hm) he)
      (whitneyTwoIsomorphic_symm hh)

end WhitneyDisjointGeneralCompatibility

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyDisjointBilateralCompatibility

variable {V W U Z E F K L : Type*}
variable [Fintype V] [Fintype W] [Fintype U] [Fintype Z]

theorem whitneyDisjointUnion_comm (G : Network V E) (H : Network W F) :
    WhitneyTwoIsomorphic (whitneyDisjointUnion G H)
      (whitneyDisjointUnion H G) (Equiv.sumComm E F) := by
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _ (Equiv.sumComm V W)
  intro e
  cases e <;> exact Or.inl ⟨rfl, rfl⟩

theorem whitneyTwoIsomorphic_disjointUnion_right
    [Finite E]
    (G : Network V E) (H : Network W F) (J : Network Z L)
    (f : F ≃ L) (h : WhitneyTwoIsomorphic H J f) :
    WhitneyTwoIsomorphic (whitneyDisjointUnion G H)
      (whitneyDisjointUnion G J) (Equiv.sumCongr (Equiv.refl E) f) := by
  classical
  let := Fintype.ofFinite E
  have h₁ := whitneyDisjointUnion_comm G H
  have h₂ := whitneyTwoIsomorphic_disjointUnion_left H J G f h
  have h₃ := whitneyDisjointUnion_comm J G
  have he : ((Equiv.sumComm E F).trans
      (Equiv.sumCongr f (Equiv.refl E))).trans (Equiv.sumComm L E) =
      Equiv.sumCongr (Equiv.refl E) f := by
    ext e
    cases e <;> rfl
  rw [← he]
  exact whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_trans h₁ h₂) h₃

theorem whitneyTwoIsomorphic_disjointUnion
    [Finite F] [Finite K]
    (G : Network V E) (H : Network W F)
    (P : Network U K) (Q : Network Z L)
    (f : E ≃ K) (g : F ≃ L)
    (h₁ : WhitneyTwoIsomorphic G P f)
    (h₂ : WhitneyTwoIsomorphic H Q g) :
    WhitneyTwoIsomorphic (whitneyDisjointUnion G H)
      (whitneyDisjointUnion P Q) (Equiv.sumCongr f g) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  have ha := whitneyTwoIsomorphic_disjointUnion_left G P H f h₁
  have hb := whitneyTwoIsomorphic_disjointUnion_right P H Q g h₂
  have he : (Equiv.sumCongr f (Equiv.refl F)).trans
      (Equiv.sumCongr (Equiv.refl K) g) = Equiv.sumCongr f g := by
    ext e
    cases e <;> rfl
  rw [← he]
  exact whitneyTwoIsomorphic_trans ha hb

end WhitneyDisjointBilateralCompatibility

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyPartitionEdgeEquivalence

variable {E : Type*} [DecidableEq E] [Fintype E]

/-- The edge equivalence between an edge partition and its disjoint sum. -/
noncomputable def whitneyPartitionEdgeEquiv
    (A B : Finset E) (hu : A ∪ B = Finset.univ)
    (hd : Disjoint A B) : (↥A ⊕ ↥B) ≃ E := by
  classical
  have hm : ∀ e : E, e ∈ B ↔ e ∉ A := by
    intro e
    constructor
    · intro hb ha
      exact (Finset.disjoint_left.mp hd) ha hb
    · intro ha
      have he : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
      exact (Finset.mem_union.mp he).resolve_left ha
  let q : ↥B ≃ {e : E // e ∉ A} :=
    { toFun := fun e => ⟨e.val, (hm e.val).mp e.property⟩
      invFun := fun e => ⟨e.val, (hm e.val).mpr e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Equiv.sumCongr (Equiv.refl (↥A)) q).trans
    (Equiv.sumCompl (fun e : E => e ∈ A))

@[simp] theorem whitneyPartitionEdgeEquiv_inl
    (A B : Finset E) (hu : A ∪ B = Finset.univ)
    (hd : Disjoint A B) (e : ↥A) :
    whitneyPartitionEdgeEquiv A B hu hd (Sum.inl e) = e.val := by
  rfl

@[simp] theorem whitneyPartitionEdgeEquiv_inr
    (A B : Finset E) (hu : A ∪ B = Finset.univ)
    (hd : Disjoint A B) (e : ↥B) :
    whitneyPartitionEdgeEquiv A B hu hd (Sum.inr e) = e.val := by
  rfl

end WhitneyPartitionEdgeEquivalence

end Theorie.Reseaux

namespace Theorie.Reseaux

section WhitneyPartitionIncidentVertices

variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

omit [Fintype E] [DecidableEq E] in
theorem whitney_incidentVertices_disjoint_of_empty_boundary
    (G : Network V E) (A B : Finset E)
    (hd : Disjoint A B)
    (hb : G.edgePartBoundary (A : Set E) = ∅) :
    Disjoint (incidentVerticesFinset G A) (incidentVerticesFinset G B) := by
  classical
  apply Finset.disjoint_left.mpr
  intro v hvA hvB
  obtain ⟨e, he, hve⟩ := (mem_incidentVerticesFinset G A v).mp hvA
  obtain ⟨f, hf, hvf⟩ := (mem_incidentVerticesFinset G B v).mp hvB
  have hfA : f ∉ A := fun h => (Finset.disjoint_left.mp hd) h hf
  have hv : v ∈ G.edgePartBoundary (A : Set E) := by
    exact ⟨⟨e, he, hve⟩, ⟨f, hfA, hvf⟩⟩
  rw [hb] at hv
  exact hv

end WhitneyPartitionIncidentVertices

end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionVertexCover
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_incidentVertices_cover_of_partition
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (v : V)
    (hv : ¬ whitneyIsolated G v) :
    v ∈ incidentVerticesFinset G A ∨ v ∈ incidentVerticesFinset G B := by
  classical
  have hi : ∃ e : E, G.tail e = v ∨ G.head e = v := by
    by_contra hn
    apply hv
    intro e
    exact ⟨fun ht => hn ⟨e, Or.inl ht⟩, fun hh => hn ⟨e, Or.inr hh⟩⟩
  obtain ⟨e, he⟩ := hi
  have hm : e ∈ A ∪ B := by rw [hu]; exact Finset.mem_univ e
  rcases Finset.mem_union.mp hm with ha | hb
  · exact Or.inl ((mem_incidentVerticesFinset G A v).mpr ⟨e, ha, he⟩)
  · exact Or.inr ((mem_incidentVerticesFinset G B v).mpr ⟨e, hb, he⟩)

end WhitneyPartitionVertexCover
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionVertexEquivalence
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

/-- The vertex equivalence used to reassemble the networks from the parts of a partition. -/
noncomputable def whitneyPartitionVertexEquiv
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hb : G.edgePartBoundary (A : Set E) = ∅) :
    (↥(incidentVerticesFinset G A) ⊕ ↥(incidentVerticesFinset G B)) ≃
      {v : V // ¬ whitneyIsolated G v} := by
  classical
  have hn (S : Finset E) (v : ↥(incidentVerticesFinset G S)) :
      ¬ whitneyIsolated G v.val := by
    intro hi
    obtain ⟨e, _, he⟩ := (mem_incidentVerticesFinset G S v.val).mp v.property
    rcases he with ht | hh
    · exact (hi e).1 ht
    · exact (hi e).2 hh
  let p : (↥(incidentVerticesFinset G A) ⊕ ↥(incidentVerticesFinset G B)) →
      {v : V // ¬ whitneyIsolated G v} :=
    Sum.elim (fun v => ⟨v.val, hn A v⟩) (fun v => ⟨v.val, hn B v⟩)
  have hdis := whitney_incidentVertices_disjoint_of_empty_boundary G A B hd hb
  apply Equiv.ofBijective p
  constructor
  · intro x y hxy
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have he : a.val = b.val := congrArg (fun z : {v : V // ¬ whitneyIsolated G v} => z.val) hxy
        exact congrArg Sum.inl (Subtype.ext he)
      | inr b =>
        have he : a.val = b.val := congrArg (fun z : {v : V // ¬ whitneyIsolated G v} => z.val) hxy
        exact False.elim ((Finset.disjoint_left.mp hdis) a.property (he.symm ▸ b.property))
    | inr a =>
      cases y with
      | inl b =>
        have he : a.val = b.val := congrArg (fun z : {v : V // ¬ whitneyIsolated G v} => z.val) hxy
        exact False.elim ((Finset.disjoint_left.mp hdis) b.property (he ▸ a.property))
      | inr b =>
        have he : a.val = b.val := congrArg (fun z : {v : V // ¬ whitneyIsolated G v} => z.val) hxy
        exact congrArg Sum.inr (Subtype.ext he)
  · intro v
    rcases whitney_incidentVertices_cover_of_partition G A B hu v.val v.property with ha | hb
    · exact ⟨Sum.inl ⟨v.val, ha⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨v.val, hb⟩, Subtype.ext rfl⟩

end WhitneyPartitionVertexEquivalence
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionVertexEquivalenceValues
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

@[simp] theorem whitneyPartitionVertexEquiv_inl_val
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hb : G.edgePartBoundary (A : Set E) = ∅)
    (v : ↥(incidentVerticesFinset G A)) :
    (whitneyPartitionVertexEquiv G A B hu hd hb (Sum.inl v)).val = v.val := by
  rfl

@[simp] theorem whitneyPartitionVertexEquiv_inr_val
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hb : G.edgePartBoundary (A : Set E) = ∅)
    (v : ↥(incidentVerticesFinset G B)) :
    (whitneyPartitionVertexEquiv G A B hu hd hb (Sum.inr v)).val = v.val := by
  rfl

end WhitneyPartitionVertexEquivalenceValues
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionRecomposition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitneyDisjointUnion_incident_twoIsomorphic_removeIsolated
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hb : G.edgePartBoundary (A : Set E) = ∅) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion (G.incidentSubnetwork A) (G.incidentSubnetwork B))
      (whitneyRemoveIsolated G) (whitneyPartitionEdgeEquiv A B hu hd) := by
  classical
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _
    (whitneyPartitionVertexEquiv G A B hu hd hb)
    (whitneyPartitionEdgeEquiv A B hu hd)
  intro e
  left
  cases e with
  | inl a =>
    constructor
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl
  | inr b =>
    constructor
    · apply Subtype.ext
      rfl
    · apply Subtype.ext
      rfl

end WhitneyPartitionRecomposition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyPartitionFullRecomposition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitneyDisjointUnion_incident_twoIsomorphic
    (G : Network V E) (A B : Finset E)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hb : G.edgePartBoundary (A : Set E) = ∅) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion (G.incidentSubnetwork A) (G.incidentSubnetwork B))
      G (whitneyPartitionEdgeEquiv A B hu hd) := by
  classical
  have h₁ := whitneyDisjointUnion_incident_twoIsomorphic_removeIsolated G A B hu hd hb
  have h₂ : WhitneyTwoIsomorphic G (whitneyRemoveIsolated G) (Equiv.refl E) := by
    unfold WhitneyTwoIsomorphic
    rw [whitneyReindex_refl]
    exact whitneyEquivalent_representativeRemoveIsolated G
  have h₃ : WhitneyTwoIsomorphic (whitneyRemoveIsolated G) G (Equiv.refl E) := by
    simpa only [Equiv.refl_symm] using whitneyTwoIsomorphic_symm h₂
  simpa only [Equiv.trans_refl] using whitneyTwoIsomorphic_trans h₁ h₃

end WhitneyPartitionFullRecomposition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyBoundaryRecomposition
variable {V E : Type*} [Fintype V] [Fintype E] [DecidableEq E]

theorem whitney_partition_twoIsomorphic_of_boundary_subset
    (G : Network V E) (A B : Finset E) (b : V)
    (hu : A ∪ B = Finset.univ) (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (hb : G.edgePartBoundary (A : Set E) ⊆ ({b} : Set V)) :
    WhitneyTwoIsomorphic
      (whitneyDisjointUnion (G.incidentSubnetwork A) (G.incidentSubnetwork B))
      G (whitneyPartitionEdgeEquiv A B hu hd) := by
  classical
  let H := whitneyBoundarySplit G (A : Set E) b
  obtain ⟨a, ha⟩ := hA
  obtain ⟨c, hc⟩ := hB
  have h₁ : WhitneyTwoIsomorphic (G.incidentSubnetwork A)
      (H.incidentSubnetwork A) (Equiv.refl (↥A)) := by
    apply whitneyBoundarySplit_incident_twoIsomorphic G (A : Set E) b A a
    intro e he
    exact iff_of_true he ha
  have h₂ : WhitneyTwoIsomorphic (G.incidentSubnetwork B)
      (H.incidentSubnetwork B) (Equiv.refl (↥B)) := by
    apply whitneyBoundarySplit_incident_twoIsomorphic G (A : Set E) b B c
    intro e he
    exact iff_of_false (fun h => (Finset.disjoint_left.mp hd) h he)
      (fun h => (Finset.disjoint_left.mp hd) h hc)
  have h₃ := whitneyTwoIsomorphic_disjointUnion _ _ _ _ _ _ h₁ h₂
  have h₄ := whitneyDisjointUnion_incident_twoIsomorphic H A B hu hd
    (whitneyBoundarySplit_boundary_eq_empty G (A : Set E) b hb)
  have h₅ := whitneyTwoIsomorphic_symm (whitneyBoundarySplit_twoIsomorphic G (A : Set E) b hb)
  have heq : Equiv.sumCongr (Equiv.refl (↥A)) (Equiv.refl (↥B)) = Equiv.refl (↥A ⊕ ↥B) := by
    ext e
    cases e <;> rfl
  rw [heq] at h₃
  simpa only [Equiv.refl_trans, Equiv.refl_symm, Equiv.trans_refl] using
    whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_trans h₃ h₄) h₅

end WhitneyBoundaryRecomposition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyNestedIncidentEdges
variable {E : Type*} [DecidableEq E]

/-- Pull a subset of a chosen edge part back to the ambient edge type. -/
def whitneyNestedEdgeFinset (S A : Finset E) : Finset (↥S) :=
  Finset.univ.filter (fun e => e.val ∈ A)

@[simp] theorem whitney_mem_nestedEdgeFinset (S A : Finset E) (e : ↥S) :
    e ∈ whitneyNestedEdgeFinset S A ↔ e.val ∈ A := by
  simp [whitneyNestedEdgeFinset]

/-- The canonical equivalence between nested edge subtypes and the pulled-back edge subtype. -/
def whitneyNestedEdgeEquiv (S A : Finset E) (hA : A ⊆ S) :
    ↥A ≃ ↥(whitneyNestedEdgeFinset S A) where
  toFun e := ⟨⟨e.val, hA e.property⟩,
    (whitney_mem_nestedEdgeFinset S A _).mpr e.property⟩
  invFun e := ⟨e.val.val, (whitney_mem_nestedEdgeFinset S A e.val).mp e.property⟩
  left_inv _e := Subtype.ext rfl
  right_inv _e := Subtype.ext (Subtype.ext rfl)

@[simp] theorem whitneyNestedEdgeEquiv_val (S A : Finset E)
    (hA : A ⊆ S) (e : ↥A) :
    ((whitneyNestedEdgeEquiv S A hA e).val).val = e.val := rfl

end WhitneyNestedIncidentEdges
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyNestedIncidentVertices
variable {V E : Type*} [Fintype V] [DecidableEq E]

/-- The vertex equivalence comparing the nested and pulled-back restrictions. -/
noncomputable def whitneyNestedVertexEquiv
    (G : Network V E) (S A : Finset E) (hA : A ⊆ S) :
    ↥(incidentVerticesFinset G A) ≃
      ↥(incidentVerticesFinset (G.incidentSubnetwork S) (whitneyNestedEdgeFinset S A)) := by
  classical
  let q : ↥(incidentVerticesFinset (G.incidentSubnetwork S) (whitneyNestedEdgeFinset S A)) →
      ↥(incidentVerticesFinset G A) := fun v =>
    ⟨v.val.val, by
      obtain ⟨e, he, hv⟩ := (mem_incidentVerticesFinset _ _ _).mp v.property
      apply (mem_incidentVerticesFinset G A _).mpr
      refine ⟨e.val, (whitney_mem_nestedEdgeFinset S A e).mp he, ?_⟩
      rcases hv with hv | hv
      · exact Or.inl (congrArg Subtype.val hv)
      · exact Or.inr (congrArg Subtype.val hv)⟩
  refine (Equiv.ofBijective q ⟨?_, ?_⟩).symm
  · intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : ↥(incidentVerticesFinset G A) => z.val) h
  · intro v
    obtain ⟨e, he, hv⟩ := (mem_incidentVerticesFinset G A v.val).mp v.property
    let f : ↥S := ⟨e, hA he⟩
    have hf : f ∈ whitneyNestedEdgeFinset S A := (whitney_mem_nestedEdgeFinset S A f).mpr he
    rcases hv with hv | hv
    · refine ⟨⟨(G.incidentSubnetwork S).tail f,
        (mem_incidentVerticesFinset _ _ _).mpr ⟨f, hf, Or.inl rfl⟩⟩, ?_⟩
      exact Subtype.ext hv
    · refine ⟨⟨(G.incidentSubnetwork S).head f,
        (mem_incidentVerticesFinset _ _ _).mpr ⟨f, hf, Or.inr rfl⟩⟩, ?_⟩
      exact Subtype.ext hv

end WhitneyNestedIncidentVertices
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyNestedIncidentIsomorphism
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitneyNestedVertexEquiv_symm_val
    (G : Network V E) (S A : Finset E) (hA : A ⊆ S)
    (v : ↥(incidentVerticesFinset (G.incidentSubnetwork S) (whitneyNestedEdgeFinset S A))) :
    ((whitneyNestedVertexEquiv G S A hA).symm v).val = v.val.val := by
  rfl

theorem whitneyNestedIncident_twoIsomorphic
    (G : Network V E) (S A : Finset E) (hA : A ⊆ S) :
    WhitneyTwoIsomorphic (G.incidentSubnetwork A)
      ((G.incidentSubnetwork S).incidentSubnetwork (whitneyNestedEdgeFinset S A))
      (whitneyNestedEdgeEquiv S A hA) := by
  classical
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _
    (whitneyNestedVertexEquiv G S A hA) (whitneyNestedEdgeEquiv S A hA)
  intro e
  left
  constructor
  · apply (whitneyNestedVertexEquiv G S A hA).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    rw [whitneyNestedVertexEquiv_symm_val]
    rfl
  · apply (whitneyNestedVertexEquiv G S A hA).symm.injective
    rw [Equiv.symm_apply_apply]
    apply Subtype.ext
    rw [whitneyNestedVertexEquiv_symm_val]
    rfl

end WhitneyNestedIncidentIsomorphism
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyNestedPartition
variable {E : Type*} [DecidableEq E]

theorem whitneyNestedPartition_union (S A B : Finset E)
    (hu : A ∪ B = S) :
    whitneyNestedEdgeFinset S A ∪ whitneyNestedEdgeFinset S B = Finset.univ := by
  ext e
  simp only [Finset.mem_union, whitney_mem_nestedEdgeFinset, Finset.mem_univ, iff_true]
  exact Finset.mem_union.mp (hu.symm ▸ e.property)

theorem whitneyNestedPartition_disjoint (S A B : Finset E)
    (hd : Disjoint A B) :
    Disjoint (whitneyNestedEdgeFinset S A) (whitneyNestedEdgeFinset S B) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  exact (Finset.disjoint_left.mp hd)
    ((whitney_mem_nestedEdgeFinset S A e).mp he)
    ((whitney_mem_nestedEdgeFinset S B e).mp hf)

theorem whitneyNestedPartition_nonempty (S A : Finset E)
    (hA : A ⊆ S) (hn : A.Nonempty) :
    (whitneyNestedEdgeFinset S A).Nonempty := by
  obtain ⟨e, he⟩ := hn
  exact ⟨⟨e, hA he⟩, (whitney_mem_nestedEdgeFinset S A _).mpr he⟩

theorem whitneyNestedPartition_set_eq (S A : Finset E)
    (T : Set (↥S)) (hp : ∀ e : ↥S, e.val ∈ A ↔ e ∈ T) :
    (whitneyNestedEdgeFinset S A : Set (↥S)) = T := by
  ext e
  exact (whitney_mem_nestedEdgeFinset S A e).trans (hp e)

end WhitneyNestedPartition
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyRecursiveRecomposition
variable {V E : Type*} [Fintype V] [DecidableEq E]

theorem whitney_recursive_partition_twoIsomorphic
    (G : Network V E) (S A B : Finset E)
    (hu : A ∪ B = S) (hd : Disjoint A B)
    (hA : A.Nonempty) (hB : B.Nonempty)
    (T : Set (↥S)) (b : ↥(incidentVerticesFinset G S))
    (hp : ∀ e : ↥S, e.val ∈ A ↔ e ∈ T)
    (hb : (G.incidentSubnetwork S).edgePartBoundary T ⊆ ({b} : Set _)) :
    ∃ f : (↥A ⊕ ↥B) ≃ ↥S,
      WhitneyTwoIsomorphic
        (whitneyDisjointUnion (G.incidentSubnetwork A) (G.incidentSubnetwork B))
        (G.incidentSubnetwork S) f ∧
      (∀ e : ↥A, (f (Sum.inl e)).val = e.val) ∧
      (∀ e : ↥B, (f (Sum.inr e)).val = e.val) := by
  classical
  have ha : A ⊆ S := fun e he => hu ▸ Finset.mem_union.mpr (Or.inl he)
  have hc : B ⊆ S := fun e he => hu ▸ Finset.mem_union.mpr (Or.inr he)
  let A₁ := whitneyNestedEdgeFinset S A
  let B₁ := whitneyNestedEdgeFinset S B
  have hu₁ : A₁ ∪ B₁ = Finset.univ := whitneyNestedPartition_union S A B hu
  have hd₁ : Disjoint A₁ B₁ := whitneyNestedPartition_disjoint S A B hd
  have hb₁ : (G.incidentSubnetwork S).edgePartBoundary (A₁ : Set (↥S)) ⊆ ({b} : Set _) := by
    change (G.incidentSubnetwork S).edgePartBoundary (whitneyNestedEdgeFinset S A : Set (↥S)) ⊆ _
    rw [whitneyNestedPartition_set_eq S A T hp]
    exact hb
  have h₁ := whitneyNestedIncident_twoIsomorphic G S A ha
  have h₂ := whitneyNestedIncident_twoIsomorphic G S B hc
  have h₃ := whitneyTwoIsomorphic_disjointUnion _ _ _ _ _ _ h₁ h₂
  have h₄ := whitney_partition_twoIsomorphic_of_boundary_subset
    (G.incidentSubnetwork S) A₁ B₁ b hu₁ hd₁
    (whitneyNestedPartition_nonempty S A ha hA)
    (whitneyNestedPartition_nonempty S B hc hB) hb₁
  refine ⟨_, whitneyTwoIsomorphic_trans h₃ h₄, ?_, ?_⟩
  · intro e
    change (whitneyPartitionEdgeEquiv A₁ B₁ hu₁ hd₁
      (Sum.inl (whitneyNestedEdgeEquiv S A ha e))).val = e.val
    rw [whitneyPartitionEdgeEquiv_inl]
    rfl
  · intro e
    change (whitneyPartitionEdgeEquiv A₁ B₁ hu₁ hd₁
      (Sum.inr (whitneyNestedEdgeEquiv S B hc e))).val = e.val
    rw [whitneyPartitionEdgeEquiv_inr]
    rfl

end WhitneyRecursiveRecomposition
end Theorie.Reseaux
