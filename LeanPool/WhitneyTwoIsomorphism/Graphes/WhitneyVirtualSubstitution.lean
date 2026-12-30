/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Graphes.WhitneyDisjointUnion
public import LeanPool.WhitneyTwoIsomorphism.Matroides.GraphicMatroidWhitney

/-!
# Whitney virtual edge substitution

Deletion and substitution of virtual edges, compatibility with Whitney
transformations, and transport of gluings under Whitney 2-isomorphism.
-/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie.Reseaux
section WhitneyVirtualSubstitution
variable {V W E F : Type*}

/-- Delete a designated virtual edge from a Whitney network. -/
def whitneyDeleteVirtual (G : Network V (Option E)) : Network V E where
  tail e := G.tail (some e)
  head e := G.head (some e)

/-- Replace a virtual edge by a second network glued along the two endpoints. -/
def whitneySubstituteVirtual [DecidableEq W]
    (G : Network V (Option E)) (H : Network W F) (a b : W) :
    Network (WhitneyGluedVertices (A := V) a b) (E ⊕ F) :=
  whitneyGlue (whitneyDeleteVirtual G) H (G.tail none) (G.head none) a b

theorem whitneyDeleteVirtual_addPolarEdge
    (G : Network V E) (a b : V) :
    whitneyDeleteVirtual (G.addPolarEdge a b) = G := by
  cases G
  rfl

theorem whitneySubstituteVirtual_addPolarEdge [DecidableEq W]
    (G : Network V E) (H : Network W F) (a b : V) (c d : W) :
    whitneySubstituteVirtual (G.addPolarEdge a b) H c d =
      whitneyGlue G H a b c d := by
  unfold whitneySubstituteVirtual
  rw [whitneyDeleteVirtual_addPolarEdge]
  rfl

theorem whitneySubstituteVirtual_tail_inl [DecidableEq W]
    (G : Network V (Option E)) (H : Network W F) (a b : W) (e : E) :
    (whitneySubstituteVirtual G H a b).tail (Sum.inl e) = Sum.inl (G.tail (some e)) := rfl

theorem whitneySubstituteVirtual_head_inl [DecidableEq W]
    (G : Network V (Option E)) (H : Network W F) (a b : W) (e : E) :
    (whitneySubstituteVirtual G H a b).head (Sum.inl e) = Sum.inl (G.head (some e)) := rfl

theorem whitneySubstituteVirtual_tail_inr [DecidableEq W]
    (G : Network V (Option E)) (H : Network W F) (a b : W) (e : F) :
    (whitneySubstituteVirtual G H a b).tail (Sum.inr e) =
      whitneyGlueRight (G.tail none) (G.head none) a b (H.tail e) := rfl

theorem whitneySubstituteVirtual_head_inr [DecidableEq W]
    (G : Network V (Option E)) (H : Network W F) (a b : W) (e : F) :
    (whitneySubstituteVirtual G H a b).head (Sum.inr e) =
      whitneyGlueRight (G.tail none) (G.head none) a b (H.head e) := rfl

end WhitneyVirtualSubstitution
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionTransport
variable {U V W E F : Type*} [DecidableEq W]

theorem whitneyDeleteVirtual_reindexVertices
    (G : Network V (Option E)) (p : U ≃ V) :
    whitneyDeleteVirtual (G.reindexVertices p) =
      (whitneyDeleteVirtual G).reindexVertices p := rfl

theorem whitneySubstituteVirtual_reindexVertices
    (G : Network V (Option E)) (H : Network W F) (a b : W) (p : U ≃ V) :
    whitneySubstituteVirtual (G.reindexVertices p) H a b =
      (whitneySubstituteVirtual G H a b).reindexVertices
        (whitneyGluedVertexEquiv p (Equiv.refl W) a b) := by
  unfold whitneySubstituteVirtual
  rw [whitneyDeleteVirtual_reindexVertices]
  exact whitneyGlue_vertexTransport (whitneyDeleteVirtual G) H p (Equiv.refl W)
    (p.symm (G.tail none)) (p.symm (G.head none)) a b |>.trans (by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)

theorem whitneyDeleteVirtual_reorient
    (G : Network V (Option E)) (m : Option E → Bool) :
    whitneyDeleteVirtual (G.reorient m) =
      (whitneyDeleteVirtual G).reorient (fun e => m (some e)) := rfl

theorem whitneySubstituteVirtual_reorient_false
    (G : Network V (Option E)) (H : Network W F) (a b : W)
    (m : Option E → Bool) (hm : m none = false) :
    whitneySubstituteVirtual (G.reorient m) H a b =
      (whitneySubstituteVirtual G H a b).reorient
        (Sum.elim (fun e => m (some e)) (fun _ => false)) := by
  unfold whitneySubstituteVirtual
  rw [whitneyDeleteVirtual_reorient]
  unfold Network.reorient whitneyGlue
  simp only [hm, Bool.false_eq_true, ite_false]
  congr 1 <;> funext e <;> cases e with
  | inl e => cases h : m (some e) <;> simp [h]
  | inr e => rfl

end WhitneySubstitutionTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionReverseTransport
variable {V W E F : Type*} [DecidableEq W]

theorem whitneySubstituteVirtual_reorient_true
    (G : Network V (Option E)) (H : Network W F) (a b : W)
    (m : Option E → Bool) (hm : m none = true) :
    whitneySubstituteVirtual (G.reorient m) H a b =
      (whitneyCrossed (whitneyDeleteVirtual G) H (G.tail none) (G.head none) a b).reorient
        (Sum.elim (fun e => m (some e)) (fun _ => false)) := by
  unfold whitneySubstituteVirtual
  rw [whitneyDeleteVirtual_reorient]
  unfold Network.reorient whitneyCrossed whitneyGlue
  simp only [hm, ite_true]
  congr 1 <;> funext e <;> cases e with
  | inl e => cases h : m (some e) <;> simp [h]
  | inr e => rfl

end WhitneySubstitutionReverseTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionElementaryTransport
variable {U V W E F : Type*} [Fintype U] [Fintype V] [Fintype W]

open Classical in
theorem whitneySubstituteVirtual_reindexVertices_twoIsomorphic
    (G : Network V (Option E)) (H : Network W F) (a b : W) (p : U ≃ V) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual G H a b)
      (whitneySubstituteVirtual (G.reindexVertices p) H a b)
      (Equiv.refl (E ⊕ F)) := by
  rw [whitneySubstituteVirtual_reindexVertices]
  exact whitneyTwoIsomorphic_reindexVertices _ _

end WhitneySubstitutionElementaryTransport

section WhitneySubstitutionReorientationLift
universe u v
variable {V W : Type u} {E F : Type v} [Fintype V] [Fintype W] [Fintype E] [Fintype F]

open Classical in
omit [Fintype E] [Fintype F] in
theorem whitneySubstituteVirtual_reorient_twoIsomorphic [Finite E] [Finite F]
    (G : Network V (Option E)) (H : Network W F) (a b : W)
    (hG : G.tail none ≠ G.head none) (hH : a ≠ b)
    (m : Option E → Bool) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual G H a b)
      (whitneySubstituteVirtual (G.reorient m) H a b)
      (Equiv.refl (E ⊕ F)) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  cases hm : m none with
  | false =>
    rw [whitneySubstituteVirtual_reorient_false G H a b m hm]
    exact whitneyTwoIsomorphic_reorient _ _
  | true =>
    rw [whitneySubstituteVirtual_reorient_true G H a b m hm]
    have ht : WhitneyTwoIsomorphic
        (whitneyDirect (whitneyDeleteVirtual G) H (G.tail none) (G.head none) a b)
        (whitneyCrossed (whitneyDeleteVirtual G) H (G.tail none) (G.head none) a b)
        (Equiv.refl (E ⊕ F)) := by
      unfold WhitneyTwoIsomorphic
      rw [whitneyReindex_refl]
      apply (whitneyEquivalent_auxUniverse_iff.{0, v, v, 0} _ _).mp
      exact whitneyEquivalent_representativeTwist (whitneyDeleteVirtual G) H
        (G.tail none) (G.head none) a b hG hH (Equiv.refl (E ⊕ F))
    have hr := whitneyTwoIsomorphic_reorient
      (whitneyCrossed (whitneyDeleteVirtual G) H (G.tail none) (G.head none) a b)
      (Sum.elim (fun e => m (some e)) (fun _ => false))
    simpa [whitneySubstituteVirtual, whitneyDirect] using whitneyTwoIsomorphic_trans ht hr

end WhitneySubstitutionReorientationLift
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionIsolated
variable {V W E F : Type*}

open Classical in
theorem whitneySubstituteVirtual_isolated_inl
    (G : Network V (Option E)) (H : Network W F) (a b : W) (x : V)
    (hx : whitneyIsolated G x) :
    whitneyIsolated (whitneySubstituteVirtual G H a b) (Sum.inl x) := by
  intro e
  cases e with
  | inl e =>
    rw [whitneySubstituteVirtual_tail_inl, whitneySubstituteVirtual_head_inl]
    exact ⟨fun h => (hx (some e)).1 (Sum.inl.inj h),
      fun h => (hx (some e)).2 (Sum.inl.inj h)⟩
  | inr e =>
    rw [whitneySubstituteVirtual_tail_inr, whitneySubstituteVirtual_head_inr]
    have ht := (hx none).1
    have hh := (hx none).2
    constructor <;> unfold whitneyGlueRight <;>
      split <;> simp_all <;> split <;> simp_all

end WhitneySubstitutionIsolated
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionNonisolated
variable {V W E F : Type*}

open Classical in
theorem whitneySubstituteVirtual_nonisolated_inl
    (G : Network V (Option E)) (H : Network W F) (a b : W) (x : V)
    (hx : ¬ whitneyIsolated (whitneySubstituteVirtual G H a b) (Sum.inl x)) :
    ¬ whitneyIsolated G x := by
  exact fun h => hx (whitneySubstituteVirtual_isolated_inl G H a b x h)

open Classical in
theorem whitneySubstituteVirtual_nonisolated_tail
    (G : Network V (Option E)) (H : Network W F) (a b : W) (e : E) :
    ¬ whitneyIsolated (whitneySubstituteVirtual G H a b) (Sum.inl (G.tail (some e))) := by
  intro h
  exact (h (Sum.inl e)).1 (whitneySubstituteVirtual_tail_inl G H a b e)

open Classical in
theorem whitneySubstituteVirtual_nonisolated_head
    (G : Network V (Option E)) (H : Network W F) (a b : W) (e : E) :
    ¬ whitneyIsolated (whitneySubstituteVirtual G H a b) (Sum.inl (G.head (some e))) := by
  intro h
  exact (h (Sum.inl e)).2 (whitneySubstituteVirtual_head_inl G H a b e)

end WhitneySubstitutionNonisolated
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyNonisolatedEmbedding
variable {U V E : Type*}

open Classical in
theorem whitneyIsolated_embedding_iff
    (G : Network U E) (H : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (G.tail e) = H.tail e)
    (hh : ∀ e, i (G.head e) = H.head e) (x : U) :
    whitneyIsolated G x ↔ whitneyIsolated H (i x) := by
  constructor
  · intro hx e
    rw [← ht e, ← hh e]
    exact ⟨fun h => (hx e).1 (i.injective h), fun h => (hx e).2 (i.injective h)⟩
  · intro hx e
    exact ⟨fun h => (hx e).1 ((ht e).symm.trans (congrArg i h)),
      fun h => (hx e).2 ((hh e).symm.trans (congrArg i h))⟩

open Classical in
/-- An induced equivalence on the subtypes of nonisolated vertices. -/
noncomputable def whitneyNonisolatedEmbeddingEquiv
    (G : Network U E) (H : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (G.tail e) = H.tail e)
    (hh : ∀ e, i (G.head e) = H.head e) :
    {x : U // ¬ whitneyIsolated G x} ≃ {y : V // ¬ whitneyIsolated H y} := by
  classical
  let p : {x : U // ¬ whitneyIsolated G x} → {y : V // ¬ whitneyIsolated H y} :=
    fun x => ⟨i x.val, fun h => x.property ((whitneyIsolated_embedding_iff G H i ht hh x.val).mpr
        h)⟩
  apply Equiv.ofBijective p
  constructor
  · intro x y h
    apply Subtype.ext
    exact i.injective (congrArg Subtype.val h)
  · intro y
    have hy : ∃ e : E, H.tail e = y.val ∨ H.head e = y.val := by
      by_contra hn
      apply y.property
      intro e
      exact ⟨fun h => hn ⟨e, Or.inl h⟩, fun h => hn ⟨e, Or.inr h⟩⟩
    obtain ⟨e, he | he⟩ := hy
    · refine ⟨⟨G.tail e, fun h => (h e).1 rfl⟩, ?_⟩
      apply Subtype.ext
      exact (ht e).trans he
    · refine ⟨⟨G.head e, fun h => (h e).2 rfl⟩, ?_⟩
      apply Subtype.ext
      exact (hh e).trans he

open Classical in
theorem whitneyNonisolatedEmbeddingEquiv_val
    (G : Network U E) (H : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (G.tail e) = H.tail e)
    (hh : ∀ e, i (G.head e) = H.head e)
    (x : {v : U // ¬ whitneyIsolated G v}) :
    (whitneyNonisolatedEmbeddingEquiv G H i ht hh x).val = i x.val := rfl

end WhitneyNonisolatedEmbedding
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyNonisolatedEmbeddingLift
variable {U V E : Type*} [Fintype U] [Fintype V]

open Classical in
theorem whitneyTwoIsomorphic_of_incidenceEmbedding
    (G : Network U E) (H : Network V E) (i : U ↪ V)
    (ht : ∀ e, i (G.tail e) = H.tail e)
    (hh : ∀ e, i (G.head e) = H.head e) :
    WhitneyTwoIsomorphic G H (Equiv.refl E) := by
  have hG : WhitneyTwoIsomorphic G (whitneyRemoveIsolated G) (Equiv.refl E) := by
    unfold WhitneyTwoIsomorphic
    rw [whitneyReindex_refl]
    exact whitneyEquivalent_representativeRemoveIsolated G
  have hH : WhitneyTwoIsomorphic H (whitneyRemoveIsolated H) (Equiv.refl E) := by
    unfold WhitneyTwoIsomorphic
    rw [whitneyReindex_refl]
    exact whitneyEquivalent_representativeRemoveIsolated H
  have hGH : WhitneyTwoIsomorphic (whitneyRemoveIsolated G)
      (whitneyRemoveIsolated H) (Equiv.refl E) := by
    apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _
      (whitneyNonisolatedEmbeddingEquiv G H i ht hh) (Equiv.refl E)
    intro e
    left
    constructor
    · apply Subtype.ext
      exact ht e
    · apply Subtype.ext
      exact hh e
  simpa only [Equiv.trans_refl, Equiv.refl_symm] using
    whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_trans hG hGH)
      (whitneyTwoIsomorphic_symm hH)

end WhitneyNonisolatedEmbeddingLift

section WhitneySubstitutionRemovalLift
variable {V W E F : Type*} [Fintype V] [Fintype W]

open Classical in
theorem whitneySubstituteVirtual_removeIsolated_twoIsomorphic
    (G : Network V (Option E)) (H : Network W F) (a b : W) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual G H a b)
      (whitneySubstituteVirtual (whitneyRemoveIsolated G) H a b)
      (Equiv.refl (E ⊕ F)) := by
  let i : WhitneyGluedVertices (A := {x : V // ¬ whitneyIsolated G x}) a b ↪
      WhitneyGluedVertices (A := V) a b :=
    { toFun := Sum.elim (fun x => Sum.inl x.val) Sum.inr
      inj' := by
        intro x y h
        cases x <;> cases y <;> simp_all [Subtype.ext_iff] }
  have h : WhitneyTwoIsomorphic
      (whitneySubstituteVirtual (whitneyRemoveIsolated G) H a b)
      (whitneySubstituteVirtual G H a b) (Equiv.refl (E ⊕ F)) := by
    apply whitneyTwoIsomorphic_of_incidenceEmbedding _ _ i
    all_goals
      intro e
      cases e with
      | inl e => rfl
      | inr e =>
        unfold whitneySubstituteVirtual whitneyGlue
        dsimp only [Sum.elim]
        unfold whitneyGlueRight
        split <;> first | rfl | (split <;> rfl)
  simpa only [Equiv.refl_symm] using whitneyTwoIsomorphic_symm h

end WhitneySubstitutionRemovalLift
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionPathProjection
variable {U V W E F : Type*} [DecidableEq W]

open Classical in
theorem whitney_reaches_of_edgePathProjection
    (G : Network U E) (H : Network V F) (p : U → V)
    (he : ∀ e, H.Reaches (p (G.tail e)) (p (G.head e)))
    {x y : U} (h : G.Reaches x y) : H.Reaches (p x) (p y) := by
  change Relation.ReflTransGen G.Adj x y at h
  refine h.head_induction_on Relation.ReflTransGen.refl ?_
  intro a b hab _ ih
  change G.Step a b ∨ G.Step b a at hab
  rcases hab with ⟨e, ht, hh⟩ | ⟨e, ht, hh⟩
  · have hp := he e
    rw [ht, hh] at hp
    exact hp.trans ih
  · have hp := he e
    rw [ht, hh] at hp
    exact (H.reaches_reverse_path hp).trans ih

open Classical in
/-- Project the glued vertex type onto the left vertices, sending right-only vertices to the virtual
tail. -/
def whitneySubstituteVirtualProjection
    (G : Network V (Option E)) (a b : W) :
    WhitneyGluedVertices (A := V) a b → V :=
  Sum.elim id (fun _ => G.tail none)

open Classical in
theorem whitneySubstituteVirtual_projection_contact
    (G : Network V (Option E)) (a b x : W) :
    whitneySubstituteVirtualProjection G a b
      (whitneyGlueRight (G.tail none) (G.head none) a b x) = G.tail none ∨
    whitneySubstituteVirtualProjection G a b
      (whitneyGlueRight (G.tail none) (G.head none) a b x) = G.head none := by
  unfold whitneyGlueRight
  split
  · exact Or.inl rfl
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl

open Classical in
theorem whitneySubstituteVirtual_reaches_project
    (G : Network V (Option E)) (H : Network W F) (a b : W)
    (x y : V)
    (h : (whitneySubstituteVirtual G H a b).Reaches (Sum.inl x) (Sum.inl y)) :
    G.Reaches x y := by
  apply whitney_reaches_of_edgePathProjection (whitneySubstituteVirtual G H a b)
    G (whitneySubstituteVirtualProjection G a b) _ h
  intro e
  have hedge (k : Option E) : G.Reaches (G.tail k) (G.head k) := by
    apply Relation.ReflTransGen.single
    exact Or.inl ⟨k, rfl, rfl⟩
  cases e with
  | inl e => exact hedge (some e)
  | inr e =>
    rw [whitneySubstituteVirtual_tail_inr, whitneySubstituteVirtual_head_inr]
    rcases whitneySubstituteVirtual_projection_contact G a b (H.tail e) with ht | ht <;>
      rcases whitneySubstituteVirtual_projection_contact G a b (H.head e) with hh | hh <;>
      rw [ht, hh]
    · exact Relation.ReflTransGen.refl
    · exact hedge none
    · exact G.reaches_reverse_path (hedge none)
    · exact Relation.ReflTransGen.refl

end WhitneySubstitutionPathProjection
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionIdentify
variable {V W E F : Type*} [DecidableEq V] [DecidableEq W]

omit [DecidableEq V] in theorem whitneySubstituteVirtual_identify_admissible
    (G : Network V (Option E)) (H : Network W F) (a b : W)
    (x y : V) (hc : ¬ G.Reaches x y) :
    ¬ (whitneySubstituteVirtual G H a b).Reaches (Sum.inl x) (Sum.inl y) :=
  fun h => hc (whitneySubstituteVirtual_reaches_project G H a b x y h)

open Classical in
theorem whitneySubstituteVirtual_identify
    (G : Network V (Option E)) (H : Network W F) (a b : W)
    (x y : V) (hne : x ≠ y) :
    whitneySubstituteVirtual (whitneyIdentify G x y hne) H a b =
      (whitneyIdentify (whitneySubstituteVirtual G H a b)
        (Sum.inl x) (Sum.inl y) (fun h => hne (Sum.inl.inj h))).reindexVertices
          (whitneyDisjointUnionIdentifyEquiv (W := {w : W // w ≠ a ∧ w ≠ b}) y) := by
  have h_inl (z : {v : V // v ≠ y}) :
      (whitneyDisjointUnionIdentifyEquiv (W := {w : W // w ≠ a ∧ w ≠ b}) y) (Sum.inl z) =
        ⟨Sum.inl z.val, fun h => z.property (Sum.inl.inj h)⟩ := rfl
  have h_inr (z : {w : W // w ≠ a ∧ w ≠ b}) :
      (whitneyDisjointUnionIdentifyEquiv (W := {w : W // w ≠ a ∧ w ≠ b}) y) (Sum.inr z) =
        ⟨Sum.inr z, by simp⟩ := rfl
  unfold whitneySubstituteVirtual whitneyGlue whitneyDeleteVirtual
    whitneyIdentify Network.reindexVertices
  congr 1 <;> funext e <;> cases e with
  | inl e =>
    unfold whitneyIdentifyVertex
    by_cases ht : G.tail (some e) = y <;> by_cases hh : G.head (some e) = y <;>
      simp only [ne_eq]
    all_goals
      apply (whitneyDisjointUnionIdentifyEquiv y).injective
      simp only [Equiv.apply_symm_apply]
      simp only [Sum.elim_inl]
      rw [h_inl]
      have htail :
          (Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) (G.tail (some e)) =
            Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) y) ↔
            G.tail (some e) = y := by
        simp only [Sum.inl.injEq]
      have hhead :
          (Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) (G.head (some e)) =
            Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) y) ↔
            G.head (some e) = y := by
        simp only [Sum.inl.injEq]
      simp only [htail, hhead, ht, hh, reduceDIte]
  | inr e =>
    unfold whitneyGlueRight
    dsimp only [Sum.elim]
    split <;> try split
    all_goals
      unfold whitneyIdentifyVertex
      by_cases ht : G.tail none = y <;> by_cases hh : G.head none = y <;>
        simp only [ne_eq, Sum.inl.injEq]
    all_goals
      apply (whitneyDisjointUnionIdentifyEquiv y).injective
      simp only [Equiv.apply_symm_apply]
      first | rw [h_inl] | rw [h_inr]
      have htail :
          (Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) (G.tail none) =
            Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) y) ↔
            G.tail none = y := by
        simp only [Sum.inl.injEq]
      have hhead :
          (Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) (G.head none) =
            Sum.inl (α := V) (β := {w : W // w ≠ a ∧ w ≠ b}) y) ↔
            G.head none = y := by
        simp only [Sum.inl.injEq]
      split_ifs <;> simp_all only [Sum.inr_ne_inl]

end WhitneySubstitutionIdentify
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstitutionIdentifySplitLift
variable {V W E F : Type*} [Fintype V] [Fintype W]
variable [DecidableEq V] [DecidableEq W]

open Classical in
theorem whitneySubstituteVirtual_identify_twoIsomorphic
    (G : Network V (Option E)) (H : Network W F) (a b : W)
    (x y : V) (hne : x ≠ y) (hc : ¬ G.Reaches x y) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual G H a b)
      (whitneySubstituteVirtual (whitneyIdentify G x y hne) H a b)
      (Equiv.refl (E ⊕ F)) := by
  classical
  have hn : (Sum.inl x : WhitneyGluedVertices (A := V) a b) ≠ Sum.inl y :=
    fun h => hne (Sum.inl.inj h)
  have hr := whitneySubstituteVirtual_identify_admissible G H a b x y hc
  unfold WhitneyTwoIsomorphic
  rw [whitneyReindex_refl, whitneySubstituteVirtual_identify]
  exact Relation.EqvGen.trans _ _ _
    (whitneyEquivalent_representativeIdentify (whitneySubstituteVirtual G H a b)
      (Sum.inl x) (Sum.inl y) hn hr)
    (whitneyEquivalent_representativeRelabelling _ _)

open Classical in
theorem whitneySubstituteVirtual_split_twoIsomorphic
    (x y : V) (hne : x ≠ y)
    (G : Network {v : V // v ≠ y} (Option E))
    (H : Network V (Option E)) (J : Network W F) (a b : W)
    (hs : whitneyIsSplit G H x hne) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual G J a b)
      (whitneySubstituteVirtual H J a b) (Equiv.refl (E ⊕ F)) := by
  obtain ⟨hc, heq⟩ := hs
  have hi := whitneySubstituteVirtual_identify_twoIsomorphic H J a b x y hne hc
  rw [heq] at hi
  simpa only [Equiv.refl_symm] using whitneyTwoIsomorphic_symm hi

end WhitneySubstitutionIdentifySplitLift
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyDoubleGluing
variable {A B C E F K : Type*} [DecidableEq B] [DecidableEq C]

open Classical in
theorem whitneyGlue_commute_left
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a₀ a₁ : A) (b₀ b₁ : B) (x₀ x₁ : A) (c₀ c₁ : C) :
    whitneyGlue (whitneyGlue P Q a₀ a₁ b₀ b₁) R
      (Sum.inl x₀) (Sum.inl x₁) c₀ c₁ =
      ((whitneyGlue (whitneyGlue P R x₀ x₁ c₀ c₁) Q
        (Sum.inl a₀) (Sum.inl a₁) b₀ b₁).reindexEdges
          (whitneySumSwapLast (A := E) (B := F) (C := K))).reindexVertices
            (whitneySumSwapLast (A := A)
              (B := {v : B // v ≠ b₀ ∧ v ≠ b₁})
              (C := {v : C // v ≠ c₀ ∧ v ≠ c₁})) := by
  unfold whitneyGlue Network.reindexEdges Network.reindexVertices
  congr 1 <;> funext e
  all_goals
    rcases e with (e | f) | k
    · rfl
    · unfold whitneyGlueRight
      dsimp only [whitneySumSwapLast_inl_inr, Sum.elim]
      split
      · rfl
      · split <;> rfl
    · unfold whitneyGlueRight
      dsimp only [whitneySumSwapLast_inr, Sum.elim]
      split
      · rfl
      · split <;> rfl

end WhitneyDoubleGluing
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyDoubleGluingTwist
universe u v
variable {A B C : Type u} {E F K : Type v}
variable [Fintype A] [Fintype B] [Fintype C]
variable [Fintype E] [Fintype F] [Fintype K]
variable [DecidableEq B] [DecidableEq C]

open Classical in
omit [Fintype E] [Fintype F] [Fintype K] in
theorem whitneyGlue_twist_left [Finite E] [Finite F] [Finite K]
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a₀ a₁ : A) (b₀ b₁ : B) (x₀ x₁ : A) (c₀ c₁ : C)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    WhitneyTwoIsomorphic
      (whitneyGlue (whitneyDirect P Q a₀ a₁ b₀ b₁) R
        (Sum.inl x₀) (Sum.inl x₁) c₀ c₁)
      (whitneyGlue (whitneyCrossed P Q a₀ a₁ b₀ b₁) R
        (Sum.inl x₀) (Sum.inl x₁) c₀ c₁)
      (Equiv.refl ((E ⊕ F) ⊕ K)) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  unfold WhitneyTwoIsomorphic
  rw [whitneyReindex_refl]
  unfold whitneyDirect whitneyCrossed
  rw [whitneyGlue_commute_left P Q R a₀ a₁ b₀ b₁ x₀ x₁ c₀ c₁,
    whitneyGlue_commute_left P Q R a₁ a₀ b₀ b₁ x₀ x₁ c₀ c₁]
  apply Relation.EqvGen.trans _ _ _
  · exact Relation.EqvGen.symm _ _ (whitneyEquivalent_representativeRelabelling _ _)
  · apply Relation.EqvGen.trans _ _ _
    · apply (whitneyEquivalent_auxUniverse_iff.{0, v, v, 0} _ _).mp
      exact whitneyEquivalent_representativeTwist
        (whitneyGlue P R x₀ x₁ c₀ c₁) Q
        (Sum.inl a₀) (Sum.inl a₁) b₀ b₁
        (fun h => ha (Sum.inl.inj h)) hb whitneySumSwapLast
    · exact whitneyEquivalent_representativeRelabelling _ _

end WhitneyDoubleGluingTwist
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGluingSymmetry
variable {A B : Type*} [DecidableEq A] [DecidableEq B]

open Classical in
/-- The vertex equivalence comparing the two orders of a gluing construction. -/
def whitneyGlueSwapEquiv (a₀ a₁ : A) (b₀ b₁ : B)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    WhitneyGluedVertices (A := A) b₀ b₁ ≃
      WhitneyGluedVertices (A := B) a₀ a₁ where
  toFun := Sum.elim (whitneyGlueRight b₀ b₁ a₀ a₁) (fun v => Sum.inl v.val)
  invFun := Sum.elim (whitneyGlueRight a₀ a₁ b₀ b₁) (fun v => Sum.inl v.val)
  left_inv := by
    intro z
    cases z with
    | inl x =>
      by_cases h₀ : x = a₀
      · subst x; simp [whitneyGlueRight]
      · by_cases h₁ : x = a₁
        · subst x; simp [whitneyGlueRight, Ne.symm ha, Ne.symm hb]
        · simp [whitneyGlueRight, h₀, h₁]
    | inr x =>
      simp [whitneyGlueRight, x.property.1, x.property.2]
  right_inv := by
    intro z
    cases z with
    | inl x =>
      by_cases h₀ : x = b₀
      · subst x; simp [whitneyGlueRight]
      · by_cases h₁ : x = b₁
        · subst x; simp [whitneyGlueRight, Ne.symm ha, Ne.symm hb]
        · simp [whitneyGlueRight, h₀, h₁]
    | inr x =>
      simp [whitneyGlueRight, x.property.1, x.property.2]

end WhitneyGluingSymmetry
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGluingSwap
variable {A B E F : Type*} [DecidableEq A] [DecidableEq B]

open Classical in
theorem whitneyGlueSwapEquiv_inl (a₀ a₁ : A) (b₀ b₁ : B)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) (x : A) :
    whitneyGlueSwapEquiv a₀ a₁ b₀ b₁ ha hb (Sum.inl x) =
      whitneyGlueRight b₀ b₁ a₀ a₁ x := rfl

open Classical in
theorem whitneyGlueSwapEquiv_right (a₀ a₁ : A) (b₀ b₁ : B)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) (x : B) :
    whitneyGlueSwapEquiv a₀ a₁ b₀ b₁ ha hb
      (whitneyGlueRight a₀ a₁ b₀ b₁ x) = Sum.inl x := by
  by_cases h₀ : x = b₀
  · subst x; simp [whitneyGlueSwapEquiv, whitneyGlueRight]
  · by_cases h₁ : x = b₁
    · subst x; simp [whitneyGlueSwapEquiv, whitneyGlueRight, Ne.symm ha, Ne.symm hb]
    · simp [whitneyGlueSwapEquiv, whitneyGlueRight, h₀, h₁]

open Classical in
theorem whitneyGlue_swap (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    whitneyGlue P Q a₀ a₁ b₀ b₁ =
      ((whitneyGlue Q P b₀ b₁ a₀ a₁).reindexEdges
        (Equiv.sumComm E F)).reindexVertices
          (whitneyGlueSwapEquiv a₀ a₁ b₀ b₁ ha hb) := by
  unfold whitneyGlue Network.reindexEdges Network.reindexVertices
  congr 1 <;> funext e
  all_goals
    apply (whitneyGlueSwapEquiv a₀ a₁ b₀ b₁ ha hb).injective
    rw [Equiv.apply_symm_apply]
    cases e
    · rfl
    · exact whitneyGlueSwapEquiv_right a₀ a₁ b₀ b₁ ha hb _

end WhitneyGluingSwap
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyGluingContactOrder
variable {A B E F : Type*} [DecidableEq B]

open Classical in
/-- Exchange the two contact choices for a boundary gluing. -/
def whitneyGlueContactSwap (b₀ b₁ : B) :
    WhitneyGluedVertices (A := A) b₀ b₁ ≃
      WhitneyGluedVertices (A := A) b₁ b₀ :=
  Equiv.sumCongr (Equiv.refl A)
    { toFun := fun x => ⟨x.val, x.property.2, x.property.1⟩
      invFun := fun x => ⟨x.val, x.property.2, x.property.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

open Classical in
theorem whitneyGlueContactSwap_right (a₀ a₁ : A) (b₀ b₁ : B)
    (hb : b₀ ≠ b₁) (x : B) :
    whitneyGlueContactSwap b₀ b₁ (whitneyGlueRight a₀ a₁ b₀ b₁ x) =
      whitneyGlueRight a₁ a₀ b₁ b₀ x := by
  by_cases h₀ : x = b₀
  · subst x; simp [whitneyGlueContactSwap, whitneyGlueRight, hb]
  · by_cases h₁ : x = b₁
    · subst x; simp [whitneyGlueContactSwap, whitneyGlueRight, Ne.symm hb]
    · simp [whitneyGlueContactSwap, whitneyGlueRight, h₀, h₁]

open Classical in
theorem whitneyGlue_reverseContacts (P : Network A E) (Q : Network B F)
    (a₀ a₁ : A) (b₀ b₁ : B) (hb : b₀ ≠ b₁) :
    whitneyGlue P Q a₀ a₁ b₀ b₁ =
      (whitneyGlue P Q a₁ a₀ b₁ b₀).reindexVertices
        (whitneyGlueContactSwap b₀ b₁) := by
  unfold whitneyGlue Network.reindexVertices
  congr 1 <;> funext e
  all_goals
    apply (whitneyGlueContactSwap (A := A) b₀ b₁).injective
    rw [Equiv.apply_symm_apply]
    cases e
    · rfl
    · exact whitneyGlueContactSwap_right a₀ a₁ b₀ b₁ hb _

end WhitneyGluingContactOrder
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyOuterGluingTransport
variable {A B E F K : Type*} [DecidableEq B]

open Classical in
theorem whitneyGlue_reindex_left
    (P : Network A E) (Q : Network B F) (p : K ≃ E)
    (a₀ a₁ : A) (b₀ b₁ : B) :
    whitneyGlue (P.reindexEdges p) Q a₀ a₁ b₀ b₁ =
      (whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges
        (Equiv.sumCongr p (Equiv.refl F)) := by
  unfold whitneyGlue Network.reindexEdges
  congr 1 <;> funext e <;> cases e <;> rfl

open Classical in
theorem whitneyGlue_reindexVertices_left
    {U : Type*} (P : Network A E) (Q : Network B F) (p : U ≃ A)
    (a₀ a₁ : U) (b₀ b₁ : B) :
    whitneyGlue (P.reindexVertices p) Q a₀ a₁ b₀ b₁ =
      (whitneyGlue P Q (p a₀) (p a₁) b₀ b₁).reindexVertices
        (Equiv.sumCongr p (Equiv.refl {v : B // v ≠ b₀ ∧ v ≠ b₁})) := by
  unfold whitneyGlue Network.reindexVertices
  congr 1 <;> funext e
  all_goals
    cases e with
    | inl e => rfl
    | inr e =>
      unfold whitneyGlueRight
      dsimp only [Sum.elim]
      split
      · simp
      · split <;> simp

end WhitneyOuterGluingTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyOuterGluingSwap
variable {A B C E F K : Type*}
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

open Classical in
theorem whitneyGlue_outer_swap
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a₀ a₁ : A) (b₀ b₁ : B) (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (x₀ x₁ : B) (c₀ c₁ : C) :
    whitneyGlue (whitneyGlue P Q a₀ a₁ b₀ b₁) R
      (whitneyGlueRight a₀ a₁ b₀ b₁ x₀)
      (whitneyGlueRight a₀ a₁ b₀ b₁ x₁) c₀ c₁ =
      ((whitneyGlue (whitneyGlue Q P b₀ b₁ a₀ a₁) R
        (Sum.inl x₀) (Sum.inl x₁) c₀ c₁).reindexEdges
          (Equiv.sumCongr (Equiv.sumComm E F) (Equiv.refl K))).reindexVertices
            (Equiv.sumCongr (whitneyGlueSwapEquiv a₀ a₁ b₀ b₁ ha hb)
              (Equiv.refl {v : C // v ≠ c₀ ∧ v ≠ c₁})) := by
  conv_lhs => rw [whitneyGlue_swap P Q a₀ a₁ b₀ b₁ ha hb]
  rw [whitneyGlue_reindexVertices_left]
  rw [whitneyGlueSwapEquiv_right, whitneyGlueSwapEquiv_right]
  rw [whitneyGlue_reindex_left]

end WhitneyOuterGluingSwap
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyDoubleGluingTwistRight
universe u v
variable {A B C : Type u} {E F K : Type v}
variable [Fintype A] [Fintype B] [Fintype C]
variable [Fintype E] [Fintype F] [Fintype K]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]

open Classical in
omit [DecidableEq A] [Fintype E] [Fintype F] [Fintype K] in
theorem whitneyGlue_twist_right [Finite E] [Finite F] [Finite K]
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a₀ a₁ : A) (b₀ b₁ : B) (x₀ x₁ : B) (c₀ c₁ : C)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁) :
    WhitneyTwoIsomorphic
      (whitneyGlue (whitneyDirect P Q a₀ a₁ b₀ b₁) R
        (whitneyGlueRight a₀ a₁ b₀ b₁ x₀)
        (whitneyGlueRight a₀ a₁ b₀ b₁ x₁) c₀ c₁)
      (whitneyGlue (whitneyCrossed P Q a₀ a₁ b₀ b₁) R
        (whitneyGlueRight a₁ a₀ b₀ b₁ x₀)
        (whitneyGlueRight a₁ a₀ b₀ b₁ x₁) c₀ c₁)
      (Equiv.refl ((E ⊕ F) ⊕ K)) := by
  classical
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  unfold whitneyDirect whitneyCrossed
  rw [whitneyGlue_outer_swap P Q R a₀ a₁ b₀ b₁ ha hb x₀ x₁ c₀ c₁,
    whitneyGlue_outer_swap P Q R a₁ a₀ b₀ b₁ (Ne.symm ha) hb x₀ x₁ c₀ c₁]
  have ht := whitneyGlue_twist_left Q P R b₀ b₁ a₀ a₁ x₀ x₁ c₀ c₁ hb ha
  unfold whitneyDirect whitneyCrossed at ht
  have hr : WhitneyTwoIsomorphic
      (whitneyGlue (whitneyGlue Q P b₁ b₀ a₀ a₁) R
        (Sum.inl x₀) (Sum.inl x₁) c₀ c₁)
      (whitneyGlue (whitneyGlue Q P b₀ b₁ a₁ a₀) R
        (Sum.inl x₀) (Sum.inl x₁) c₀ c₁)
      (Equiv.refl ((F ⊕ E) ⊕ K)) := by
    rw [whitneyGlue_reverseContacts Q P b₁ b₀ a₀ a₁ ha,
      whitneyGlue_reindexVertices_left]
    exact whitneyTwoIsomorphic_symm (whitneyTwoIsomorphic_reindexVertices _ _)
  have h := whitneyTwoIsomorphic_reindex_both _ _
    (Equiv.sumCongr (Equiv.sumComm E F) (Equiv.refl K))
    (by simpa only [Equiv.trans_refl] using whitneyTwoIsomorphic_trans ht hr)
  unfold WhitneyTwoIsomorphic at h ⊢
  rw [whitneyReindex_refl] at h ⊢
  exact Relation.EqvGen.trans _ _ _
    (Relation.EqvGen.symm _ _ (whitneyEquivalent_representativeRelabelling _ _))
    (Relation.EqvGen.trans _ _ _ h (whitneyEquivalent_representativeRelabelling _ _))

end WhitneyDoubleGluingTwistRight
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyVirtualEdgeNormalization
variable {V E : Type*} [DecidableEq E]

open Classical in
/-- Add a designated virtual edge with the given endpoints. -/
def whitneyMarkVirtual (G : Network V E) (e : E) :
    Network V (Option {f : E // f ≠ e}) :=
  G.reindexEdges (Equiv.optionSubtypeNe e)

open Classical in
theorem whitneyMarkVirtual_tail_none (G : Network V E) (e : E) :
    (whitneyMarkVirtual G e).tail none = G.tail e := by
  change G.tail (Equiv.optionSubtypeNe e none) = G.tail e
  rw [← Equiv.optionSubtypeNe_symm_self e, Equiv.apply_symm_apply]

open Classical in
theorem whitneyMarkVirtual_head_none (G : Network V E) (e : E) :
    (whitneyMarkVirtual G e).head none = G.head e := by
  change G.head (Equiv.optionSubtypeNe e none) = G.head e
  rw [← Equiv.optionSubtypeNe_symm_self e, Equiv.apply_symm_apply]

open Classical in
theorem whitneyMarkVirtual_some (e : E) (f : {f : E // f ≠ e}) :
    Equiv.optionSubtypeNe e (some f) = f.val := by
  apply (Equiv.optionSubtypeNe e).symm.injective
  rw [Equiv.symm_apply_apply, Equiv.optionSubtypeNe_symm_of_ne f.property]

open Classical in
theorem whitneyDeleteVirtual_markVirtual (G : Network V E) (e : E) :
    whitneyDeleteVirtual (whitneyMarkVirtual G e) =
      ({ tail := fun f : {f : E // f ≠ e} => G.tail f.val
         head := fun f : {f : E // f ≠ e} => G.head f.val } :
        Network V {f : E // f ≠ e}) := by
  unfold whitneyDeleteVirtual whitneyMarkVirtual Network.reindexEdges
  congr 1

end WhitneyVirtualEdgeNormalization
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyVirtualLeftEdgeEquiv
variable {E F K : Type*} [DecidableEq F]

open Classical in
/-- Move the optional virtual edge into the left summand. -/
def whitneyOptionSumLeft (e : F) :
    Option ({f : F // f ≠ e} ⊕ K) ≃ F ⊕ K where
  toFun := fun x => match x with
    | none => Sum.inl e
    | some (Sum.inl f) => Sum.inl f.val
    | some (Sum.inr k) => Sum.inr k
  invFun := Sum.elim
    (fun f => Option.map Sum.inl ((Equiv.optionSubtypeNe e).symm f))
    (fun k => some (Sum.inr k))
  left_inv := by
    intro x
    rcases x with _ | (f | k)
    · simp
    · simp [f.property]
    · rfl
  right_inv := by
    intro x
    cases x with
    | inl f =>
      by_cases h : f = e
      · subst f; simp
      · simp [h]
    | inr k => rfl

open Classical in
/-- The edge equivalence for a virtual edge in the left piece of a substitution. -/
def whitneyVirtualLeftEdgeEquiv (p : Option E ≃ F ⊕ K) (e : F) :
    E ≃ ({f : F // f ≠ e} ⊕ K) :=
  (p.trans (whitneyOptionSumLeft e).symm).removeNone

open Classical in
theorem whitneyVirtualLeftEdgeEquiv_some
    (p : Option E ≃ F ⊕ K) (e : F) (hp : p none = Sum.inl e) (x : E) :
    whitneyOptionSumLeft e (some (whitneyVirtualLeftEdgeEquiv p e x)) = p (some x) := by
  let q := p.trans (whitneyOptionSumLeft (K := K) e).symm
  have hn : q none = none := by
    apply (whitneyOptionSumLeft (K := K) e).injective
    change whitneyOptionSumLeft e ((whitneyOptionSumLeft e).symm (p none)) = Sum.inl e
    rw [Equiv.apply_symm_apply, hp]
  have hx : q (some x) ≠ none := by
    intro h
    have he := q.injective (h.trans hn.symm)
    cases he
  cases hq : q (some x) with
  | none => exact (hx hq).elim
  | some y =>
    have hr := Equiv.removeNone_some q (x := x) ⟨y, hq⟩
    change whitneyOptionSumLeft e (some (q.removeNone x)) = p (some x)
    rw [hr]
    change whitneyOptionSumLeft e (q (some x)) = p (some x)
    exact Equiv.apply_symm_apply _ _

end WhitneyVirtualLeftEdgeEquiv
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyVirtualRightEdgeEquiv
variable {E F K : Type*} [DecidableEq K]

open Classical in
/-- Move the optional virtual edge into the right summand. -/
def whitneyOptionSumRight (k : K) :
    Option (F ⊕ {j : K // j ≠ k}) ≃ F ⊕ K :=
  ((Equiv.sumComm F {j : K // j ≠ k}).optionCongr.trans
    (whitneyOptionSumLeft (K := F) k)).trans (Equiv.sumComm K F)

open Classical in
/-- The edge equivalence for a virtual edge in the right piece of a substitution. -/
def whitneyVirtualRightEdgeEquiv (p : Option E ≃ F ⊕ K) (k : K) :
    E ≃ (F ⊕ {j : K // j ≠ k}) :=
  (whitneyVirtualLeftEdgeEquiv (p.trans (Equiv.sumComm F K)) k).trans
    (Equiv.sumComm {j : K // j ≠ k} F)

open Classical in
theorem whitneyVirtualRightEdgeEquiv_some
    (p : Option E ≃ F ⊕ K) (k : K) (hp : p none = Sum.inr k) (x : E) :
    whitneyOptionSumRight k (some (whitneyVirtualRightEdgeEquiv p k x)) = p (some x) := by
  have hn : (p.trans (Equiv.sumComm F K)) none = Sum.inl k := by
    change Equiv.sumComm F K (p none) = Sum.inl k
    rw [hp]
    rfl
  have h := whitneyVirtualLeftEdgeEquiv_some
    (p.trans (Equiv.sumComm F K)) k hn x
  unfold whitneyOptionSumRight whitneyVirtualRightEdgeEquiv
  simpa using congrArg (Equiv.sumComm K F) h

end WhitneyVirtualRightEdgeEquiv
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyDeleteVirtualGluing
variable {A B E F K : Type*}
variable [DecidableEq B] [DecidableEq F] [DecidableEq K]

omit [DecidableEq K] in
open Classical in
theorem whitneyDeleteVirtual_glue_left
    (P : Network A F) (Q : Network B K)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (p : Option E ≃ F ⊕ K) (e : F) (hp : p none = Sum.inl e) :
    whitneyDeleteVirtual ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p) =
      (whitneyGlue (whitneyDeleteVirtual (whitneyMarkVirtual P e)) Q
        a₀ a₁ b₀ b₁).reindexEdges (whitneyVirtualLeftEdgeEquiv p e) := by
  have h := whitneyVirtualLeftEdgeEquiv_some p e hp
  unfold whitneyDeleteVirtual whitneyMarkVirtual Network.reindexEdges whitneyGlue
  congr 1 <;> funext x
  all_goals
    dsimp only
    rw [← h x]
    cases whitneyVirtualLeftEdgeEquiv p e x <;> rfl

omit [DecidableEq F] in
open Classical in
theorem whitneyDeleteVirtual_glue_right
    (P : Network A F) (Q : Network B K)
    (a₀ a₁ : A) (b₀ b₁ : B)
    (p : Option E ≃ F ⊕ K) (k : K) (hp : p none = Sum.inr k) :
    whitneyDeleteVirtual ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p) =
      (whitneyGlue P (whitneyDeleteVirtual (whitneyMarkVirtual Q k))
        a₀ a₁ b₀ b₁).reindexEdges (whitneyVirtualRightEdgeEquiv p k) := by
  have h := whitneyVirtualRightEdgeEquiv_some p k hp
  unfold whitneyDeleteVirtual whitneyMarkVirtual Network.reindexEdges whitneyGlue
  congr 1 <;> funext x
  all_goals
    dsimp only
    rw [← h x]
    cases whitneyVirtualRightEdgeEquiv p k x <;> rfl

end WhitneyDeleteVirtualGluing
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstituteVirtualGluingLeft
variable {A B C E F K L : Type*}
variable [DecidableEq B] [DecidableEq C] [DecidableEq F]

open Classical in
theorem whitneySubstituteVirtual_glue_left
    (P : Network A F) (Q : Network B K) (R : Network C L)
    (a₀ a₁ : A) (b₀ b₁ : B) (c₀ c₁ : C)
    (p : Option E ≃ F ⊕ K) (e : F) (hp : p none = Sum.inl e) :
    whitneySubstituteVirtual ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p)
      R c₀ c₁ =
      (whitneyGlue
        (whitneyGlue (whitneyDeleteVirtual (whitneyMarkVirtual P e)) Q
          a₀ a₁ b₀ b₁) R
        (Sum.inl (P.tail e)) (Sum.inl (P.head e)) c₀ c₁).reindexEdges
          (Equiv.sumCongr (whitneyVirtualLeftEdgeEquiv p e) (Equiv.refl L)) := by
  have ht : ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p).tail none =
      Sum.inl (P.tail e) := by
    change (whitneyGlue P Q a₀ a₁ b₀ b₁).tail (p none) = _
    rw [hp]
    rfl
  have hh : ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p).head none =
      Sum.inl (P.head e) := by
    change (whitneyGlue P Q a₀ a₁ b₀ b₁).head (p none) = _
    rw [hp]
    rfl
  unfold whitneySubstituteVirtual
  rw [ht, hh, whitneyDeleteVirtual_glue_left P Q a₀ a₁ b₀ b₁ p e hp,
    whitneyGlue_reindex_left]

end WhitneySubstituteVirtualGluingLeft
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstituteVirtualGluingRight
variable {A B C E F K L : Type*}
variable [DecidableEq B] [DecidableEq C] [DecidableEq K]

open Classical in
theorem whitneySubstituteVirtual_glue_right
    (P : Network A F) (Q : Network B K) (R : Network C L)
    (a₀ a₁ : A) (b₀ b₁ : B) (c₀ c₁ : C)
    (p : Option E ≃ F ⊕ K) (k : K) (hp : p none = Sum.inr k) :
    whitneySubstituteVirtual ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p)
      R c₀ c₁ =
      (whitneyGlue
        (whitneyGlue P (whitneyDeleteVirtual (whitneyMarkVirtual Q k))
          a₀ a₁ b₀ b₁) R
        (whitneyGlueRight a₀ a₁ b₀ b₁ (Q.tail k))
        (whitneyGlueRight a₀ a₁ b₀ b₁ (Q.head k)) c₀ c₁).reindexEdges
          (Equiv.sumCongr (whitneyVirtualRightEdgeEquiv p k) (Equiv.refl L)) := by
  have ht : ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p).tail none =
      whitneyGlueRight a₀ a₁ b₀ b₁ (Q.tail k) := by
    change (whitneyGlue P Q a₀ a₁ b₀ b₁).tail (p none) = _
    rw [hp]
    rfl
  have hh : ((whitneyGlue P Q a₀ a₁ b₀ b₁).reindexEdges p).head none =
      whitneyGlueRight a₀ a₁ b₀ b₁ (Q.head k) := by
    change (whitneyGlue P Q a₀ a₁ b₀ b₁).head (p none) = _
    rw [hp]
    rfl
  unfold whitneySubstituteVirtual
  rw [ht, hh, whitneyDeleteVirtual_glue_right P Q a₀ a₁ b₀ b₁ p k hp,
    whitneyGlue_reindex_left]

end WhitneySubstituteVirtualGluingRight
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstituteVirtualTwist
universe u v
variable {A B C : Type u} {E F K L : Type v}
variable [Fintype A] [Fintype B] [Fintype C]
variable [Fintype E] [Fintype F] [Fintype K] [Fintype L]
variable [DecidableEq A] [DecidableEq B] [DecidableEq C]
variable [DecidableEq F] [DecidableEq K]

omit [Fintype E] in
open Classical in
omit [DecidableEq A] [DecidableEq F] [DecidableEq K] [Fintype F] [Fintype K] [Fintype L] in
theorem whitneySubstituteVirtual_twist_twoIsomorphic [Finite F] [Finite K] [Finite L]
    (P : Network A F) (Q : Network B K) (R : Network C L)
    (a₀ a₁ : A) (b₀ b₁ : B) (c₀ c₁ : C)
    (ha : a₀ ≠ a₁) (hb : b₀ ≠ b₁)
    (p : Option E ≃ F ⊕ K) :
    WhitneyTwoIsomorphic
      (whitneySubstituteVirtual ((whitneyDirect P Q a₀ a₁ b₀ b₁).reindexEdges p)
        R c₀ c₁)
      (whitneySubstituteVirtual ((whitneyCrossed P Q a₀ a₁ b₀ b₁).reindexEdges p)
        R c₀ c₁)
      (Equiv.refl (E ⊕ L)) := by
  classical
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  let := Fintype.ofFinite L
  unfold whitneyDirect whitneyCrossed
  cases hp : p none with
  | inl e =>
    rw [whitneySubstituteVirtual_glue_left P Q R a₀ a₁ b₀ b₁ c₀ c₁ p e hp,
      whitneySubstituteVirtual_glue_left P Q R a₁ a₀ b₀ b₁ c₀ c₁ p e hp]
    apply whitneyTwoIsomorphic_reindex_both
    exact whitneyGlue_twist_left (whitneyDeleteVirtual (whitneyMarkVirtual P e)) Q R
      a₀ a₁ b₀ b₁ (P.tail e) (P.head e) c₀ c₁ ha hb
  | inr k =>
    rw [whitneySubstituteVirtual_glue_right P Q R a₀ a₁ b₀ b₁ c₀ c₁ p k hp,
      whitneySubstituteVirtual_glue_right P Q R a₁ a₀ b₀ b₁ c₀ c₁ p k hp]
    apply whitneyTwoIsomorphic_reindex_both
    exact whitneyGlue_twist_right P (whitneyDeleteVirtual (whitneyMarkVirtual Q k)) R
      a₀ a₁ b₀ b₁ (Q.tail k) (Q.head k) c₀ c₁ ha hb

end WhitneySubstituteVirtualTwist
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstituteVirtualElementary
universe u v w
variable {E F : Type v} {W : Type u}
variable [Fintype E] [Fintype F] [Fintype W] [DecidableEq W]

omit [Fintype F] [Fintype W] [DecidableEq W] in
open Classical in
omit [Fintype E] in
theorem whitneyEquivalent_virtual_nonloop_iff
    [Finite E] {X Y : WhitneyNetwork.{u, v} (Option E)}
    (h : WhitneyEquivalent.{u, v, w} (Option E) X Y) :
    X.network.tail none ≠ X.network.head none ↔
      Y.network.tail none ≠ Y.network.head none := by
  classical
  let := Fintype.ofFinite E
  let : Fintype X.Vertices := X.finiteVertices
  let : Fintype Y.Vertices := Y.finiteVertices
  have hm : X.network.graphicMatroid = Y.network.graphicMatroid :=
    whitneyEquivalent_matroid h
  apply not_congr
  exact (X.network.graphicMatroid_isLoop_iff none).symm.trans
    ((show X.network.graphicMatroid.IsLoop none ↔ Y.network.graphicMatroid.IsLoop none by rw
        [hm]).trans
      (Y.network.graphicMatroid_isLoop_iff none))

open Classical in
omit [Fintype E] [Fintype F] in
theorem whitneyElementary_substituteVirtual
    [Finite E] [Finite F] {X Y : WhitneyNetwork.{u, v} (Option E)}
    (h : WhitneyElementary.{u, v, v} (Option E) X Y)
    (R : Network W F) (a b : W)
    (hx : X.network.tail none ≠ X.network.head none) (hab : a ≠ b) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual X.network R a b)
      (whitneySubstituteVirtual Y.network R a b) (Equiv.refl (E ⊕ F)) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  have hi : (inferInstance : DecidableEq W) = Classical.decEq W := Subsingleton.elim _ _
  cases hi
  classical
  cases h with
  | removeIsolated G =>
    exact whitneySubstituteVirtual_removeIsolated_twoIsomorphic G R a b
  | identify G x y hne hc =>
    exact whitneySubstituteVirtual_identify_twoIsomorphic G R a b x y hne hc
  | split x y hne G H hs =>
    exact whitneySubstituteVirtual_split_twoIsomorphic x y hne G H R a b hs
  | twist P Q a₀ a₁ b₀ b₁ ha hb p =>
    exact whitneySubstituteVirtual_twist_twoIsomorphic P Q R a₀ a₁ b₀ b₁ a b ha hb p
  | reindexVertices G p =>
    exact whitneySubstituteVirtual_reindexVertices_twoIsomorphic G R a b p
  | reorient G m =>
    exact whitneySubstituteVirtual_reorient_twoIsomorphic G R a b hx hab m

end WhitneySubstituteVirtualElementary
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstituteVirtualClosure
universe u v w
variable {E F : Type v} {W : Type u}
variable [Fintype E] [Fintype F] [Fintype W] [DecidableEq W]

open Classical in
omit [Fintype E] [Fintype F] in
theorem whitneyEquivalent_substituteVirtual
    [Finite E] [Finite F] {X Y : WhitneyNetwork.{u, v} (Option E)}
    (h : WhitneyEquivalent.{u, v, w} (Option E) X Y)
    (R : Network W F) (a b : W)
    (hx : X.network.tail none ≠ X.network.head none) (hab : a ≠ b) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual X.network R a b)
      (whitneySubstituteVirtual Y.network R a b) (Equiv.refl (E ⊕ F)) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let S : WhitneyNetwork.{u, v} (Option E) → WhitneyNetwork.{u, v} (Option E) → Prop :=
    fun A B =>
      (A.network.tail none ≠ A.network.head none ↔
        B.network.tail none ≠ B.network.head none) ∧
      (A.network.tail none ≠ A.network.head none →
        WhitneyTwoIsomorphic (whitneySubstituteVirtual A.network R a b)
          (whitneySubstituteVirtual B.network R a b) (Equiv.refl (E ⊕ F)))
  have he : WhitneyEquivalent.{u, v, v} (Option E) X Y :=
    (whitneyEquivalent_auxUniverse_iff X Y).mp h
  have hs : S X Y := by
    apply whitneyEquivalent_minimal S _ _ he
    · refine ⟨?_, ?_, ?_⟩
      · intro A
        exact ⟨Iff.rfl, fun _ => whitneyTwoIsomorphic_refl _⟩
      · intro A B hAB
        refine ⟨hAB.1.symm, ?_⟩
        intro hb
        simpa only [Equiv.refl_symm] using
          whitneyTwoIsomorphic_symm (hAB.2 (hAB.1.mpr hb))
      · intro A B C hAB hBC
        refine ⟨hAB.1.trans hBC.1, ?_⟩
        intro ha
        simpa only [Equiv.trans_refl] using
          whitneyTwoIsomorphic_trans (hAB.2 ha) (hBC.2 (hAB.1.mp ha))
    · intro A B hAB
      refine ⟨?_, fun ha => whitneyElementary_substituteVirtual hAB R a b ha hab⟩
      exact whitneyEquivalent_virtual_nonloop_iff
        (show WhitneyEquivalent.{u, v, v} (Option E) A B from Relation.EqvGen.rel _ _ hAB)
  exact hs.2 hx

end WhitneySubstituteVirtualClosure
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstituteVirtualEdgeTransport
variable {V W E F K : Type*} [DecidableEq W]

open Classical in
theorem whitneyDeleteVirtual_reindexEdges
    (G : Network V (Option F)) (p : E ≃ F) :
    whitneyDeleteVirtual (G.reindexEdges p.optionCongr) =
      (whitneyDeleteVirtual G).reindexEdges p := by
  rfl

open Classical in
theorem whitneySubstituteVirtual_reindexEdges
    (G : Network V (Option F)) (R : Network W K) (a b : W)
    (p : E ≃ F) :
    whitneySubstituteVirtual (G.reindexEdges p.optionCongr) R a b =
      (whitneySubstituteVirtual G R a b).reindexEdges
        (Equiv.sumCongr p (Equiv.refl K)) := by
  unfold whitneySubstituteVirtual
  rw [whitneyDeleteVirtual_reindexEdges]
  exact whitneyGlue_reindex_left (whitneyDeleteVirtual G) R p
    (G.tail none) (G.head none) a b

end WhitneySubstituteVirtualEdgeTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneySubstituteVirtualGeneral
universe u z v
variable {V U : Type u} {W : Type z} {E F K : Type v}
variable [Fintype V] [Fintype U] [Fintype W]
variable [Fintype E] [Fintype F] [Fintype K]

omit [Fintype F] in
open Classical in
omit [Fintype E] [Fintype K] in
theorem whitneyTwoIsomorphic_substituteVirtual [Finite E] [Finite K]
    (G : Network V (Option E)) (H : Network U (Option F))
    (R : Network W K) (a b : W) (p : E ≃ F)
    (h : WhitneyTwoIsomorphic G H p.optionCongr)
    (hg : G.tail none ≠ G.head none) (hab : a ≠ b) :
    WhitneyTwoIsomorphic (whitneySubstituteVirtual G R a b)
      (whitneySubstituteVirtual H R a b)
      (Equiv.sumCongr p (Equiv.refl K)) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite K
  let q : ULift.{0} (Fin (Fintype.card W)) ≃ W :=
    Equiv.ulift.trans (Fintype.equivFin W).symm
  let _ : DecidableEq (ULift.{0} (Fin (Fintype.card W))) := Classical.decEq _
  let J := R.reindexVertices q
  let c := q.symm a
  let d := q.symm b
  have hcd : c ≠ d := fun he => hab (q.symm.injective he)
  have hG : (whitneyVertexRepresentative.{0} G).tail none ≠
      (whitneyVertexRepresentative.{0} G).head none := by
    unfold whitneyVertexRepresentative Network.reindexVertices
    exact fun he => hg ((Equiv.ulift.trans (Fintype.equivFin V).symm).symm.injective he)
  unfold WhitneyTwoIsomorphic at h
  have ht := whitneyEquivalent_substituteVirtual h J c d hG hcd
  change WhitneyTwoIsomorphic
    (whitneySubstituteVirtual (whitneyVertexRepresentative.{0} G) J c d)
    (whitneySubstituteVirtual ((whitneyVertexRepresentative.{0} H).reindexEdges p.optionCongr) J c
        d)
    (Equiv.refl (E ⊕ K)) at ht
  rw [whitneySubstituteVirtual_reindexEdges] at ht
  have ht := whitneyTwoIsomorphic_trans ht
    (whitneyTwoIsomorphic_reindexEdges
      (whitneySubstituteVirtual (whitneyVertexRepresentative.{0} H) J c d)
      (Equiv.sumCongr p (Equiv.refl K)))
  have hleft := whitneySubstituteVirtual_reindexVertices_twoIsomorphic G J c d
    (Equiv.ulift.trans (Fintype.equivFin V).symm : ULift.{0} (Fin (Fintype.card V)) ≃ V)
  have hright := whitneySubstituteVirtual_reindexVertices_twoIsomorphic H J c d
    (Equiv.ulift.trans (Fintype.equivFin U).symm : ULift.{0} (Fin (Fintype.card U)) ≃ U)
  have hm := whitneyTwoIsomorphic_trans hleft
    (whitneyTwoIsomorphic_trans ht (whitneyTwoIsomorphic_symm hright))
  have htransport (T : Type u) [Fintype T] {D : Type v} (N : Network T (Option D)) :
      WhitneyTwoIsomorphic (whitneySubstituteVirtual N J c d)
        (whitneySubstituteVirtual N R a b) (Equiv.refl (D ⊕ K)) := by
    unfold whitneySubstituteVirtual
    have he := whitneyGlue_vertexTransport (whitneyDeleteVirtual N) R
      (Equiv.refl T) q (N.tail none) (N.head none) c d
    have hr := whitneyTwoIsomorphic_symm
      (whitneyTwoIsomorphic_reindexVertices
        (whitneyGlue (whitneyDeleteVirtual N) R (N.tail none) (N.head none) (q c) (q d))
        (whitneyGluedVertexEquiv (Equiv.refl T) q c d))
    simp only [Equiv.refl_apply] at he
    rw [← he] at hr
    have hq₁ : q c = a := q.apply_symm_apply a
    have hq₂ : q d = b := q.apply_symm_apply b
    generalize hc : q c = a₁ at hr
    generalize hd : q d = b₁ at hr
    have ha₁ : a₁ = a := hc.symm.trans hq₁
    have hb₁ : b₁ = b := hd.symm.trans hq₂
    clear hc hd
    subst a₁
    subst b₁
    have hid : (whitneyDeleteVirtual N).reindexVertices (Equiv.refl T) = whitneyDeleteVirtual N
        := by
      rfl
    rw [hid] at hr
    simpa only [J, Equiv.refl_symm] using hr
  simpa only [Equiv.refl_trans, Equiv.trans_refl, Equiv.refl_symm] using
    whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_symm (htransport V G))
      (whitneyTwoIsomorphic_trans hm (htransport U H))

end WhitneySubstituteVirtualGeneral
end Theorie.Reseaux
namespace Theorie.Reseaux
section WhitneyAugmentedGlueTransport
universe u v
variable {A B C : Type u} {E F K : Type v}
variable [Fintype A] [Fintype B] [Fintype C]
variable [Fintype E] [Fintype F] [Fintype K]

omit [Fintype E] [Fintype F] in
open Classical in
theorem whitneyGlue_swap_twoIsomorphic
    (P : Network A E) (Q : Network B F)
    (a b : A) (c d : B) (hab : a ≠ b) (hcd : c ≠ d) :
    WhitneyTwoIsomorphic (whitneyGlue P Q a b c d)
      (whitneyGlue Q P c d a b) (Equiv.sumComm E F) := by
  apply whitneyTwoIsomorphic_of_graphicalIsomorphism _ _
    (whitneyGlueSwapEquiv a b c d hab hcd) (Equiv.sumComm E F)
  intro e
  left
  have h := whitneyGlue_swap P Q a b c d hab hcd
  constructor
  · have ht := congrArg (fun N => N.tail e) h
    rw [ht]
    exact Equiv.apply_symm_apply _ _
  · have hh := congrArg (fun N => N.head e) h
    rw [hh]
    exact Equiv.apply_symm_apply _ _

omit [Fintype F] in
open Classical in
omit [Fintype E] [Fintype K] in
theorem whitneyGlue_transport_left [Finite E] [Finite K]
    (P : Network A E) (Q : Network B F) (R : Network C K)
    (a b : A) (c d : B) (x y : C) (p : E ≃ F)
    (hab : a ≠ b) (hxy : x ≠ y)
    (h : WhitneyTwoIsomorphic (P.addPolarEdge a b)
      (Q.addPolarEdge c d) p.optionCongr) :
    WhitneyTwoIsomorphic (whitneyGlue P R a b x y)
      (whitneyGlue Q R c d x y) (Equiv.sumCongr p (Equiv.refl K)) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite K
  have ht := whitneyTwoIsomorphic_substituteVirtual
    (P.addPolarEdge a b) (Q.addPolarEdge c d) R x y p h hab hxy
  rw [whitneySubstituteVirtual_addPolarEdge,
    whitneySubstituteVirtual_addPolarEdge] at ht
  exact ht

end WhitneyAugmentedGlueTransport
end Theorie.Reseaux

namespace Theorie.Reseaux
section WhitneyAugmentedGlueComposition
universe u v
variable {A B C D : Type u} {E F K L : Type v}
variable [Fintype A] [Fintype B] [Fintype C] [Fintype D]
variable [Fintype E] [Fintype F] [Fintype K]

open Classical in
omit [Fintype E] [Fintype F] [Fintype K] in
theorem whitneyGlue_transport_both [Finite E] [Finite F] [Finite K]
    (P : Network A E) (Q : Network B F)
    (R : Network C K) (S : Network D L)
    (a b : A) (c d : B) (x y : C) (z w : D)
    (p : E ≃ F) (q : K ≃ L)
    (hab : a ≠ b) (hcd : c ≠ d) (hxy : x ≠ y) (hzw : z ≠ w)
    (hp : WhitneyTwoIsomorphic (P.addPolarEdge a b)
      (Q.addPolarEdge c d) p.optionCongr)
    (hq : WhitneyTwoIsomorphic (R.addPolarEdge x y)
      (S.addPolarEdge z w) q.optionCongr) :
    WhitneyTwoIsomorphic (whitneyGlue P R a b x y)
      (whitneyGlue Q S c d z w) (Equiv.sumCongr p q) := by
  let := Fintype.ofFinite E
  let := Fintype.ofFinite F
  let := Fintype.ofFinite K
  have h₁ := whitneyGlue_transport_left P Q R a b c d x y p hab hxy hp
  have h₂ := whitneyGlue_swap_twoIsomorphic Q R c d x y hcd hxy
  have h₃ := whitneyGlue_transport_left R S Q x y z w c d q hxy hcd hq
  have h₄ := whitneyGlue_swap_twoIsomorphic S Q z w c d hzw hcd
  have ht := whitneyTwoIsomorphic_trans
    (whitneyTwoIsomorphic_trans (whitneyTwoIsomorphic_trans h₁ h₂) h₃) h₄
  have he : (((Equiv.sumCongr p (Equiv.refl K)).trans (Equiv.sumComm F K)).trans
      (Equiv.sumCongr q (Equiv.refl F))).trans (Equiv.sumComm L F) =
        Equiv.sumCongr p q := by
    ext e
    cases e <;> rfl
  rw [he] at ht
  exact ht

end WhitneyAugmentedGlueComposition
end Theorie.Reseaux
