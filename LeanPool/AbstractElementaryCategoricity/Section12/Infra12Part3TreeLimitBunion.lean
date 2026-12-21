/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeLimitFace

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2b) the union of the boundary maps: for a coherent chain of boundary isomorphisms b_k :
  Z_k ≅ W_k (proper faces) commuting with the inclusions, and unions U of the Z_k and V of the W_k
  (covered by the images), there is a prescribed boundary isomorphism U ≅ V extending every b_k
  (face by face from (t2a); strong as an isomorphism out of a member of K; commuting with the face
  inclusions because each b_k does).
- excerpt: aec.tex 4716 "At a limit i ≤ ε, take unions along each branch and in the reference
  chain. The lower-dimensional working scheme has the chain and common-upper-bound properties, and
  these unions have size µ. The coherent boundary maps have unions which are onto the reference
  boundary: each previous reference vertex was already the image of the corresponding branch
  vertex. Thus the invariant persists."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_tree_limit` (the union of
  compatible isomorphisms on one face `infra_12_3_tree_limit_face`, the union of the boundary maps
  `infra_12_3_tree_limit_bunion`, the union along each branch `infra_12_3_tree_limit_branch`, the
  union of the reference chain `infra_12_3_tree_limit_ref`, and the assembly); no hypothesis beyond
  `infra_12_3_tree_limit`'s own (the general lemmas need only the data they are applied to).
-/
@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal


theorem infra_12_3_tree_limit_bunion (K : AbstractElementaryClass.{u}) {n : ℕ}
    {L : Set (Finset (Fin n))} {I : Type u} [LinearOrder I] [Nonempty I]
    {Z W : I → GeometricSystem K n L} {U V : GeometricSystem K n L}
    (incZ : ∀ i j : I, i ≤ j → GeometricArrow K (Z i) (Z j))
    (incW : ∀ i j : I, i ≤ j → GeometricArrow K (W i) (W j))
    (gZ : ∀ k, GeometricArrow K (Z k) U) (gW : ∀ k, GeometricArrow K (W k) V)
    (hgZ : ∀ i j (h : i ≤ j) t x, (gZ j).onVertex t ((incZ i j h).onVertex t x) =
      (gZ i).onVertex t x)
    (hgW : ∀ i j (h : i ≤ j) t x, (gW j).onVertex t ((incW i j h).onVertex t x) =
      (gW i).onVertex t x)
    (covZ : ∀ t (y : (U.vertex t).carrier), ∃ k x, (gZ k).onVertex t x = y)
    (covW : ∀ t (y : (V.vertex t).carrier), ∃ k x, (gW k).onVertex t x = y)
    (b : ∀ k, PrescribedBoundaryIso K (Z k) (W k))
    (hb : ∀ i j (h : i ≤ j) (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      (b j).onFace s hs ((incZ i j h).onVertex s x) = (incW i j h).onVertex s ((b i).onFace s hs
        x)) :
    ∃ B : PrescribedBoundaryIso K U V, ∀ k (s : Finset (Fin n)) (hs : s ≠ Finset.univ) x,
      B.onFace s hs ((gZ k).onVertex s x) = (gW k).onVertex s ((b k).onFace s hs x) := by
  classical
  have hface : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ),
      ∃ E : (U.vertex s).carrier ≃[K.τ] (V.vertex s).carrier,
        ∀ k x, E ((gZ k).onVertex s x) = (gW k).onVertex s ((b k).onFace s hs x) := fun s hs =>
    infra_12_3_tree_limit_face (A := fun k => (Z k).vertex s) (B := fun k => (W k).vertex s)
      (fun i j h => (incZ i j h).onVertex s) (fun i j h => (incW i j h).onVertex s)
      (fun k => (gZ k).onVertex s) (fun k => (gW k).onVertex s)
      (fun i j h x => hgZ i j h s x) (fun i j h x => hgW i j h s x) (covZ s) (covW s)
      (fun k => (b k).onFace s hs) (fun i j h x => hb i j h s hs x)
  choose E hE using hface
  refine ⟨{
    onFace := E
    onFace_strong := fun s hs => strong_of_equiv K (E s hs) (U.inK s)
    comm := ?_ }, fun k s hs x => hE s hs k x⟩
  intro s t hs ht hst
  ext y
  obtain ⟨k, x, rfl⟩ := covZ s y
  have h1 := DFunLike.congr_fun ((gZ k).comm hst) x
  have h2 := DFunLike.congr_fun ((b k).comm s t hs ht hst) x
  have h3 := DFunLike.congr_fun ((gW k).comm hst) ((b k).onFace s hs x)
  simp only [FirstOrder.Language.Embedding.comp_apply] at h1 h2 h3 ⊢
  rw [← h1]
  erw [hE, hE]
  rw [← h3]
  exact congrArg _ h2

end
end AEC
