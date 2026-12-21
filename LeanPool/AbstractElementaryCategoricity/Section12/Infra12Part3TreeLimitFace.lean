/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.StrictTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2a) the union of a coherent family of isomorphisms between two directed unions: if the
  k-th isomorphisms commute with the inclusions, they have a common extension, an isomorphism of
  the unions (well defined by injectivity and commutation, onto because every element of the second
  union comes from some level).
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


theorem infra_12_3_tree_limit_face {τ : Tau.{u}} {I : Type u} [LinearOrder I] [Nonempty I]
    {A B : I → Model τ} {U V : Model τ}
    (incA : ∀ i j : I, i ≤ j → (A i).carrier ↪[τ] (A j).carrier)
    (incB : ∀ i j : I, i ≤ j → (B i).carrier ↪[τ] (B j).carrier)
    (gA : ∀ k, (A k).carrier ↪[τ] U.carrier) (gB : ∀ k, (B k).carrier ↪[τ] V.carrier)
    (hgA : ∀ i j (h : i ≤ j) x, gA j (incA i j h x) = gA i x)
    (hgB : ∀ i j (h : i ≤ j) x, gB j (incB i j h x) = gB i x)
    (covA : ∀ y, ∃ k x, gA k x = y) (covB : ∀ y, ∃ k x, gB k x = y)
    (e : ∀ k, (A k).carrier ≃[τ] (B k).carrier)
    (he : ∀ i j (h : i ≤ j) x, e j (incA i j h x) = incB i j h (e i x)) :
    ∃ E : U.carrier ≃[τ] V.carrier, ∀ k x, E (gA k x) = gB k (e k x) := by
  classical
  choose kA xA hxA using covA
  choose kB xB hxB using covB
  have wd : ∀ k x k' x', gA k x = gA k' x' → gB k (e k x) = gB k' (e k' x') := by
    intro k x k' x' h
    have h1 : incA k (max k k') (le_max_left _ _) x = incA k' (max k k') (le_max_right _ _) x' :=
      (gA (max k k')).injective (by rw [hgA, hgA, h])
    rw [← hgB k (max k k') (le_max_left _ _), ← he, h1, he, hgB]
  have heS : ∀ i j (h : i ≤ j) y, (e j).symm (incB i j h y) = incA i j h ((e i).symm y) := by
    intro i j h y
    apply (e j).injective
    rw [he]
    simp only [FirstOrder.Language.Equiv.apply_symm_apply]
  have wd' : ∀ k y k' y', gB k y = gB k' y' →
      gA k ((e k).symm y) = gA k' ((e k').symm y') := by
    intro k y k' y' h
    have h1 : incB k (max k k') (le_max_left _ _) y = incB k' (max k k') (le_max_right _ _) y' :=
      (gB (max k k')).injective (by rw [hgB, hgB, h])
    rw [← hgA k (max k k') (le_max_left _ _), ← heS, h1, heS, hgA]
  let E : U.carrier → V.carrier := fun y => gB (kA y) (e (kA y) (xA y))
  let F : V.carrier → U.carrier := fun z => gA (kB z) ((e (kB z)).symm (xB z))
  have hE : ∀ k x, E (gA k x) = gB k (e k x) := fun k x => wd _ _ _ _ (hxA _)
  have hF : ∀ k y, F (gB k y) = gA k ((e k).symm y) := fun k y => wd' _ _ _ _ (hxB _)
  have tup : ∀ {r : ℕ} (xs : Fin r → U.carrier), ∃ j a, gA j ∘ a = xs := by
    intro r xs
    obtain ⟨j, hj⟩ := Finite.exists_le (fun i => kA (xs i))
    exact ⟨j, fun i => incA _ j (hj i) (xA (xs i)), funext fun i => by simp [hgA, hxA]⟩
  refine ⟨{
    toFun := E
    invFun := F
    left_inv := ?_
    right_inv := ?_
    map_fun' := ?_
    map_rel' := ?_ }, hE⟩
  · intro y
    change F (gB _ _) = y
    rw [hF, FirstOrder.Language.Equiv.symm_apply_apply]
    exact hxA y
  · intro z
    change E (gA _ _) = z
    rw [hE, FirstOrder.Language.Equiv.apply_symm_apply]
    exact hxB z
  · intro r fn xs
    obtain ⟨j, a, rfl⟩ := tup xs
    show E (FirstOrder.Language.Structure.funMap fn (gA j ∘ a)) =
      FirstOrder.Language.Structure.funMap fn (E ∘ gA j ∘ a)
    rw [← (gA j).map_fun, hE, (e j).map_fun, (gB j).map_fun]
    congr 1
    funext i
    simp [hE]
  · intro r rl xs
    obtain ⟨j, a, rfl⟩ := tup xs
    show FirstOrder.Language.Structure.RelMap rl (E ∘ gA j ∘ a) ↔
      FirstOrder.Language.Structure.RelMap rl (gA j ∘ a)
    have : E ∘ gA j ∘ a = gB j ∘ e j ∘ a := funext fun i => hE j (a i)
    rw [this, (gA j).map_rel, (gB j).map_rel, (e j).map_rel]

end
end AEC
