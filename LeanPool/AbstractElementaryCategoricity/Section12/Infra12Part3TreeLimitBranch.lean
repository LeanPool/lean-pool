/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.Infra12Part3TreeLimitBunion

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:172-178
- step: (t2c) the union along a branch η of length ℓ: the branch worlds C_{η↾i} (i < ℓ, indexed by
  ℓ.ToType) with the coherent inclusions of the stage have a pointed uniform union (the chain-union
  property; fewer than μ levels since ℓ.card < µ).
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


theorem infra_12_3_tree_limit_branch (K : AbstractElementaryClass.{u}) (D : MinimalData K)
    (SD : StableDiagram K) {m : ℕ} {L Q : Set (Finset (Fin m))} {μ : Cardinal.{u}}
    {α β : Type u} {X : GeometricSystem K m L} {PX : X.IsPointed D}
    {f : α → (X.vertex Finset.univ).carrier} (hlim : ChainUnionAt D m L μ)
    {ℓ : Ordinal.{u}} (T : StrictTree K D SD L Q μ ℓ β X PX f) (hℓ : Order.IsSuccLimit ℓ)
    (hcard : ℓ.card < μ) (η : Set.Iio ℓ → Bool) :
    ∃ (U : GeometricSystem K m L) (PU : U.IsPointed D) (_ : U.UniformAt μ)
      (g : ∀ k : ℓ.ToType, GeometricArrow K (T.branchC η k) U),
      (∀ k, (g k).IsPointed (T.branchPC η k) PU) ∧
      (∀ k k' (h : k ≤ k') t x, (g k').onVertex t ((T.branchInc η h).onVertex t x) =
        (g k).onVertex t x) ∧
      ∀ t (y : (U.vertex t).carrier), ∃ k x, (g k).onVertex t x = y := by
  have hℓ0 : (0 : Ordinal.{u}) < ℓ := pos_iff_ne_zero.2 hℓ.ne_bot
  have : Nonempty ℓ.ToType := ⟨Ordinal.ToType.mk ⟨0, hℓ0⟩⟩
  have hI : #ℓ.ToType < μ := by rw [Cardinal.mk_toType]; exact hcard
  exact hlim ℓ.ToType hI (T.branchC η) (T.branchPC η)
    (fun k => T.C_uniform _ _ _) (fun i j h => T.branchInc η h)
    (fun i j h => T.incC_pointed _ _ _)
    (fun i j k hij hjk t x => T.incC_comp (limIdx_le hij) (limIdx_le hjk) (limIdx_lt k)
      (branchRestrict (limIdx_lt k).le η) t x)

end
end AEC
