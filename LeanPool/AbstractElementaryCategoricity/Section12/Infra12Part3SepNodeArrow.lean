/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.UpperTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g6) from a node to a leaf: for a leaf η, its restriction κ to succ i and a leaf
  isomorphism j_η, the branch inclusion of the node world into the leaf world is strong, carries
  the copy of f to the copy of f, and j_η carries it on every proper face to the reference image of
  the boundary map at the node.
- excerpt: aec.tex 4718 "At a leaf, apply the induction hypothesis once more ... Obtain a full
  isomorphism j_η: C_η ≃ R_ε. Let A be the list of all reference images of the splitting tests. Its
  length is at most χ, since there were at most χ splitting nodes and each test had length at most
  σ."; 4720 "For two different leaves, use their first splitting node. The associated test has the
  same image in A on both branches, whereas its comparison with the images of f is opposite. Arrow
  preservation of diagrams carries this distinction to the leaves, and j_η preserves it in R_ε.
  Consequently the 2^ε lists j_η(f_η) lie in different orbits over A."
- note: stub (Dec 15), REPAIR OF STUB DECOMPOSITION: piece of `infra_12_3_up_separate` (count of
  leaves, count of parameters, first splitting node, transfer of a difference along strong maps,
  reading a working-scheme diagram equality at the top vertex, the node-to-leaf arrow, and the
  assembly); no hypothesis beyond `infra_12_3_up_separate`'s own.
-/
@[expose] public section

namespace AEC
section

universe u


open FirstOrder Cardinal

theorem infra_12_3_sep_node_arrow {K : AbstractElementaryClass.{u}} {D : MinimalData K} {n : ℕ}
    {L Q : Set (Finset (Fin n))} {μ : Cardinal.{u}} {tailEpsilon : Ordinal.{u}} {α β : Type u}
    {X : GeometricSystem K n L} {f : α → (X.vertex Finset.univ).carrier}
    (Tr : BranchTree K D L Q μ tailEpsilon β X f) (i : Ordinal.{u})
      (hi : Order.succ i ≤ tailEpsilon)
    (η : Set.Iio tailEpsilon → Bool) (κ : Set.Iio (Order.succ i) → Bool)
      (hκ : branchRestrict hi η = κ)
    (e : ∀ t, ((Tr.C tailEpsilon le_rfl η).vertex t).carrier ≃[K.τ]
      ((Tr.R tailEpsilon le_rfl).vertex t).carrier)
    (he : ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (x : ((Tr.C tailEpsilon le_rfl η).vertex
      s).carrier),
      e s x = (Tr.b tailEpsilon le_rfl η).onFace s hs x)
    (hec : ∀ (s t : Finset (Fin n)) (hst : s ⊆ t) (x : ((Tr.C tailEpsilon le_rfl η).vertex
      s).carrier),
      e t ((Tr.C tailEpsilon le_rfl η).le hst x) = (Tr.R tailEpsilon le_rfl).le hst (e s x)) :
    ∃ g : Language.Embedding K.τ ((Tr.C _ hi κ).vertex Finset.univ).carrier
        ((Tr.C tailEpsilon le_rfl η).vertex Finset.univ).carrier,
      K.Strong g ∧ (∀ a, g (Tr.copyF _ hi κ a) = Tr.copyF tailEpsilon le_rfl η a) ∧
      ∀ (s : Finset (Fin n)) (hs : s ≠ Finset.univ) (z : ((Tr.C _ hi κ).vertex s).carrier),
        e Finset.univ (g ((Tr.C _ hi κ).le (Finset.subset_univ s) z)) =
          (Tr.R tailEpsilon le_rfl).le (Finset.subset_univ s)
            ((Tr.incR hi le_rfl).onVertex s ((Tr.b _ hi κ).onFace s hs z)) := by
  subst hκ
  refine ⟨(Tr.incC hi le_rfl η).onVertex Finset.univ, (Tr.incC hi le_rfl η).onVertex_strong _,
    fun a => Tr.copyF_inc hi le_rfl η a, fun s hs z => ?_⟩
  have h1 : (Tr.incC hi le_rfl η).onVertex Finset.univ
      ((Tr.C _ (hi.trans le_rfl) (branchRestrict hi η)).le (Finset.subset_univ s) z) =
      (Tr.C tailEpsilon le_rfl η).le (Finset.subset_univ s) ((Tr.incC hi le_rfl η).onVertex s z) :=
    DFunLike.congr_fun ((Tr.incC hi le_rfl η).comm (Finset.subset_univ s)) z
  rw [h1, hec, he s hs, Tr.b_comm hi le_rfl η s hs z]

end
end AEC
