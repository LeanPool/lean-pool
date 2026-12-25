/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section12.BranchTree

/-!
- result: Lemma 12.3 (Joint boundary comparisons)
- source: source/openai-tex/build/sections/12-geometric-boundaries.tex:183-188
- step: (g3) the first splitting node of two different leaves: a stage i with succ i ≤ ε below
  which the two leaves agree and at which they differ.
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

/-- A node of length succ i is the child of its restriction to i by its value at i. -/
theorem branchSnoc_restrict {i tailEpsilon : Ordinal.{u}} (hi : Order.succ i ≤ tailEpsilon)
    (η : Set.Iio tailEpsilon → Bool) :
    branchSnoc (branchRestrict ((Order.le_succ i).trans hi) η) (η ⟨i,
      (Order.lt_succ i).trans_le hi⟩) =
      branchRestrict hi η := by
  funext x
  unfold branchSnoc branchRestrict
  split_ifs with h
  · rfl
  · have hx : x.val = i := le_antisymm (Order.lt_succ_iff.mp x.property) (not_lt.mp h)
    exact congrArg η (Subtype.ext hx.symm)

theorem infra_12_3_sep_first {tailEpsilon : Ordinal.{u}} (η1 η2 : Set.Iio tailEpsilon → Bool)
    (h : η1 ≠ η2) :
    ∃ (i : Ordinal.{u}) (hi : Order.succ i ≤ tailEpsilon),
      branchRestrict ((Order.le_succ i).trans hi) η1 = branchRestrict ((Order.le_succ i).trans
        hi) η2 ∧
      η1 ⟨i, (Order.lt_succ i).trans_le hi⟩ ≠ η2 ⟨i, (Order.lt_succ i).trans_le hi⟩ := by
  have hex : {x : Set.Iio tailEpsilon | η1 x ≠ η2 x}.Nonempty := by
    by_contra hc
    exact h (funext fun x => by
      by_contra hx
      exact hc ⟨x, hx⟩)
  obtain ⟨x, hxs, hm⟩ := WellFounded.has_min wellFounded_lt _ hex
  refine ⟨x.val, Order.succ_le_of_lt x.property, ?_, hxs⟩
  funext y
  by_contra hne
  exact hm ⟨y.val, _⟩ hne y.property

end
end AEC
