/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Google Research
-/

-- Modified by Lean Pool for its module layout and pinned dependency versions.

module

/-!
# Branch-and-bound over a stored bisection tree (toolkit)

A certificate tree `BTree` records the shape of a branch-and-bound run (leaf or split). The checker
`BTree.check refine split leafOK t b` walks it: at every node the box is first *refined* (e.g. clipped by
necessary conditions of the domain), then either the leaf test is run on the refined box, or the refined box
is split in two and both children are checked. The split rule itself (axis, midpoint) is computed by the
checker, so the tree only stores one bit per node.

`BTree.check_sound`: if the checker returns `true`, every point of the initial box that lies in the domain
satisfies the goal, provided refinement keeps the domain points, splitting covers the box, and the leaf test
is sound. Generic in the box type, the point type, the domain and the goal.
-/

@[expose] public section

namespace QStab.Cert

/-- The shape of a bisection tree: `l` is a leaf, `n t₁ t₂` a split node. -/
inductive BTree where
  | l : BTree
  | n : BTree → BTree → BTree

namespace BTree

/-- Number of nodes. -/
def size : BTree → Nat
  | l => 1
  | n t₁ t₂ => size t₁ + size t₂ + 1

/-- Depth (a leaf has depth `0`). -/
def depth : BTree → Nat
  | l => 0
  | n t₁ t₂ => Nat.max (depth t₁) (depth t₂) + 1

section Check

variable {Box : Type} (refine : Box → Box) (split : Box → Box × Box) (leafOK : Box → Bool)

/-- The branch-and-bound checker. -/
def check : BTree → Box → Bool
  | l, b => leafOK (refine b)
  | n t₁ t₂, b =>
    let s := split (refine b)
    check t₁ s.1 && check t₂ s.2

/-- Soundness of the branch-and-bound checker. -/
theorem check_sound {Pt : Type} (mem : Box → Pt → Prop) (Dom Goal : Pt → Prop)
    (hrefine : ∀ b p, mem b p → Dom p → mem (refine b) p)
    (hsplit : ∀ b p, mem b p → mem (split b).1 p ∨ mem (split b).2 p)
    (hleaf : ∀ b, leafOK b = true → ∀ p, mem b p → Dom p → Goal p) :
    ∀ (t : BTree) (b : Box), check refine split leafOK t b = true →
      ∀ p, mem b p → Dom p → Goal p := by
  intro t
  induction t with
  | l =>
    intro b h p hp hD
    exact hleaf _ h p (hrefine b p hp hD) hD
  | n t₁ t₂ ih₁ ih₂ =>
    intro b h p hp hD
    simp only [check, Bool.and_eq_true] at h
    rcases hsplit _ p (hrefine b p hp hD) with h1 | h2
    · exact ih₁ _ h.1 p h1 hD
    · exact ih₂ _ h.2 p h2 hD

end Check

end BTree

end QStab.Cert
