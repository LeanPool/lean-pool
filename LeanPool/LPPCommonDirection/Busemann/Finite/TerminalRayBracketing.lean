/-
Copyright (c) 2026 Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian, Firas Rassoul-Agha, Timo Seppäläinen
-/
-- Modified by Lean Pool for integration with its pinned Lean and Mathlib toolchain.
module

public import LeanPool.LPPCommonDirection.Busemann.Frozen.Definitions.PassageDifferenceOnTail
import LeanPool.LPPCommonDirection.LPP_Foundations.Model.LastPassage.GradientOrder

/-!
# Ordering passage differences along an antidiagonal

Moving the terminal vertex along a fixed antidiagonal orders the two outgoing passage
differences in opposite ways. This gives the finite comparison used in the Busemann bounds of
Theorem 3.4 of arXiv:1510.00860v2.
-/

@[expose] public section

open LPPDifferentiability

namespace LPP.Busemann

/-- Moving a reachable terminal to the right on the same antidiagonal orders
both edge passage differences. The north edge has the opposite inequality.
This is the finite terminal comparison used before either countable ray limit. -/
theorem passageDifferenceOnTail_antidiagonal_order
    (ω : Environment) (x : Lattice) (i : Fin 2)
    (v w : ℕ → ℕ × ℕ) (N : ℕ)
    (hreachV : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (v n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (v n))
    (hreachW : ∀ n : ℕ, N ≤ n →
      x ≤ latticeEndpoint (w n) ∧ x + finiteEdgeStep i ≤ latticeEndpoint (w n))
    (hlevel : ∀ n, (v n).1 + (v n).2 = (w n).1 + (w n).2)
    (horder : ∀ n, (v n).1 ≤ (w n).1) :
    ∀ n : {k : ℕ // N ≤ k},
      if i = 0 then
        passageDifferenceOnTail ω x i w N hreachW n ≤
          passageDifferenceOnTail ω x i v N hreachV n
      else
        passageDifferenceOnTail ω x i v N hreachV n ≤
          passageDifferenceOnTail ω x i w N hreachW n := by
  intro n
  have hlevelZ : (latticeEndpoint (v n.val)).1 + (latticeEndpoint (v n.val)).2 =
      (latticeEndpoint (w n.val)).1 + (latticeEndpoint (w n.val)).2 := by
    change (((v n.val).1 : ℤ) + ((v n.val).2 : ℤ) =
      ((w n.val).1 : ℤ) + ((w n.val).2 : ℤ))
    exact_mod_cast hlevel n.val
  have horderZ : (latticeEndpoint (v n.val)).1 ≤ (latticeEndpoint (w n.val)).1 := by
    change ((v n.val).1 : ℤ) ≤ ((w n.val).1 : ℤ)
    exact_mod_cast horder n.val
  simpa only [passageDifferenceOnTail] using
    LPP.passage_difference_antidiagonal_order ω x i
      (latticeEndpoint (v n.val)) (latticeEndpoint (w n.val))
      (hreachV n.val n.property) (hreachW n.val n.property) hlevelZ horderZ

end LPP.Busemann
