/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import Mathlib.ModelTheory.Basic

/-!
# Lemma 8.3: the mark as designated terms

The prescription fixes the arity `n` of the mark (`Pr.arity : idx ≃ Fin n`), so the mark is
named by `n` constant symbols.  A set containing the mark values is closed under them, and the
constants realize the mark.
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language Cardinal

namespace AEC
namespace Mark83

/-- `n` mark constants. -/
def markLang (n : ℕ) : Language.{u, u} where
  Functions k := {_i : ULift.{u} (Fin n) // k = 0}
  Relations _ := PEmpty


end Mark83
end AEC
