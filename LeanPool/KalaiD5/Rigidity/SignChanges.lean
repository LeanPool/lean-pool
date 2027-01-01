/-
Copyright (c) 2026 Jesús A. De Loera and coauthors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesús A. De Loera, Ethan Fang, Shengtao Guo, Junwei Lu et al.
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card

/-!
# Cyclic sign changes

The cyclic sign-change count `cyclicSignChanges` of a sign pattern, used in the local sign lemma.

Signs take values in `Bool`, and `i + 1` is the cyclic successor in `Fin n`.
-/

@[expose] public section

namespace KalaiD5

/-- The number `ch(s)` of cyclic sign changes of `s : Fin n → Bool`: the number of indices `i`
with `s i ≠ s (i + 1)`, where `i + 1` is the cyclic successor in `Fin n`. -/
def cyclicSignChanges {n : ℕ} [NeZero n] (s : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => s i ≠ s (i + 1))).card

end KalaiD5
