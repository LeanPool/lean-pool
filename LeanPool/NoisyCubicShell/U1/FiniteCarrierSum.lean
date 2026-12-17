/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

/-! # Invariance of a sum under a choice of enumeration -/

@[expose] public section

namespace U1

/-- Two finite enumerations of a complete carrier give the same sum. -/
theorem sum_univ_with_fintype (A : Type*) {B : Type*} [AddCommMonoid B]
    (i j : Fintype A) (f : A → B) :
    @Finset.sum A B _ (@Finset.univ A i) f = @Finset.sum A B _ (@Finset.univ A j) f :=
  congrArg (fun k => @Finset.sum A B _ (@Finset.univ A k) f) (Subsingleton.elim i j)

end U1
