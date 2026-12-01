/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryInterface

/-! # Free-group evaluation agrees with the explicit auxiliary letter fold -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The independently gated instance uses the explicit auxiliary operations,
so free-group evaluation agrees definitionally with their letter fold. -/
theorem rank_auxiliary_lift_eq_explicit_fold {m : ℕ} (n s : ℕ)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (laws : RankAuxiliaryOperationLaws m n s hOne)
    (generators : Fin m → RankAuxiliaryClass m n s) (C : FreeGroup (Fin m)) :
    let := rankAuxiliaryGroup n s hOne laws;
    FreeGroup.lift generators C =
      C.toWord.foldl (fun a x => rankAuxiliaryMul n s a
        (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) := by
  let := rankAuxiliaryGroup n s hOne laws
  have h := FreeGroup.lift_mk (f := generators) (L := C.toWord)
  rw [FreeGroup.mk_toWord, List.prod_eq_foldl, List.foldl_map] at h
  exact h

end BurnsideX.Proof
