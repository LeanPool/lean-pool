/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedDivisible054SmallPart00

/-! # Candidate 23 indexed divisible 054 small public

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

private theorem candidate23IndexedDivisible054SmallAll :
    ∀ r : Fin 11, candidate23IndexedDivisible054SmallCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 2) (by decide)
  intro j
  fin_cases j
  · exact candidate23IndexedDivisible054SmallTile0
  · exact candidate23IndexedDivisible054SmallTile1

theorem candidate23IndexedDivisible054Small_universal_of_comp (r : Fin 11) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate23FullUpgradeQuadTarget
            (candidate23IndexedDivisible054SmallEntry r).target).toQuadraticForm') :
    Universal Q :=
  candidate23IndexedDivisible054SmallSound (candidate23IndexedDivisible054SmallEntry r)
    (of_decide_eq_true (candidate23IndexedDivisible054SmallAll r)) hc f hf

end Freely290
