/-
Copyright (c) 2026 Chang Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chang Su
-/

/- Adapted for Lean Pool from Freely290 v1.0.0. -/

module

public import LeanPool.Freely290.Candidate23IndexedDivisible154SmallPart00

/-! # Candidate 23 indexed divisible 154 small public

Finite checks and representation data for escalation candidate 23.
-/


@[expose] public section
namespace Freely290

private theorem candidate23IndexedDivisible154SmallAll :
    ∀ r : Fin 1, candidate23IndexedDivisible154SmallCheck r = true :=
  by
  apply forall_fin_of_bool_tiles (depth := 3) (count := 1) (by decide)
  intro j
  fin_cases j
  · exact candidate23IndexedDivisible154SmallTile0

theorem candidate23IndexedDivisible154Small_universal_of_comp (r : Fin 1) {M : Type*}
    [AddCommGroup M] {Q : QuadraticForm ℤ M} (hc : Checks Q critical)
    (f : (Fin 4 → ℤ) →ₗ[ℤ] M)
    (hf :
      Q.comp f =
        (candidate23FullUpgradeQuadTarget
            (candidate23IndexedDivisible154SmallEntry r).target).toQuadraticForm') :
    Universal Q :=
  candidate23IndexedDivisible154SmallSound (candidate23IndexedDivisible154SmallEntry r)
    (of_decide_eq_true (candidate23IndexedDivisible154SmallAll r)) hc f hf

end Freely290
