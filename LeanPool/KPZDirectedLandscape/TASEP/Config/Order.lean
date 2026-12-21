/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Coordinates
public import Mathlib.Logic.Function.Basic
import Mathlib.Probability.ConditionalProbability

/-!
# Neighbor tests for TASEP coordinates

Changing one coordinate preserves the order exactly when the two adjacent comparisons
at that label hold. For a unit change, the comparison on the opposite side follows
from the original strict order.
-/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem strictAnti_update_iff {N : ℕ} (x : Config N) (i : Fin N) (a : ℤ) :
    StrictAnti (Function.update x.val i a) ↔
      (∀ j : Fin N, j.val + 1 = i.val → a < x.val j) ∧
      (∀ j : Fin N, i.val + 1 = j.val → x.val j < a) := by
  constructor
  · intro h
    constructor
    · intro j hj
      have hji : j < i := Fin.lt_def.mpr (by omega)
      simpa only [Function.update_self, Function.update_of_ne hji.ne] using h hji
    · intro j hj
      have hij : i < j := Fin.lt_def.mpr (by omega)
      simpa only [Function.update_self, Function.update_of_ne hij.ne.symm] using h hij
  · rintro ⟨hprev, hnext⟩
    cases N with
    | zero => exact Fin.elim0 i
    | succ N =>
      rw [Fin.strictAnti_iff_succ_lt]
      intro k
      have hk : k.castSucc < k.succ := Fin.lt_def.mpr (Nat.lt_succ_self k.val)
      by_cases hright : k.succ = i
      · have hleft : k.castSucc ≠ i := hright ▸ hk.ne
        simpa only [hright, Function.update_self, Function.update_of_ne hleft] using
          hprev k.castSucc (congrArg Fin.val hright)
      · by_cases hleft : k.castSucc = i
        · have hnextIndex : i.val + 1 = k.succ.val :=
            congrArg (fun j : Fin (N + 1) => j.val + 1) hleft.symm
          simpa only [hleft, Function.update_self, Function.update_of_ne hright] using
            hnext k.succ hnextIndex
        · simpa only [Function.update_of_ne hleft, Function.update_of_ne hright] using
            x.property hk

open Classical in
/-- Only the immediately preceding label can obstruct an increase by one. -/
theorem tasep_strictAnti_update_right_iff {N : ℕ} (x : Config N) (i : Fin N) :
    StrictAnti (Function.update x.val i (x.val i + 1)) ↔
      ∀ j : Fin N, j.val + 1 = i.val → x.val i + 1 < x.val j := by
  rw [strictAnti_update_iff]
  refine and_iff_left ?_
  intro j hj
  have hij : i < j := Fin.lt_def.mpr (by omega)
  have h := x.property hij
  omega

open Classical in
/-- Only the immediately following label can obstruct a decrease by one. -/
theorem tasep_strictAnti_update_left_iff {N : ℕ} (x : Config N) (i : Fin N) :
    StrictAnti (Function.update x.val i (x.val i - 1)) ↔
      ∀ j : Fin N, i.val + 1 = j.val → x.val j < x.val i - 1 := by
  rw [strictAnti_update_iff]
  refine and_iff_right ?_
  intro j hj
  have hji : j < i := Fin.lt_def.mpr (by omega)
  have h := x.property hji
  omega

end KPZDirectedLandscape.TASEP
