/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Config.Attempt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Probability.ConditionalProbability
import LeanPool.KPZDirectedLandscape.TASEP.Master.Pairing

/-! Total displacement above the initial configuration decreases by one along
every successful left move whose endpoints are both above the initial configuration. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
/-- On the reachable side of the initial configuration, the number of particle steps. -/
@[expose] def schutzDisplacement {N : ℕ} (y x : Config N) : ℕ :=
  ∑ i : Fin N, (x.val i - y.val i).toNat

open Classical in
theorem schutz_displacement_attemptLeft_add_one {N : ℕ} (y x : Config N)
    (i : Fin N) (hmoved : attemptLeft x i ≠ x)
    (hreach : ∀ j, y.val j ≤ (attemptLeft x i).val j) :
    schutzDisplacement y (attemptLeft x i) + 1 = schutzDisplacement y x := by
  let before (j : Fin N) := ((attemptLeft x i).val j - y.val j).toNat
  let after (j : Fin N) := (x.val j - y.val j).toNat
  have hupdate := tasep_attemptLeft_val_of_ne x i hmoved
  have hi := hreach i
  rw [hupdate, Function.update_self] at hi
  have hstep : before i + 1 = after i := by
    dsimp only [before, after]
    rw [hupdate, Function.update_self]
    omega
  have hrest : ∑ j ∈ Finset.univ.erase i, before j = ∑ j ∈ Finset.univ.erase i, after j := by
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [before, after]
    rw [hupdate, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  change (∑ j, before j) + 1 = ∑ j, after j
  rw [← Finset.sum_erase_add _ before (Finset.mem_univ i),
    ← Finset.sum_erase_add _ after (Finset.mem_univ i), hrest, Nat.add_assoc, hstep]

end KPZDirectedLandscape.TASEP
