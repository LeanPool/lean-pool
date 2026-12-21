/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Determinant2
import LeanPool.KPZDirectedLandscape.TASEP.Initial.Support
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Probability.ConditionalProbability

/-! Every permutation in the Schütz expansion meets the zero rectangle forced
by a particle behind its initial position. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace KPZDirectedLandscape.TASEP

open Classical in
private theorem schutz_perm_hits_corner {N : ℕ} (k : Fin N) (σ : Equiv.Perm (Fin N)) :
    ∃ j : Fin N, k ≤ j ∧ σ j ≤ k := by
  by_contra h
  have hmap : Set.MapsTo σ (Finset.Ici k : Set (Fin N)) (Finset.Ioi k : Set (Fin N)) := by
    intro j hj
    have hjk : k ≤ j := Finset.mem_Ici.mp (Finset.mem_coe.mp hj)
    exact Finset.mem_coe.mpr (Finset.mem_Ioi.mpr (lt_of_not_ge fun hj' => h ⟨j, hjk, hj'⟩))
  have hle := Finset.card_le_card_of_injOn σ hmap σ.injective.injOn
  have hlt : (Finset.Ioi k).card < (Finset.Ici k).card := by
    rw [Finset.Ici_eq_cons_Ioi, Finset.card_cons]
    exact Nat.lt_succ_self _
  exact (not_lt_of_ge hle) hlt

open Classical in
theorem schutzDet_eq_zero_of_lt {N : ℕ} (t : ℝ≥0) (y x : Config N) (i : Fin N)
    (hi : x.val i < y.val i) : schutzDet t y x.val = 0 := by
  have hiRev : x.val i.rev.rev < y.val i.rev.rev := by
    simpa only [Fin.rev_rev] using hi
  apply schutz_det_of_forall_perm_zero
  intro σ
  obtain ⟨j, hj, hσj⟩ := schutz_perm_hits_corner i.rev σ
  exact ⟨j, schutz_corner_entry_zero t y x hiRev hσj hj⟩

end KPZDirectedLandscape.TASEP
