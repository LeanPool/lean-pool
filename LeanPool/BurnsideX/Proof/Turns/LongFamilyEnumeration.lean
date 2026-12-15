/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OrderedEnumeration
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # The full ordered family used by certification in a μ-bounded word -/


@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Enumerate every maximal occurrence of at least 78 periods and choose
its aligned root. The μ-bound supplies the upper endpoint n−122 for the
entire family. Repetition counts remain existential witnesses. -/
theorem exists_ordered_mu_rank_family {m : ℕ} (n r : ℕ) (hn : 491 ≤ n) (hr : 0 < r)
    (A : FreeGroup (Fin m)) (hbounded : ¬HasLargeRankPower n r ((n : ℚ) - 122) A) :
    ∃ N : ℕ,
    ∃ occ : Fin N → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ roots : Fin N → FreeGroup (Fin m),
      StrictMono (fun i => (occ i).1.length) ∧
      (∀ i, IsMaximalRankOccurrence n r A (occ i).1 (occ i).2.1 (occ i).2.2 ∧
        roots i ^ n ∈ relators n r ∧ ∃ K : ℕ,
          (occ i).2.1 <+: (List.replicate K (roots i).toWord).flatten ∧
          78 * (roots i).toWord.length ≤ (occ i).2.1.length ∧
          (occ i).2.1.length ≤ (n - 122) * (roots i).toWord.length) ∧
      Set.range occ = {t | IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2 ∧
        ∃ a : FreeGroup (Fin m), a ^ n ∈ relators n r ∧ ∃ K : ℕ,
          t.2.1 <+: (List.replicate K a.toWord).flatten ∧ 78 * a.toWord.length ≤ t.2.1.length} := by
  have hFloor : 491 ≤ n → 0 < n := Nat.le_trans (show 0 < 491 from Nat.zero_lt_succ 490)
  let S := {t : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) |
    IsMaximalRankOccurrence n r A t.1 t.2.1 t.2.2 ∧
      ∃ a : FreeGroup (Fin m), a ^ n ∈ relators n r ∧ ∃ K : ℕ,
        t.2.1 <+: (List.replicate K a.toWord).flatten ∧ 78 * a.toWord.length ≤ t.2.1.length}
  obtain ⟨N, occ, hmem, hordered, hrange⟩ := exists_ordered_maximal_rank_enumeration
    n r A S (fun _ ht => ht.1)
  have hpoint : ∀ i : Fin N, ∃ a : FreeGroup (Fin m), a ^ n ∈ relators n r ∧ ∃ K : ℕ,
      (occ i).2.1 <+: (List.replicate K a.toWord).flatten ∧
        78 * a.toWord.length ≤ (occ i).2.1.length := fun i => (hmem i).2
  choose roots hroots using hpoint
  refine ⟨N, occ, roots, hordered, ?_, hrange⟩
  intro i
  obtain ⟨hrel, K, hperiod, hlo⟩ := hroots i
  have hupper := ((hmem i).1).length_le_of_not_hasLargeRankPower n r (hFloor hn) hr
    ((n : ℚ) - 122) A (occ i).1 (occ i).2.1 (occ i).2.2 (roots i) hrel K hperiod hbounded
  have hcast : ((n - 122 : ℕ) : ℚ) = (n : ℚ) - 122 := by
    exact Nat.cast_sub ((Nat.le_add_right 122 369).trans hn)
  rw [← hcast] at hupper
  exact ⟨(hmem i).1, hrel, K, hperiod, hlo, by exact_mod_cast hupper⟩

end BurnsideX.Proof
