/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

import Lean

@[expose] public section

namespace C173.Call11

/-- Any backward-closed strict-active predicate that is false at the final
endpoint has exactly one prefix cutoff (here, existence and classification). -/
theorem strict_active_cutoff (H : Nat → Prop)
    (backward : ∀ i j, i ≤ j → H j → H i) (n : Nat) (hend : ¬ H n) :
    ∃ k, k ≤ n ∧ ∀ j, H j ↔ j < k := by
  induction n with
  | zero =>
    refine ⟨0, Nat.le_refl _, fun j ↦ ?_⟩
    exact ⟨fun h ↦ False.elim (hend (backward 0 j (Nat.zero_le _) h)),
      fun h ↦ False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    by_cases h : H n
    · refine ⟨n + 1, Nat.le_refl _, fun j ↦ ⟨?_, ?_⟩⟩
      · intro hj
        by_cases hj' : j < n + 1
        · exact hj'
        · have hj'' : n + 1 ≤ j := by omega
          exact False.elim (hend (backward (n + 1) j hj'' hj))
      · intro hj
        exact backward j n (Nat.le_of_lt_succ hj) h
    · obtain ⟨k, hk, hcut⟩ := ih h
      exact ⟨k, Nat.le_trans hk (Nat.le_succ _), hcut⟩

/-- Sharp endpoint facts for the cutoff: its endpoint is inactive, and when
it is nonzero the immediately preceding cell is active. -/
theorem cutoff_neighbor {H : Nat → Prop} {k : Nat}
    (hcut : ∀ j, H j ↔ j < k) :
    ¬ H k ∧ (0 < k → H (k - 1)) := by
  constructor
  · intro h
    exact Nat.lt_irrefl k ((hcut k).1 h)
  · intro hk
    apply (hcut (k - 1)).2
    omega

/-- The active cutoff classification is unique. -/
theorem cutoff_unique {H : Nat → Prop} {k l : Nat}
    (hk : ∀ j, H j ↔ j < k) (hl : ∀ j, H j ↔ j < l) : k = l := by
  by_cases h : k < l
  · exact False.elim (Nat.lt_irrefl k ((hk k).1 ((hl k).2 h)))
  · by_cases h' : l < k
    · exact False.elim (Nat.lt_irrefl l ((hl l).1 ((hk l).2 h')))
    · omega


end C173.Call11
