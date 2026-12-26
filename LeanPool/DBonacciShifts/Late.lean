/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.DBonacciShifts.MultiCut

import LeanPool.DBonacciShifts.Placement

/-!
# Comparing continuations in the same phase

A prefix ends in a phase given by its number of trailing ones. For a positive
shift s, take the first r with cut d r ≥ s. At lengths at least r, two legal
prefixes in the same phase agree after every common suffix. Some pair can be
distinguished at length r − 1.
-/

@[expose] public section

namespace Multinacci.Late

variable {d : ℕ}

/-- After a legal prefix, the final run determines which continuations are legal. -/
theorem domain (p u : List Bool) (x : ℕ) (h : legal d x p = true) :
    legal d x (p ++ u) = legal d (phase x p) u := by
  simpa only [h, Bool.true_and] using CanonicalPoint.legal_append (d := d) x p u

/-- A long suffix determines the output from the incoming phase, including undefined output. -/
theorem full (hd : 2 ≤ d) (p u : List Bool) (hp : legal d 0 p = true)
    (s : ℕ) (hs : s ≤ cut d u.length) :
    shiftedBy d s (p ++ u) =
      if legal d (phase 0 p) u then
        (block d u.length (phase 0 p) ++ stem d u.length)[value d u + s]? else none := by
  rw [shiftedBy, domain p u _ hp]
  split
  · rename_i hu
    obtain ⟨_, _, occurrence, _, address⟩ := Probes.initial hd p hp
    have window : stem d u.length ++ Probes.revMap d u.length [phase 0 p] =
        block d u.length (phase 0 p) ++ stem d u.length := by
      simpa only [Probes.revMap, List.flatMap_cons, List.flatMap_nil, List.append_nil] using
        (Probes.rev_letter (d := d) u.length (phase 0 p)).symm
    have inside : value d u + s <
        (stem d u.length ++ Probes.revMap d u.length [phase 0 p]).length := by
      rw [window, List.length_append, stem_length]
      have := in_block u (phase 0 p) hu
      omega
    rw [address u, Nat.add_assoc, ← window]
    exact Probes.read hd (Probes.single occurrence) u.length (value d u + s) inside
  · rfl

/-- The last possible distinction within one phase occurs at the cut immediately below s. -/
theorem cutoff (d s j : ℕ) (hd : 2 ≤ d) (lo : cut d j < s) (hi : s ≤ cut d (j + 1)) :
    (∀ p q u : List Bool, legal d 0 p = true → legal d 0 q = true →
      phase 0 p = phase 0 q → j < u.length →
      shiftedBy d s (p ++ u) = shiftedBy d s (q ++ u)) ∧
    (∃ p q u : List Bool, legal d 0 p = true ∧ legal d 0 q = true ∧
      phase 0 p = phase 0 q ∧ u.length = j ∧
      shiftedBy d s (p ++ u) ≠ shiftedBy d s (q ++ u)) := by
  constructor
  · intro p q u hp hq e ht
    have b : s ≤ cut d u.length := hi.trans (cut_mono ht)
    rw [full hd p u hp s b, full hd q u hq s b, e]
  · obtain ⟨u, hu, inj, _⟩ := last_split hd s j lo hi
    refine ⟨[false], [true, false], u, rfl, ?_, rfl, hu, ?_⟩
    · simp [legal, show 1 < d from hd]
    · have neq : (⟨0, by omega⟩ : Fin d) ≠ ⟨1, hd⟩ := by
        intro e
        have := congrArg Fin.val e
        contradiction
      exact mt (@inj ⟨0, by omega⟩ ⟨1, hd⟩) neq

end Multinacci.Late
