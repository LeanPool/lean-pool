/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.BinaryThreeWeight.Dispatch

/-!
# Splitting a list of packet tests

A sweep checks the length before zipping packets with tests. Equal lengths on each side of a
cut let us concatenate the zipped lists without dropping any unmatched elements.
-/

@[expose] public section

namespace LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check

/-- Splitting the two lists at a common index preserves every packet and its test. -/
theorem sweepParts (n : ℕ) {s : ℤ} {ps : List Packet} {ts : List Test}
    (hpre : sweep s (ps.take n) (ts.take n) = true)
    (hpost : sweep s (ps.drop n) (ts.drop n) = true) : sweep s ps ts = true := by
  have joinProof {p q : List Packet} {u v : List Test}
      (hp : sweep s p u = true) (hq : sweep s q v = true) :
      sweep s (p ++ q) (u ++ v) = true := by
    unfold sweep at hp hq ⊢
    obtain ⟨leftLength, leftTests⟩ := Bool.and_eq_true_iff.mp hp
    obtain ⟨rightLength, rightTests⟩ := Bool.and_eq_true_iff.mp hq
    have len : p.length = u.length := of_decide_eq_true leftLength
    refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, ?_⟩
    · rw [List.length_append, List.length_append, len, of_decide_eq_true rightLength]
    · rw [List.zip_append len, List.all_append]
      exact Bool.and_eq_true_iff.mpr ⟨leftTests, rightTests⟩
  have both := joinProof hpre hpost
  rw [List.take_append_drop, List.take_append_drop] at both
  exact both

end LeanPool.BinaryThreeWeight.Unrestricted.Joint.Check
