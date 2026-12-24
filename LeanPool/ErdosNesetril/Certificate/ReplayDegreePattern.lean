/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayWitnessApplications

/-! Reconstruct the original pattern of a degree identity from its numeric data
once the minimum graph mask is known. -/

@[expose] public section

namespace EN.Certificate

local notation "pairIndex" => LabelledPattern.pairIndex

/-- Check local admissibility and the key comparison within the stabilizer. -/
def replayValidAt {n : Fin 6} (T : LabelledPattern (n.val + 2)) : Bool :=
  decide (n.val + 2 + (List.ofFn fun i => (T.leaves i).val).sum ≤ 7 ∧
    (graphFromMask (n.val + 2) T.mask.val).Connected ∧
    T.firstMark.1 < T.firstMark.2 ∧ T.adjacent T.firstMark.1 T.firstMark.2 = true ∧
    T.secondMark.1 < T.secondMark.2 ∧ T.adjacent T.secondMark.1 T.secondMark.2 = true ∧
    pairIndex T.firstMark.1 T.firstMark.2 ≤ pairIndex T.secondMark.1 T.secondMark.2) &&
    (compactStabilizer T.mask).all (fun p => decide
      (keyWithMask T T.mask (Equiv.refl _) ≤ compactKey T p))

theorem replayValidAt_iff {n : Fin 6} (T : LabelledPattern (n.val + 2))
    (hmin : ∀ p, T.mask ≤ permuteMask T.mask p) :
    replayValidAt T = true ↔ T.valid := by
  unfold replayValidAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.sum_ofFn, maskGraph_connected,
    compactStabilizer, fastStabilizer_eq, List.all_eq_true, List.mem_map, forall_exists_index]
  constructor
  · rintro ⟨⟨hsize, hconn, hp, ha, hq, hb, hmarks⟩, hkey⟩
    refine ⟨hsize, hconn, hp, ha, hq, hb, hmarks, min_key_of_stabilizer T hmin (fun p hp => ?_)⟩
    exact (keyOnStabilizer_iff T p hp).mp
      (by simpa only [compactKey_eq, decide_eq_true_eq] using hkey (compactAction p) p ⟨hp, rfl⟩)
  · rintro ⟨hsize, hconn, hp, ha, hq, hb, hmarks, hkey⟩
    refine ⟨⟨hsize, hconn, hp, ha, hq, hb, hmarks⟩, fun a p ⟨hp, he⟩ => ?_⟩
    subst a
    rw [compactKey_eq]
    exact (keyOnStabilizer_iff T p hp).mpr (hkey p)

/-- Attach the proof of admissibility to the canonical data. -/
def replayPatternAt (n : Fin 6) (label : ReplayLabel)
    (hmin : ∀ p, (label.toLabel n).mask ≤ permuteMask (label.toLabel n).mask p)
    (hvalid : replayValidAt (label.toLabel n) = true) : Pattern :=
  ⟨⟨n, label.toLabel n⟩, (replayValidAt_iff _ hmin).mp hvalid⟩

end EN.Certificate
