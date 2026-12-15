/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.Inverse
public import Mathlib.Order.Interval.Finset.Nat

/-! # The omitted endpoint in a reflected marked period window

The actual word cuts and signed-family reflection remain in the caller.
This unit only identifies the same positive-index marker positions and
uses the full phase count to exclude the one omitted endpoint marker.
-/

@[expose] public section

namespace ART

/-- The positive-index original markers are exactly the markers in the
`M - 1` reflected prefix window. The literal endpoints of each marker sum
to the total word length; no endpoint-copy loss is charged twice. -/
theorem reflected_periodic_marker_card_eq_erase_zero
    (total pre post block marker gap M low high : ℕ)
    (hTotal : total = pre + M * block + post)
    (hBlock : marker + gap = block)
    (hLow : low ≤ total) (hHigh : high ≤ total) :
    (((Finset.range M).filter (fun k =>
      low ≤ pre + k * block ∧ pre + k * block + marker ≤ high)).erase 0).card =
    ((Finset.range (M - 1)).filter (fun k =>
      total - high ≤ post + gap + k * block ∧
        post + gap + k * block + marker ≤ total - low)).card := by
  classical
  apply Finset.card_bij (fun k _ => M - 1 - k)
  · intro k hk
    have hkData := Finset.mem_erase.mp hk
    have hkFilter := Finset.mem_filter.mp hkData.2
    have hkRange := Finset.mem_range.mp hkFilter.1
    have hSum : (M - 1 - k) + k + 1 = M := by omega
    have hMul := congrArg (fun t => t * block) hSum
    simp only [Nat.add_mul, Nat.one_mul] at hMul
    have hPosition : post + gap + (M - 1 - k) * block +
        (pre + k * block + marker) = total := by omega
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    constructor <;> omega
  · intro k hk l hl hEq
    have hkRange := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).1
    have hlRange := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hl).2).1
    omega
  · intro k hk
    have hkFilter := Finset.mem_filter.mp hk
    have hkRange := Finset.mem_range.mp hkFilter.1
    have hSum : (M - 1 - k) + k + 1 = M := by omega
    have hMul := congrArg (fun t => t * block) hSum
    simp only [Nat.add_mul, Nat.one_mul] at hMul
    have hPosition : post + gap + k * block +
        (pre + (M - 1 - k) * block + marker) = total := by omega
    refine ⟨M - 1 - k, Finset.mem_erase.mpr ⟨by omega, ?_⟩, by omega⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
    constructor <;> omega

/-- A sufficiently long count in the same global phase rules out the
omitted original index zero being in the right corridor. Thus the bounded
reflected prefix count is the exact right-corridor bound, without `+ 1`. -/
theorem periodic_right_marker_card_le_of_reflected_prefix_bound
    (total pre post block marker gap M low high centralLow bound : ℕ)
    (hTotal : total = pre + M * block + post)
    (hBlock : marker + gap = block)
    (hLow : low ≤ total) (hHigh : high ≤ total)
    (_hMarker : 0 < marker)
    (hReflected : ((Finset.range (M - 1)).filter (fun k =>
      total - high ≤ post + gap + k * block ∧
        post + gap + k * block + marker ≤ total - low)).card ≤ bound)
    (hGlobal : bound + 2 ≤ ((Finset.range M).filter (fun k =>
      centralLow ≤ pre + k * block ∧ pre + k * block + marker ≤ high)).card) :
    ((Finset.range M).filter (fun k =>
      low ≤ pre + k * block ∧ pre + k * block + marker ≤ high)).card ≤ bound := by
  classical
  let right := (Finset.range M).filter (fun k =>
    low ≤ pre + k * block ∧ pre + k * block + marker ≤ high)
  let central := (Finset.range M).filter (fun k =>
    centralLow ≤ pre + k * block ∧ pre + k * block + marker ≤ high)
  have hErase : (right.erase 0).card ≤ bound :=
    (reflected_periodic_marker_card_eq_erase_zero total pre post block marker gap M low high
      hTotal hBlock hLow hHigh).le.trans hReflected
  have hZero : 0 ∉ right := by
    intro hMem
    have hZeroData := (Finset.mem_filter.mp hMem).2
    simp only [Nat.zero_mul, Nat.add_zero] at hZeroData
    have hSubset : central ⊆ right := by
      intro k hk
      have hData := Finset.mem_filter.mp hk
      exact Finset.mem_filter.mpr ⟨hData.1, by constructor <;> omega⟩
    have hCard := Finset.card_le_card hSubset
    have hEraseCard := Finset.card_erase_add_one hMem
    change bound + 2 ≤ central.card at hGlobal
    omega
  simpa only [Finset.erase_eq_of_notMem hZero] using hErase

/-- Reflecting `M` marked periods gives `M - 1` complete marked prefix
periods, plus the actual final marker. The surrounding cuts are retained
literally, including the discarded index-zero marker. -/
theorem invRev_marked_power_prefix_window {α : Type*}
    (P Q marker gap : List (α × Bool)) (M : ℕ) (hM : 1 ≤ M) :
    FreeGroup.invRev (P ++ (List.replicate M (marker ++ gap)).flatten ++ Q) =
      (FreeGroup.invRev Q ++ FreeGroup.invRev gap) ++
        (List.replicate (M - 1) (FreeGroup.invRev marker ++ FreeGroup.invRev gap)).flatten ++
          (FreeGroup.invRev marker ++ FreeGroup.invRev P) := by
  have hCycle (k : ℕ) :
      (List.replicate (k + 1) (FreeGroup.invRev gap ++ FreeGroup.invRev marker)).flatten =
        FreeGroup.invRev gap ++
          (List.replicate k (FreeGroup.invRev marker ++ FreeGroup.invRev gap)).flatten ++
            FreeGroup.invRev marker := by
    induction k with
    | zero => simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, ih]
      simp only [List.replicate_succ, List.flatten_cons, List.append_assoc]
  have hRep : (List.replicate M (FreeGroup.invRev gap ++ FreeGroup.invRev marker)).flatten =
      FreeGroup.invRev gap ++
        (List.replicate (M - 1) (FreeGroup.invRev marker ++ FreeGroup.invRev gap)).flatten ++
          FreeGroup.invRev marker := by
    simpa only [Nat.sub_add_cancel hM] using hCycle (M - 1)
  simp only [FreeGroup.invRev_append, invRev_flatten_replicate]
  rw [hRep]
  simp only [List.append_assoc]

end ART
