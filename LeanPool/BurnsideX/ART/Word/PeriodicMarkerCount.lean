/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideART for Lean Pool.

module

public import LeanPool.BurnsideX.ART.Word.RepeatedMarkerCut
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment
public import Mathlib.Data.Finset.Max

/-! # Counting actual marker copies forbidden from one literal corridor -/

@[expose] public section

namespace ART

/-- If a corridor contains no q+1 consecutive copies of a periodic marker,
it contains at most q full marker copies at that phase, even when the
counted indices are not consecutive. The finite positions are literal. -/
theorem periodic_marker_count_le_of_forbidden_span {α : Type*}
    (block marker H word L R X corridor Y : List α)
    (hblock : block = marker ++ H) (N q : ℕ)
    (hword : word = L ++ (List.replicate N block).flatten ++ R)
    (hcorridor : word = X ++ corridor ++ Y)
    (hforbid : ¬((List.replicate q block).flatten ++ marker) <:+: corridor) :
    ((Finset.range N).filter (fun k =>
      X.length ≤ L.length + k * block.length ∧
        L.length + k * block.length + marker.length ≤ X.length + corridor.length)).card ≤ q := by
  classical
  let F := (Finset.range N).filter (fun k =>
    X.length ≤ L.length + k * block.length ∧
      L.length + k * block.length + marker.length ≤ X.length + corridor.length)
  change F.card ≤ q
  by_contra hcard
  have hF : F.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := F.exists_min_image (fun k : ℕ => k) hF
  have hfar : ∃ j ∈ F, i + q ≤ j := by
    by_contra hnone
    have hsub : F ⊆ (Finset.range q).image (fun k => i + k) := by
      intro j hj
      have hlo := hmin j hj
      have hhi : j < i + q := by
        by_contra hge
        exact hnone ⟨j, hj, by omega⟩
      exact Finset.mem_image.mpr ⟨j - i, Finset.mem_range.mpr (by omega), by omega⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.add_left_cancel h),
      Finset.card_range] at hle
    omega
  obtain ⟨j, hj, hij⟩ := hfar
  have hiData := Finset.mem_filter.mp hi
  have hjData := Finset.mem_filter.mp hj
  have hjN := Finset.mem_range.mp hjData.1
  let S := (List.replicate q block).flatten ++ marker
  let before := L ++ (List.replicate i block).flatten
  let after := H ++ (List.replicate (N - i - q - 1) block).flatten ++ R
  have hcut : word = before ++ S ++ after := by
    rw [hword]
    exact repeated_marker_cut block marker H L R hblock N i q (by omega)
  have hbefore : before.length = L.length + i * block.length := by
    simp only [before, List.length_append, PowerRemainder.length_flatten_replicate]
  have hS : S.length = q * block.length + marker.length := by
    simp only [S, List.length_append, PowerRemainder.length_flatten_replicate]
  have hsubset : S <:+: corridor := isInfix_of_literal_interval_containment
    word before S after X corridor Y hcut hcorridor
      (by rw [hbefore]; exact hiData.2.1) (by
        have hmul := Nat.mul_le_mul_right block.length hij
        rw [Nat.add_mul] at hmul
        rw [hbefore, hS]
        omega)
  exact hforbid hsubset

end ART
