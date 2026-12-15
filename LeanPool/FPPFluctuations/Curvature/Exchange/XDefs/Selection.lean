/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.XDefs.Basic

/-! Dyadic spacing of the selected list. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem pickedRadius_dyadic_step {h₀ : ℝ} {k a b : ℕ}
    (ha : a ∈ markRadii h₀ k) (hb : b ∈ markRadii h₀ k) (hab : b < a) : 2 * b ≤ a := by
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp ha).1
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hb).1
  have hji : j < i := by
    by_contra! h
    exact (not_le_of_gt hab) (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) h))
  calc
    2 * (2 ^ j * k ^ 19) = 2 ^ (j + 1) * k ^ 19 := by simp only [pow_succ, Nat.mul_left_comm,
      Nat.mul_assoc]
    _ ≤ 2 ^ i * k ^ 19 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hji)

private theorem pickedRadius_getElem_gap (h₀ : ℝ) (k : ℕ) {i : ℕ} (d : ℕ)
    (hj : i + d < (sortedRadii h₀ k).length) :
    2 ^ d * (sortedRadii h₀ k)[i + d] ≤ getElem (sortedRadii h₀ k) i (by omega) := by
  have hn := Finset.sort_nodup (r := fun a b : ℕ => b ≤ a) (markRadii h₀ k)
  have hs := Finset.pairwise_sort (r := fun a b : ℕ => b ≤ a) (markRadii h₀ k)
  induction d with
  | zero => simp
  | succ d ih =>
    have hd : i + d < (sortedRadii h₀ k).length := by omega
    have hlt : (sortedRadii h₀ k)[i + (d + 1)] < (sortedRadii h₀ k)[i + d] := by
      exact lt_of_le_of_ne (List.pairwise_iff_getElem.mp hs _ _ hd hj (by omega))
        (fun he => (List.pairwise_iff_getElem.mp (List.nodup_iff_pairwise_ne.mp hn) _ _ hd hj
          (by omega)) he.symm)
    have hmem {j : ℕ} (h : j < (sortedRadii h₀ k).length) :
        (sortedRadii h₀ k)[j] ∈ markRadii h₀ k :=
      (Finset.mem_sort _).mp (List.getElem_mem h)
    have hstep := pickedRadius_dyadic_step (hmem hd) (hmem hj) hlt
    rw [pow_succ, Nat.mul_assoc]
    exact (Nat.mul_le_mul_left _ hstep).trans (ih hd)

/-- The picked list is decreasing with ratio at least `2^B` and lies in `𝒟` (pl:5133). -/
theorem pickedRadius_spec (h₀ : ℝ) (k B : ℕ) (s : Fin (listLength h₀ k B) → Fin B) :
    (∀ j < listLength h₀ k B, pickedRadius h₀ k B s j ∈ markRadii h₀ k) ∧
    ∀ j, j + 1 < listLength h₀ k B →
      2 ^ B * pickedRadius h₀ k B s (j + 1) ≤ pickedRadius h₀ k B s j := by
  have hp (j : Fin (listLength h₀ k B)) : blockPick B s j < (sortedRadii h₀ k).length := by
    have hcard : 2 * B * listLength h₀ k B ≤ (markRadii h₀ k).card := by
      rw [listLength, Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    exact (blockPick_lt B s j).trans_le (by simpa only [sortedRadii, Finset.length_sort] using
      hcard)
  have hget (j : ℕ) (hj : j < listLength h₀ k B) :
      pickedRadius h₀ k B s j = getElem (sortedRadii h₀ k) (blockPick B s ⟨j, hj⟩) (hp _) := by
    rw [pickedRadius, dite_eq_left hj]
    exact (List.getElem_eq_getD 0).symm
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hget j hj]
    exact (Finset.mem_sort _).mp (List.getElem_mem _)
  · have hi : j < listLength h₀ k B := by omega
    rw [hget j hi, hget (j + 1) hj]
    let a := blockPick B s ⟨j, hi⟩
    let b := blockPick B s ⟨j + 1, hj⟩
    have hab : a + B < b := add_lt_blockPick B s (show (⟨j, hi⟩ : Fin _) < ⟨j + 1, hj⟩ by
      exact Nat.lt_succ_self j)
    have he : a + (b - a) = b := by omega
    have hb : b < (sortedRadii h₀ k).length := hp ⟨j + 1, hj⟩
    have hidx : a + (b - a) < (sortedRadii h₀ k).length := he.symm ▸ hb
    have hgap := pickedRadius_getElem_gap h₀ k (i := a) (b - a) hidx
    simp only [he] at hgap
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (show B ≤
      b - a by omega))).trans hgap

end FPPCurvature
