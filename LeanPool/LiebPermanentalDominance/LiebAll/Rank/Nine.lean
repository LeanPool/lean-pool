/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Certificate
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Width
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Proper
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Leaves
public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.BoundedDurfee
public import LeanPool.LiebPermanentalDominance.Lieb.Durfee.PurePeeling

/-! # Ordinary permanental dominance through Durfee rank nine -/

public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee
open scoped ComplexOrder

theorem small_widths {q r : ℕ} (hr : r = 7 ∨ r = 8) (hq : r < q) :
    (1019*r ≤ 250*q ∨ widthCheck r q = true) ∨
      ∃ D : ℕ, 0 < D ∧ Even q ∧ properCheck q r D = true ∧ fullCheck q r D = true := by
  rcases hr with rfl | rfl
  · by_cases h : q ∈ [8,10,12,14]
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl
      · exact ⟨6, by decide, by decide, proper_7_8, full_7_8⟩
      · exact ⟨6, by decide, by decide, proper_7_10, full_7_10⟩
      · exact ⟨6, by decide, by decide, proper_7_12, full_7_12⟩
      · exact ⟨6, by decide, by decide, proper_7_14, full_7_14⟩
    exact Or.inl (width_of_check (by decide) hq ordinary_7 h)
  · by_cases h : q ∈ [10,12,14,16,18]
    · right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl
      · exact ⟨5, by decide, by decide, proper_8_10, full_8_10⟩
      · exact ⟨5, by decide, by decide, proper_8_12, full_8_12⟩
      · exact ⟨6, by decide, by decide, proper_8_14, full_8_14⟩
      · exact ⟨6, by decide, by decide, proper_8_16, full_8_16⟩
      · exact ⟨6, by decide, by decide, proper_8_18, full_8_18⟩
    exact Or.inl (width_of_check (by decide) hq ordinary_8 h)

theorem height_drop_eight_nine {n r : ℕ} (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 = r + 1) (hr : r = 7 ∨ r = 8)
    (hq : r + 1 ≤ (YoungDiagram.ofPartition p).rowLen 0) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ r) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  rcases small_widths hr hq with h | ⟨D, hD, he, hp, hf⟩
  · exact width_drop p hh (by omega) hq h
  apply firstRow_height_drop_of_productCerts p hh (by omega) hq
  intro γ hc hw
  exact cert_exists hq (by omega) hD he hp hf γ hc
    (hw.trans ((YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le _)))

private theorem rank_aux {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    ∀ d : ℕ, d ≤ 9 → ∀ p : Nat.Partition n, durfeeRank p ≤ d →
        (normImmanant p A).re ≤ A.permanent.re := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd p hp
    by_cases h : durfeeRank p ≤ 7
    · exact (normImmanant_le_permanent_of_durfeeRank_le_seven n p h A hA).2.2
    have hn : 0 < n := by
      by_contra! hn
      have := (durfeeRank_eq_zero_iff p).mpr (by omega)
      omega
    obtain ⟨μ, hcol, hrows, hle⟩ := exists_durfee_core_ge hn p
    let r := durfeeRank p - 1
    have hr : r = 7 ∨ r = 8 := by unfold r; omega
    have hh : (YoungDiagram.ofPartition μ).colLen 0 = r + 1 := by unfold r; omega
    have hq := hrows 0 (by omega)
    obtain ⟨w, hw, hw1, hs, hdrop⟩ := height_drop_eight_nine μ hh hr (by omega)
    calc
      _ ≤ (normImmanant μ A).re := hle A hA
      _ ≤ ∑ ν, w ν * (normImmanant ν A).re := hdrop A hA
      _ ≤ ∑ ν, w ν * A.permanent.re := by
        refine Finset.sum_le_sum fun ν _ => ?_
        by_cases h0 : w ν = 0
        · simp only [h0, zero_mul, le_refl]
        exact mul_le_mul_of_nonneg_left
          (ih r (by omega) (by omega) ν ((durfeeRank_le_colLen ν).trans (hs ν h0))) (hw ν)
      _ = A.permanent.re := by rw [← Finset.sum_mul, hw1, one_mul]

theorem normImmanant_le_permanent_of_durfeeRank_le_nine
    (n : ℕ) (p : Nat.Partition n) (hp : partitionDurfeeRank p ≤ 9)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  refine ⟨normImmanant_im_eq_zero_of_posSemidef p hA, ?_, rank_aux A hA 9 le_rfl p hp⟩
  have h := normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
  rwa [normImmanant_indiscrete] at h

theorem normImmanant_le_permanent_of_le_99
    (n : ℕ) (hn : n ≤ 99) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (p : Nat.Partition n) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  apply normImmanant_le_permanent_of_durfeeRank_le_nine n p _ A hA
  change durfeeRank p ≤ 9
  have := durfeeRank_sq_le p
  nlinarith

end LiebAll.Rank
