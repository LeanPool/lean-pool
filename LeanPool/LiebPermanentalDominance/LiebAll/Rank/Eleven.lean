/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Ten
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.OddPayment
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveProof
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Higher
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Sixteen
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Fourteen
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Shorter
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WideEleven
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CapCertificate

/-! # Height eleven and dominance through order 143 -/

public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee
open scoped ComplexOrder

theorem height_drop_eleven {n : ℕ} (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 = 11)
    (hq : 11 ≤ (YoungDiagram.ofPartition p).rowLen 0) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ 10) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  set q := (YoungDiagram.ofPartition p).rowLen 0
  have hb := (YoungDiagram.ofPartition p).rowLen_anti 0 1 (Nat.zero_le _)
  by_cases hex : q = 12
  · apply firstRow_height_drop_of_sectorBound p hh (by decide : 1 ≤ 10) hq
    intro s m h γ hc hw
    exact twelve_sector_bound (hex.symm.trans h) γ hc ((hw.trans hb).trans hex.le)
  by_cases ho : q = 11 ∨ q = 13
  · apply firstRow_height_drop_of_sectorBound p hh (by decide : 1 ≤ 10) hq
    intro s n h γ hc hw
    exact odd_sector_bound ho h γ hc (hw.trans hb)
  by_cases he : q ∈ [14,16,18,20,22,24,26]
  · apply firstRow_height_drop_of_productCerts p hh (by decide : 1 ≤ 10) hq
    intro γ hc hw
    have hw' : γ.rowLen 0 ≤ q := hw.trans hb
    change ∃ cert : ProductTypeCert q, ProductTypeCertValid q 10 γ cert
    clear_value q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | h | h | rfl | rfl
    · exact fourteen γ hc hw'
    · exact sixteen γ hc hw'
    · exact eighteen γ hc hw'
    · exact two_caps (Or.inl h) γ hc hw'
    · exact two_caps (Or.inr h) γ hc hw'
    · exact cert_exists hq (by decide) (by decide) (by decide) proper_10_24 full_10_24 γ hc hw'
    · exact cert_exists hq (by decide) (by decide) (by decide) proper_10_26 full_10_26 γ hc hw'
  apply firstRow_height_drop_of_binomial_test n 10 p hh (by decide) hq
  apply screen_sound (by decide) (by decide) hq hb screen_ten
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he ⊢
  grind

theorem normImmanant_le_permanent_of_durfeeRank_le_eleven
    (n : ℕ) (p : Nat.Partition n) (hp : partitionDurfeeRank p ≤ 11)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  change durfeeRank p ≤ 11 at hp
  by_cases h : durfeeRank p ≤ 10
  · exact normImmanant_le_permanent_of_durfeeRank_le_ten n p h A hA
  have hper : A.permanent.im = 0 := by
    have hz := normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [normImmanant_indiscrete] at hz
  refine ⟨normImmanant_im_eq_zero_of_posSemidef p hA, hper, ?_⟩
  have hn' : 0 < n := by
    by_contra! hzero
    have := (durfeeRank_eq_zero_iff p).mpr (by omega)
    omega
  obtain ⟨μ, hcol, hrows, hle⟩ := exists_durfee_core_ge hn' p
  have hh : (YoungDiagram.ofPartition μ).colLen 0 = 11 := by omega
  have hq := hrows 0 (by omega)
  obtain ⟨w, hw, hw1, hs, hdrop⟩ := height_drop_eleven μ hh (by omega)
  calc
    _ ≤ (normImmanant μ A).re := hle A hA
    _ ≤ ∑ ν, w ν * (normImmanant ν A).re := hdrop A hA
    _ ≤ ∑ ν, w ν * A.permanent.re := by
      refine Finset.sum_le_sum fun ν _ => ?_
      by_cases h0 : w ν = 0
      · simp only [h0, zero_mul, le_refl]
      have hd := (durfeeRank_le_colLen ν).trans (hs ν h0)
      exact mul_le_mul_of_nonneg_left
        (normImmanant_le_permanent_of_durfeeRank_le_ten n ν hd A hA).2.2 (hw ν)
    _ = A.permanent.re := by rw [← Finset.sum_mul, hw1, one_mul]

theorem normImmanant_le_permanent_of_le_143
    (n : ℕ) (hn : n ≤ 143) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (p : Nat.Partition n) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  apply normImmanant_le_permanent_of_durfeeRank_le_eleven n p _ A hA
  change durfeeRank p ≤ 11
  have := durfeeRank_sq_le p
  nlinarith

end LiebAll.Rank
