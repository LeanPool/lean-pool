/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.Nine
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.CubicCertificate
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenChecks
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TenFull

/-!
# Ordinary permanental dominance through Durfee rank ten

At width ten, the rightmost singleton weight bound in `Sharpen` allows the first and
third shared Schmidt prices to cover all types.
At widths twenty and twenty-two, the first shared Schmidt price suffices.
-/

public section
namespace LiebAll.Rank
open Lieb Lieb.Durfee
open scoped ComplexOrder

theorem height_drop_ten {n : ℕ} (p : Nat.Partition n)
    (hh : (YoungDiagram.ofPartition p).colLen 0 = 10)
    (hq : 10 ≤ (YoungDiagram.ofPartition p).rowLen 0) :
    ∃ w : Nat.Partition n → ℝ, (∀ ν, 0 ≤ w ν) ∧ ∑ ν, w ν = 1 ∧
      (∀ ν, w ν ≠ 0 → (YoungDiagram.ofPartition ν).colLen 0 ≤ 9) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, A.PosSemidef →
        (normImmanant p A).re ≤ ∑ ν, w ν * (normImmanant ν A).re := by
  set q := (YoungDiagram.ofPartition p).rowLen 0
  by_cases he : q ∈ [10,12,14,16,18,20,22]
  · apply firstRow_height_drop_of_productCerts p hh (by decide : 1 ≤ 9) hq
    intro γ hc hw
    have hw' : γ.rowLen 0 ≤ q := hw.trans ((YoungDiagram.ofPartition p).rowLen_anti 0 1
      (Nat.zero_le _))
    change ∃ cert : ProductTypeCert q, ProductTypeCertValid q 9 γ cert
    clear_value q
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact cubic_cert_exists hq (by decide) (by decide) (by decide) (by decide)
        proper_9_10 cubic_9_10 leaves_9_10 γ hc hw'
    · exact cubic_cert_exists hq (by decide) (by decide) (by decide) (by decide)
        proper_9_12 cubic_9_12 leaves_9_12 γ hc hw'
    · exact cubic_cert_exists hq (by decide) (by decide) (by decide) (by decide)
        proper_9_14 cubic_9_14 leaves_9_14 γ hc hw'
    · exact cubic_cert_exists hq (by decide) (by decide) (by decide) (by decide)
        proper_9_16 cubic_9_16 leaves_9_16 γ hc hw'
    · exact cubic_cert_exists hq (by decide) (by decide) (by decide) (by decide)
        proper_9_18 cubic_9_18 leaves_9_18 γ hc hw'
    · exact cert_exists hq (by decide) (by decide) (by decide) proper_9_20 full_9_20 γ hc hw'
    · exact cert_exists hq (by decide) (by decide) (by decide) proper_9_22 full_9_22 γ hc hw'
  exact width_drop p hh (by decide : 1 ≤ 9) hq (width_of_check (by decide) hq ordinary_9 he)

theorem normImmanant_le_permanent_of_durfeeRank_le_ten
    (n : ℕ) (p : Nat.Partition n) (hp : partitionDurfeeRank p ≤ 10)
    (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  change durfeeRank p ≤ 10 at hp
  by_cases h : durfeeRank p ≤ 9
  · exact normImmanant_le_permanent_of_durfeeRank_le_nine n p h A hA
  have hper : A.permanent.im = 0 := by
    have hz := normImmanant_im_eq_zero_of_posSemidef (Nat.Partition.indiscrete n) hA
    rwa [normImmanant_indiscrete] at hz
  refine ⟨normImmanant_im_eq_zero_of_posSemidef p hA, hper, ?_⟩
  have hn : 0 < n := by
    by_contra! hn
    have := (durfeeRank_eq_zero_iff p).mpr (by omega)
    omega
  obtain ⟨μ, hcol, hrows, hle⟩ := exists_durfee_core_ge hn p
  have hq := hrows 0 (by omega)
  obtain ⟨w, hw, hw1, hs, hdrop⟩ := height_drop_ten μ (by omega) (by omega)
  calc
    _ ≤ (normImmanant μ A).re := hle A hA
    _ ≤ ∑ ν, w ν * (normImmanant ν A).re := hdrop A hA
    _ ≤ ∑ ν, w ν * A.permanent.re := by
      refine Finset.sum_le_sum fun ν _ => ?_
      by_cases h0 : w ν = 0
      · simp only [h0, zero_mul, le_refl]
      have hd := (durfeeRank_le_colLen ν).trans (hs ν h0)
      exact mul_le_mul_of_nonneg_left
        (normImmanant_le_permanent_of_durfeeRank_le_nine n ν hd A hA).2.2 (hw ν)
    _ = A.permanent.re := by rw [← Finset.sum_mul, hw1, one_mul]

theorem normImmanant_le_permanent_of_le_120
    (n : ℕ) (hn : n ≤ 120) (A : Matrix (Fin n) (Fin n) ℂ) (hA : A.PosSemidef)
    (p : Nat.Partition n) :
    (normImmanant p A).im = 0 ∧ A.permanent.im = 0 ∧
      (normImmanant p A).re ≤ A.permanent.re := by
  apply normImmanant_le_permanent_of_durfeeRank_le_ten n p _ A hA
  change durfeeRank p ≤ 10
  have := durfeeRank_sq_le p
  nlinarith

end LiebAll.Rank
