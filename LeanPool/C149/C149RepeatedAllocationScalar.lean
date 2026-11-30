/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149QubitProductTail
public import LeanPool.C149.C149LiteralAnchorConcavity

/-! Fixed-control repeated-spectrum allocation: literal scalar support choices
and reduction of one retained rank to the finite feasible allocation maximum.
No physical tuple, infimum/maximum exchange, or all-N profile equality is assumed. -/

@[expose] public section


noncomputable section
namespace C149.RepeatedAllocationScalar
open C149DRE43RankCount C149DRE43AnchorRounding
open C149.DRE44.FixedAnchorSupport C149DRE43AnchorScalar

/-- The product candidate fills the unused indices, including rank zero. -/
def candidateValue (N : ℕ) (xi : ℝ) (m : ℕ) : ℝ :=
  if 1 ≤ m  ∧  m ≤ N  ∧  0 ≤ activeInput N m 2 xi then
    rankValue H N m (3/4) 2 xi
  else (3/4:ℝ)*xi

/-- The actual finite maximum: product and every feasible integer rank 1..N. -/
def finiteAllocation (N : ℕ) (xi : ℝ) : ℝ :=
  (Finset.range (N+1)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩ (candidateValue N xi)

theorem product_le_finiteAllocation (N : ℕ) (xi : ℝ) :
    (3/4:ℝ)*xi ≤ finiteAllocation N xi := by
  have hh := Finset.le_sup' (candidateValue N xi)
    (show 0 ∈ Finset.range (N+1) from Finset.mem_range.mpr (by omega))
  simpa [candidateValue,finiteAllocation] using hh

theorem rankValue_le_finiteAllocation {N m : ℕ} (xi : ℝ)
    (hm : 1 ≤ m) (hmN : m ≤ N) (hy : 0 ≤ activeInput N m 2 xi) :
    rankValue H N m (3/4) 2 xi ≤ finiteAllocation N xi := by
  have hh := Finset.le_sup' (candidateValue N xi)
    (show m ∈ Finset.range (N+1) from Finset.mem_range.mpr (by omega))
  simpa [candidateValue,finiteAllocation,hm,hmN,hy] using hh

/-- No hidden continuum maximum is introduced by the finite encoding. -/
theorem finiteAllocation_le {N : ℕ} (xi V : ℝ)
    (hp : (3 / 4 : ℝ) * xi ≤ V)
    (hr : ∀ m, 1 ≤ m → m ≤ N → 0 ≤ activeInput N m 2 xi → rankValue H N m (3 / 4) 2 xi ≤ V) :
    finiteAllocation N xi ≤ V := by
  apply Finset.sup'_le
  intro m hm
  dsimp [candidateValue]
  split_ifs with h
  · exact hr m h.1 h.2.1 h.2.2
  · exact hp

/-- The exact source completion interval admits every later curved tangent. -/
theorem exists_allowed_support (y : ℝ) (hy : 1 ≤ y) (hy9 : y ≤ (9 / 5 : ℝ)) :
    ∃ lambda : ℝ,0 ≤ lambda  ∧  lambda ≤ C149.QubitRankUpper.sourceMargin  ∧
      S lambda=H y-lambda*y := by
  obtain ⟨v,hv,hC⟩ := C149.QubitLateScalar.exists_late_angle y ⟨hy,hy9⟩
  have hvd : C149.DRE46Scalar.d < v := by
    have hz := C149.DRE46Scalar.z1_bounds.1
    dsimp [C149.DRE46Scalar.d] at *
    linarith [hv.1]
  have hs := C149.QubitLateScalar.late_slope_signs v hv.1 hv.2
  refine ⟨C149.DRE46Scalar.slope v,hs.1.le,?_,?_⟩
  · exact hs.2.1.trans C149.DRE44.AnchorPhysicalUpper.anchor_source_margin
  · have hval := C149.QubitLatePhysical.later_rank_support v hvd hv.2
    have hH := C149.QubitLatePhysical.H_at_capacity v hvd hv.2
    rw [hC] at hval hH
    change C149.DRE46Scalar.slope v*y+S (C149.DRE46Scalar.slope v)=_ at hval
    linarith

/-- The lower-rank support algebra keeps the same actual integer j. -/
theorem low_support_identity {N j : ℕ} (xi lambda : ℝ)
    (hN : 0 < N) (hj : 1 ≤ j)
    (hS : S lambda = H (activeInput N j 2 xi) - lambda * activeInput N j 2 xi) :
    lambda*xi+lowEnvelope N j 2 ((3/4:ℝ)-lambda) (S lambda)=
      rankValue H N j (3/4) 2 xi := by
  have hNR : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have hjR : (j:ℝ)≠0 := by exact_mod_cast (by omega : j≠0)
  rw [hS]
  unfold lowEnvelope rankValue activeInput
  field_simp [hNR,hjR]
  ring

/-- The anchor multiplier has exactly the accepted rounding upper value. -/
theorem low_anchor_identity {N j : ℕ} (xi : ℝ) (hN : 0 < N) :
    anchorSlope*xi+lowEnvelope N j 2 ((3/4:ℝ)-anchorSlope) (S anchorSlope)=
      anchorUpper H N j (3/4) 2 1 anchorSlope xi := by
  have hNR : (N:ℝ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  rw [support_at_anchor]
  unfold lowEnvelope anchorUpper anchorGain
  rw [H_at_anchor]
  field_simp [hNR]
  ring

/-- At and beyond the last angle capacity, zero is the allowed multiplier. -/
theorem low_zero_le_product {N j : ℕ} (xi : ℝ) (hN : 0 < N) (hj : 1 ≤ j)
    (hy : (9 / 5 : ℝ) ≤ activeInput N j 2 xi) :
    lowEnvelope N j 2 (3/4) (S 0) ≤ (3/4:ℝ)*xi := by
  have hNR : 0 < (N:ℝ) := by exact_mod_cast hN
  have hjR : 0 < (j:ℝ) := by exact_mod_cast (by omega : 0 < j)
  have hS : S 0=(27/20:ℝ) := C149.QubitLateScalar.supportMax_zero
  rw [hS]
  have hy' : (j:ℝ)*(9/5:ℝ) ≤ (j:ℝ)*activeInput N j 2 xi :=
    mul_le_mul_of_nonneg_left hy hjR.le
  have hid : (j:ℝ)*activeInput N j 2 xi=2*(j:ℝ)-(N:ℝ)*(2-xi) := by
    unfold activeInput
    field_simp [ne_of_gt hjR]
  rw [hid] at hy'
  unfold lowEnvelope
  apply (div_le_iff₀ hNR).mpr
  nlinarith

/-- Scalar support-family reduction for a positive rank in the low stratum.
The hypotheses are exactly native support inequalities for the same Y and j. -/
theorem low_support_family_upper {N j : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : 1 ≤ xi) (hxib : xi < 2) (hj : 1 ≤ j) (hjN : j ≤ N) (Y : ℝ)
    (hsupport : ∀ lambda : ℝ,0 ≤ lambda → lambda ≤ C149.QubitRankUpper.sourceMargin →
      Y ≤ lambda*xi+rankEnvelope N j 1 2 ((3/4:ℝ)-lambda) (S lambda)) :
    Y ≤ finiteAllocation N xi := by
  have hlow : ∀ lambda : ℝ,0 ≤ lambda → lambda ≤ C149.QubitRankUpper.sourceMargin →
      Y ≤ lambda*xi+lowEnvelope N j 2 ((3/4:ℝ)-lambda) (S lambda) := by
    intro lambda hl hm
    simpa only [rankEnvelope,ite_eq_left hjN] using hsupport lambda hl hm
  by_cases hy : 1 ≤ activeInput N j 2 xi
  · by_cases hy9 : activeInput N j 2 xi < (9/5:ℝ)
    · obtain ⟨lambda,hl,hm,hS⟩ := exists_allowed_support (activeInput N j 2 xi) hy hy9.le
      have hb := hlow lambda hl hm
      rw [low_support_identity xi lambda hN hj hS] at hb
      exact hb.trans (rankValue_le_finiteAllocation xi hj hjN (by linarith))
    · have hz : 0 ≤ C149.QubitRankUpper.sourceMargin := C149.QubitProductTail.zero_le_sourceMargin
      have hb := hlow 0 (by norm_num) hz
      norm_num only [zero_mul,zero_add,sub_zero] at hb
      exact (hb.trans (low_zero_le_product xi hN hj (by linarith))).trans
        (product_le_finiteAllocation N xi)
  · have hm : anchorSlope ≤ C149.QubitRankUpper.sourceMargin :=
      C149.DRE44.AnchorPhysicalUpper.anchor_source_margin
    have hb := hlow anchorSlope anchorSlope_pos.le hm
    rw [low_anchor_identity xi hN] at hb
    have hex := C149.DRE44.LiteralAnchorConcavity.literal_under_anchor_exclusion xi
      hN hj hjN hxi hxib (by linarith)
    dsimp only at hex
    rcases hex with ⟨hk,hkN,hjk,hky,hky0,hgap,hgappos⟩
    have hkval := rankValue_le_finiteAllocation xi (by omega) hkN hky0
    exact (show Y ≤ rankValue H N (roundedRank N 2 1 xi) (3/4) 2 xi by linarith).trans hkval

/-- Every positive actual rank is reduced before taking any maximum. -/
theorem positive_support_family_upper {N j : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : 1 ≤ xi) (hxib : xi < 2) (hj : 1 ≤ j) (Y : ℝ)
    (hsupport : ∀ lambda : ℝ,0 ≤ lambda → lambda ≤ C149.QubitRankUpper.sourceMargin →
      Y ≤ lambda*xi+rankEnvelope N j 1 2 ((3/4:ℝ)-lambda) (S lambda)) :
    Y ≤ finiteAllocation N xi := by
  by_cases hjN : j ≤ N
  · exact low_support_family_upper hN xi hxi hxib hj hjN Y hsupport
  · apply low_support_family_upper hN xi hxi hxib (by omega : 1 ≤ N) le_rfl Y
    intro lambda hl hm
    have hb := hsupport lambda hl hm
    have he := C149.DRE43PhysicalRankSupport.rankEnvelope_high_le_full_at_source
      (N:=N) (j:=j) hN (by omega) (4/5) (1/5) (1/2) 1 2 lambda
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num at hm ⊢; exact hm.trans C149.QubitRankUpper.sourceMargin_le_three_quarters)
    have hh : 1-(1/2:ℝ)^2-lambda=(3/4:ℝ)-lambda := by ring
    rw [hh] at he
    exact hb.trans (add_le_add le_rfl he)

/-- The complete finite scalar upper, including its separate actual rank zero. -/
theorem all_support_families_upper {N : ℕ} (hN : 0 < N) (xi : ℝ)
    (hxi : 1 ≤ xi) (hxib : xi < 2) (j : ℕ) (Y : ℝ)
    (hzero : j = 0 → Y ≤ (3 / 4 : ℝ) * xi)
    (hsupport : ∀ lambda : ℝ,0 ≤ lambda → lambda ≤ C149.QubitRankUpper.sourceMargin →
      Y ≤ lambda*xi+rankEnvelope N j 1 2 ((3/4:ℝ)-lambda) (S lambda)) :
    Y ≤ finiteAllocation N xi := by
  by_cases hj : j=0
  · exact (hzero hj).trans (product_le_finiteAllocation N xi)
  · exact positive_support_family_upper hN xi hxi hxib (by omega) Y hsupport

end C149.RepeatedAllocationScalar
