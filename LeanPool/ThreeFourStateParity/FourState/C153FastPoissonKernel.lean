/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import LeanPool.ThreeFourStateParity.FourState.C153FastResetKernel
/-! # Absolute Poisson mixture identities for the discrete marked kernel -/

@[expose] public section

noncomputable section
open scoped BigOperators lp NNReal

namespace C153.FastDefect

open IntegerSmoothing FastSmoothing SlowParity

/-- Absolutely summable scalar-weight Poisson series in the integer mass space. -/
def poissonMix (r : ℝ≥0) (f : ℕ → Mass) : Mass :=
  ∑' n : ℕ, poissonNat r n • f n

theorem poissonMix_summable (r : ℝ≥0) {f : ℕ → Mass} (hf : ∀ n, ‖f n‖ ≤ 1) :
    Summable (fun n : ℕ ↦ ‖poissonNat r n • f n‖) := by
  apply (poissonNat_hasSum r).summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonNat_nonneg _ _)]
  exact (mul_le_mul_of_nonneg_left (hf n) (poissonNat_nonneg _ _)).trans_eq (mul_one _)

theorem poissonMix_hasSum (r : ℝ≥0) {f : ℕ → Mass} (hf : ∀ n, ‖f n‖ ≤ 1) :
    HasSum (fun n : ℕ ↦ poissonNat r n • f n) (poissonMix r f) :=
  (poissonMix_summable r hf).of_norm.hasSum

theorem norm_poissonMix_le (r : ℝ≥0) {f : ℕ → Mass} (hf : ∀ n, ‖f n‖ ≤ 1) :
    ‖poissonMix r f‖ ≤ 1 := by
  apply tsum_of_norm_bounded (poissonNat_hasSum r)
  intro n
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (poissonNat_nonneg _ _)]
  exact (mul_le_mul_of_nonneg_left (hf n) (poissonNat_nonneg _ _)).trans_eq (mul_one _)

/-- Exact sum of the Poisson addition coefficients before marking any transitions. -/
theorem poissonNat_add_coeff (r t : ℝ≥0) (n : ℕ) :
    ∑ ij ∈ Finset.antidiagonal n, poissonNat r ij.1 * poissonNat t ij.2 =
      poissonNat (r + t) n := by
  classical
  rw [poissonNat, NNReal.coe_add, neg_add, Real.exp_add, (Commute.all (r : ℝ) (t : ℝ)).add_pow' n,
    Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro ij hij
  have hsum : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
  have hd : ((n.choose ij.1 : ℕ) : ℝ) * (ij.1.factorial : ℝ) * (ij.2.factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast (show n.choose ij.1 * ij.1.factorial * ij.2.factorial = n.factorial by
      have hh := Nat.add_choose_mul_factorial_mul_factorial ij.2 ij.1
      rw [Nat.add_comm ij.2 ij.1, hsum] at hh
      exact (show n.choose ij.1 * ij.1.factorial * ij.2.factorial =
        n.choose ij.1 * ij.2.factorial * ij.1.factorial by ac_rfl).trans hh)
  have ha : (ij.1.factorial : ℝ) ≠ 0 := by positivity
  have hb : (ij.2.factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hinv : (n.choose ij.1 : ℝ) / (n.factorial : ℝ) =
      (1 / (ij.1.factorial : ℝ)) * (1 / (ij.2.factorial : ℝ)) := by
    field_simp
    exact hd
  simp only [nsmul_eq_mul, poissonNat]
  rw [show Real.exp (-(r : ℝ)) * Real.exp (-(t : ℝ)) *
      ((n.choose ij.1 : ℝ) * ((r : ℝ) ^ ij.1 * (t : ℝ) ^ ij.2)) / (n.factorial : ℝ) =
      (Real.exp (-(r : ℝ)) * Real.exp (-(t : ℝ)) * ((r : ℝ) ^ ij.1 * (t : ℝ) ^ ij.2)) *
        ((n.choose ij.1 : ℝ) / (n.factorial : ℝ)) by ring, hinv]
  ring

private def diagonalEquiv : (Σ n : ℕ, ↥(Finset.antidiagonal n)) ≃ ℕ × ℕ where
  toFun x := x.2
  invFun ij := ⟨ij.1 + ij.2, ⟨ij, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv x := by
    rcases x with ⟨n, ij, hij⟩
    have hn : ij.1 + ij.2 = n := Finset.mem_antidiagonal.mp hij
    subst n
    rfl
  right_inv _ := rfl

/-- Regroup two independent Poisson counts by their sum in an absolutely
summable mass-valued series. -/
theorem poissonMix_add_counts (r t : ℝ≥0) {f : ℕ → Mass} (hf : ∀ n, ‖f n‖ ≤ 1) :
    HasSum (fun ij : ℕ × ℕ ↦ (poissonNat r ij.1 * poissonNat t ij.2) • f (ij.1 + ij.2))
      (poissonMix (r + t) f) := by
  let g (ij : ℕ × ℕ) := (poissonNat r ij.1 * poissonNat t ij.2) • f (ij.1 + ij.2)
  have hG : Summable (fun ij ↦ ‖g ij‖) := by
    apply Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) _
      ((poissonNat_hasSum r).summable.mul_of_nonneg
      (poissonNat_hasSum t).summable (poissonNat_nonneg r) (poissonNat_nonneg t))
    intro ij
    rw [show g ij = (poissonNat r ij.1 * poissonNat t ij.2) • f (ij.1 + ij.2) by rfl,
      norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (poissonNat_nonneg _ _) (poissonNat_nonneg _ _))]
    exact (mul_le_mul_of_nonneg_left (hf _) (mul_nonneg (poissonNat_nonneg _ _)
      (poissonNat_nonneg _ _))).trans_eq (mul_one _)
  have hprod := hG.of_norm.hasSum
  have hdiag := diagonalEquiv.hasSum_iff.mpr hprod
  have hrow (n : ℕ) : HasSum (fun y : ↥(Finset.antidiagonal n) ↦ g y.val)
      (poissonNat (r + t) n • f n) := by
    convert hasSum_fintype (fun y : ↥(Finset.antidiagonal n) ↦ g y.val) using 1
    rw [Finset.sum_coe_sort]
    trans ∑ y ∈ Finset.antidiagonal n, (poissonNat r y.1 * poissonNat t y.2) • f n
    · rw [← Finset.sum_smul, poissonNat_add_coeff]
    · symm
      apply Finset.sum_congr rfl
      intro y hy
      change (poissonNat r y.1 * poissonNat t y.2) • f (y.1 + y.2) = _
      rw [Finset.mem_antidiagonal.mp hy]
  have ha := HasSum.sigma hdiag hrow
  have he := ha.unique (poissonMix_hasSum (r + t) hf)
  rw [he] at hprod
  exact hprod

/-- The conditional fast joint displacement after a Poisson count. -/
def atRate (r : ℝ≥0) (p : ℝ) (b c : Bool) : Mass := poissonMix r (fun n ↦ kernel p n b c)

/-- Its displacement marginal given the initial bit. -/
def startAt (r : ℝ≥0) (p : ℝ) (b : Bool) : Mass := poissonMix r (fun n ↦ startLaw p n b)

/-- The signed factor left after removing one spatial difference. -/
def residualAt (r : ℝ≥0) (p : ℝ) : Mass := poissonMix r (residualCount p)

theorem norm_residualAt_le (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    ‖residualAt r p‖ ≤ 1 := norm_poissonMix_le r (norm_residualCount_le hp hp₁)

theorem norm_startAt_le (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    ‖startAt r p b‖ ≤ 1 := norm_poissonMix_le r (fun n ↦ norm_startLaw_le hp hp₁ n b)

theorem startAt_eq_sum (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (b : Bool) :
    startAt r p b = ∑ c : Bool, atRate r p b c := by
  have ht := poissonMix_hasSum r (fun n ↦ norm_startLaw_le hp hp₁ n b)
  have hT := (poissonMix_hasSum r (fun n ↦ norm_kernel_le hp hp₁ n b true)).add
    (poissonMix_hasSum r (fun n ↦ norm_kernel_le hp hp₁ n b false))
  have he : (fun n : ℕ ↦ poissonNat r n • startLaw p n b) =
      fun n ↦ poissonNat r n • kernel p n b true + poissonNat r n • kernel p n b false := by
    funext n
    simp [startLaw, smul_add]
  rw [he] at ht
  simpa [atRate, startAt, Fintype.sum_bool] using ht.unique hT

theorem atRate_reversible (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (b c : Bool) :
    bitWeight p b • atRate r p b c = bitWeight p c • atRate r p c b := by
  have hb := (poissonMix_hasSum r (fun n ↦ norm_kernel_le hp hp₁ n b c)).const_smul (bitWeight p b)
  have hc := (poissonMix_hasSum r (fun n ↦ norm_kernel_le hp hp₁ n c b)).const_smul (bitWeight p c)
  have he : (fun n ↦ bitWeight p b • (poissonNat r n • kernel p n b c)) =
    fun n ↦ bitWeight p c • (poissonNat r n • kernel p n c b) := by
    funext n
    rw [smul_comm (bitWeight p b), smul_comm (bitWeight p c), kernel_reversible]
  rw [he] at hb
  exact hb.unique hc

theorem atRate_split (r t : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) (b c : Bool) :
    atRate (r + t) p b c = ∑ d : Bool, conv (atRate r p b d) (atRate t p d c) := by
  have hl := poissonMix_add_counts r t (fun n ↦ norm_kernel_le hp hp₁ n b c)
  have h (d : Bool) := hasSum_conv_prod
    (poissonMix_hasSum r (fun n ↦ norm_kernel_le hp hp₁ n b d))
    (poissonMix_hasSum t (fun n ↦ norm_kernel_le hp hp₁ n d c))
    (poissonMix_summable r (fun n ↦ norm_kernel_le hp hp₁ n b d))
    (poissonMix_summable t (fun n ↦ norm_kernel_le hp hp₁ n d c))
  have he : (fun ij : ℕ × ℕ ↦
    (poissonNat r ij.1 * poissonNat t ij.2) • kernel p (ij.1 + ij.2) b c) =
      fun ij ↦ conv (poissonNat r ij.1 • kernel p ij.1 b true)
        (poissonNat t ij.2 • kernel p ij.2 true c) +
        conv (poissonNat r ij.1 • kernel p ij.1 b false)
          (poissonNat t ij.2 • kernel p ij.2 false c) := by
    funext ij
    rw [kernel_split]
    simp [smul_add, conv_smul_left, conv_smul_right, smul_smul, mul_comm]
  rw [he] at hl
  simpa [atRate] using hl.unique ((h true).add (h false))

theorem conditional_defect_rate (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    startAt r p true - startAt r p false = diff (residualAt r p) := by
  have ht := (poissonMix_hasSum r (fun n ↦ norm_startLaw_le hp hp₁ n true)).sub
    (poissonMix_hasSum r (fun n ↦ norm_startLaw_le hp hp₁ n false))
  have hr := (poissonMix_hasSum r (norm_residualCount_le hp hp₁)).mapL diffLinear
  have he : (fun n ↦ poissonNat r n • startLaw p n true - poissonNat r n • startLaw p n false) =
      fun n ↦ diffLinear (poissonNat r n • residualCount p n) := by
    funext n
    rw [map_smul, diffLinear_apply, ← smul_sub, conditional_defect_count]
  rw [he] at ht
  exact ht.unique hr

theorem poissonReset_stationary (r : ℝ≥0) {p : ℝ} (hp : 0 ≤ p) (hp₁ : p ≤ 1) :
    poissonReset r p = ∑ b : Bool, bitWeight p b • startAt r p b := by
  have hl := poissonMix_hasSum r (fun n ↦ norm_atCount_le n hp hp₁)
  have hT (b : Bool) := (poissonMix_hasSum r (fun n ↦ norm_startLaw_le hp hp₁ n b)).const_smul
    (bitWeight p b)
  have he : (fun n ↦ poissonNat r n • atCount n p) =
    fun n ↦ bitWeight p true • (poissonNat r n • startLaw p n true) +
      bitWeight p false • (poissonNat r n • startLaw p n false) := by
    funext n
    rw [atCount_stationary]
    simp [smul_add, smul_smul, mul_comm]
  rw [he] at hl
  change poissonMix r (atCount · p) = _
  simpa [startAt] using hl.unique ((hT true).add (hT false))

end C153.FastDefect
