/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149GeneralProfileAttainment
public import LeanPool.C149.C149MovingRankRetainingUpper
public import LeanPool.C149.C149DRE41ExactInputCalibration

/-! Exact raw-input padding for the arbitrary-helper rate profile. The raw
rates are deliberately uncapped; the genuine output uses crossed caps. -/

@[expose] public section


noncomputable section
open Matrix MeasureTheory Set
open scoped MatrixOrder ComplexOrder BigOperators

namespace C149.GeneralRawPadding
open C003B.BlockGap C149.DRE43ThresholdSupport C149.GeneralRateProfile
open C149.DRE41.InputLog C149.DRE41.ExactInputCalibration

variable {H J₀ J₁ : Type*} [Fintype H] [DecidableEq H]
  [Fintype J₀] [DecidableEq J₀] [Fintype J₁] [DecidableEq J₁]

lemma rateMatrix_one_const (g : ℝ) :
    rateMatrix (1 : Matrix.unitaryGroup H ℂ) (fun _ => g) =
      g • (1 : Matrix H H ℂ) := by
  simp only [rateMatrix]
  change (1 : Matrix H H ℂ)*diagonal (fun _ => (g:ℂ))*1ᴴ = _
  simp only [Matrix.one_mul,Matrix.conjTranspose_one,Matrix.mul_one]
  ext i j
  by_cases h : i=j <;> simp [h]

/-- An actual full/zero product tuple gives positive physical output whenever
xi>0. This supplies positivity of the literal source supremum. -/
theorem product_output_le_profile
    (tau : Matrix H H ℂ) (htau : tau.PosSemidef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ alpha) (hb : 0 ≤ beta) (hx : 0 ≤ xi) :
    (1-c^2)*min xi beta ≤ profile tau c alpha beta xi := by
  let g := min xi beta
  have hg : 0 ≤ g := le_min hx hb
  have hcost : rTr (tau*rateMatrix (1 : Matrix.unitaryGroup H ℂ) (fun _ => g)) = g := by
    rw [rateMatrix_one_const]
    simp [rTr, ht]
  have hfeas : Feasible tau alpha beta xi tau 1 1 (fun _ => g) (fun _ => 0) := by
    constructor
    · exact htau
    · simpa using (Matrix.PosSemidef.zero : (0 : Matrix H H ℂ).PosSemidef)
    · intro i; exact hg
    · intro i; exact le_rfl
    · intro i; exact min_le_right xi beta
    · intro i; exact ha
    · simp [rateMatrix_one_const]
    · simpa only [sub_self, Matrix.zero_mul, show rTr (0 : Matrix H H ℂ)=0 by simp [rTr],
      add_zero] using
        hcost.le.trans (min_le_left xi beta)
  have hout := C149.DRE44.MovingRankRetainingUpper.physical_rate_output_one_label_of_rank_zero
    tau (tau-tau) c beta hc hc1 hb 1 1 (fun _ => g) (fun _ => 0)
    (fun _ => hg) (fun _ => min_le_right xi beta) (fun _ => le_rfl)
    (by simp [rateMatrix])
  have hy := output_le_profile tau tau c alpha beta xi hc hc1 hb
    1 1 (fun _ => g) (fun _ => 0) hfeas
  rw [hout.2] at hy
  change (1-c^2)*rTr (tau*rateMatrix (1 : Matrix.unitaryGroup H ℂ) (fun _ => g)) ≤ _ at hy
  rw [hcost] at hy
  exact hy

theorem profile_pos
    (tau : Matrix H H ℂ) (htau : tau.PosSemidef) (ht : trace tau = 1)
    (c alpha beta xi : ℝ) (hc : 0 ≤ c) (hc1 : c < 1)
    (ha : 0 ≤ alpha) (hb : 0 < beta) (hx : 0 < xi) :
    0 < profile tau c alpha beta xi := by
  have ha0 : 0 < 1-c^2 := by nlinarith
  exact (mul_pos ha0 (lt_min hx hb)).trans_le
    (product_output_le_profile tau htau ht c alpha beta xi hc hc1 ha hb.le hx.le)

omit [DecidableEq H] in
/-- A positive raw input coefficient has a positive comparison weight in at
least one active rate direction. PSD, rather than diagonality, supplies every
weight's sign. -/
theorem exists_positive_comparison_weight
    (tau C0 : Matrix H H ℂ) (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (U0 : Matrix H J₀ ℂ) (U1 : Matrix H J₁ ℂ) (gamma0 : J₀ → ℝ) (gamma1 : J₁ → ℝ)
    (hx : 0 < rawInputCoefficient tau C0 U0 U1 gamma0 gamma1) :
    (∃ i, 0 < ((U0ᴴ*C0*U0) i i).re) ∨
      (∃ i, 0 < ((U1ᴴ*(tau-C0)*U1) i i).re) := by
  by_contra hn
  push Not at hn
  have hz0 (i : J₀) : ((U0ᴴ*C0*U0) i i).re = 0 := by
    have hh := (Complex.nonneg_iff.mp ((hC0.conjTranspose_mul_mul_same U0).diag_nonneg (i:=i))).1
    exact le_antisymm (hn.1 i) hh
  have hz1 (i : J₁) : ((U1ᴴ*(tau-C0)*U1) i i).re = 0 := by
    have hh := (Complex.nonneg_iff.mp ((hC1.conjTranspose_mul_mul_same U1).diag_nonneg (i:=i))).1
    exact le_antisymm (hn.2 i) hh
  simp only [rawInputCoefficient, inputCoefficient_eq_sum, hz0, hz1, mul_zero,
    Finset.sum_const_zero, add_zero] at hx
  exact lt_irrefl 0 hx

/-- Increase one raw positive rate by the exact remaining input divided by
its strictly positive comparison mass. -/
def padRate {J : Type*} [DecidableEq J] (gamma : J → ℝ) (i : J)
    (deficit mass : ℝ) : J → ℝ :=
  Function.update gamma i (gamma i+deficit/mass)

lemma padRate_mono {J : Type*} [DecidableEq J] (gamma : J → ℝ) (i : J)
    (deficit mass : ℝ) (hd : 0 ≤ deficit) (hm : 0 < mass) :
    ∀ j, gamma j ≤ padRate gamma i deficit mass j := by
  intro j
  by_cases h : j=i
  · subst j
    simp only [padRate,Function.update_self]
    linarith [div_nonneg hd hm.le]
  · simp [padRate,Function.update_of_ne h]

lemma padRate_pos {J : Type*} [DecidableEq J] (gamma : J → ℝ) (i : J)
    (deficit mass : ℝ) (hg : ∀ j, 0 < gamma j) (hd : 0 ≤ deficit) (hm : 0 < mass) :
    ∀ j, 0 < padRate gamma i deficit mass j :=
  fun j => (hg j).trans_le (padRate_mono gamma i deficit mass hd hm j)

omit [DecidableEq H] in
lemma inputCoefficient_padRate
    {J : Type*} [Fintype J] [DecidableEq J]
    (B : Matrix H H ℂ) (U : Matrix H J ℂ) (gamma : J → ℝ) (i : J)
    (deficit : ℝ) (hm : 0 < ((Uᴴ * B * U) i i).re) :
    inputCoefficient B U (padRate gamma i deficit ((Uᴴ*B*U) i i).re) =
      inputCoefficient B U gamma+deficit := by
  rw [inputCoefficient_eq_sum,inputCoefficient_eq_sum]
  have heq (j : J) :
      padRate gamma i deficit ((Uᴴ*B*U) i i).re j * ((Uᴴ*B*U) j j).re =
      gamma j*((Uᴴ*B*U) j j).re + if j=i then deficit else 0 := by
    by_cases hj : j=i
    · subst j
      simp only [padRate,Function.update_self,ite_true]
      field_simp [hm.ne']
    · simp [padRate, hj]
  simp_rw [heq]
  rw [Finset.sum_add_distrib]
  simp

omit [DecidableEq H] in
/-- Raw padding attains any larger finite input value while keeping both
partial frames and every original direction. No output equality is assumed. -/
theorem exists_exact_raw_rates
    (tau C0 : Matrix H H ℂ) (hC0 : C0.PosSemidef) (hC1 : (tau - C0).PosSemidef)
    (U0 : Matrix H J₀ ℂ) (U1 : Matrix H J₁ ℂ) (gamma0 : J₀ → ℝ) (gamma1 : J₁ → ℝ)
    (hg0 : ∀ i, 0 < gamma0 i) (hg1 : ∀ i, 0 < gamma1 i)
    (xi : ℝ) (hpos : 0 < rawInputCoefficient tau C0 U0 U1 gamma0 gamma1)
    (hbudget : rawInputCoefficient tau C0 U0 U1 gamma0 gamma1 ≤ xi) :
    ∃ (rho0 : J₀ → ℝ) (rho1 : J₁ → ℝ),
      (∀ i, 0 < rho0 i) ∧ (∀ i, 0 < rho1 i) ∧
      (∀ i, gamma0 i ≤ rho0 i) ∧ (∀ i, gamma1 i ≤ rho1 i) ∧
      rawInputCoefficient tau C0 U0 U1 rho0 rho1=xi := by
  let deficit := xi-rawInputCoefficient tau C0 U0 U1 gamma0 gamma1
  have hd : 0 ≤ deficit := sub_nonneg.mpr hbudget
  obtain h0|h1 := exists_positive_comparison_weight tau C0 hC0 hC1 U0 U1 gamma0 gamma1 hpos
  · obtain ⟨i,hi⟩ := h0
    refine ⟨padRate gamma0 i deficit ((U0ᴴ*C0*U0) i i).re,gamma1,
      padRate_pos _ _ _ _ hg0 hd hi,hg1,padRate_mono _ _ _ _ hd hi,fun _ => le_rfl,?_⟩
    rw [rawInputCoefficient,inputCoefficient_padRate _ _ _ _ _ hi]
    dsimp [deficit,rawInputCoefficient]
    ring
  · obtain ⟨i,hi⟩ := h1
    refine ⟨gamma0,padRate gamma1 i deficit ((U1ᴴ*(tau-C0)*U1) i i).re,
      hg0,padRate_pos _ _ _ _ hg1 hd hi,fun _ => le_rfl,padRate_mono _ _ _ _ hd hi,?_⟩
    rw [rawInputCoefficient,inputCoefficient_padRate _ _ _ _ _ hi]
    dsimp [deficit,rawInputCoefficient]
    ring

end C149.GeneralRawPadding
