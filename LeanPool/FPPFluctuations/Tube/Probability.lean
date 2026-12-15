/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.SpecialFunctions.Exp
import LeanPool.FPPFluctuations.Tube.Tails
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Responses.GaussianSum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! # Summing the Gaussian weights of the covering rectangles -/

public section

open MeasureTheory Set
open scoped ENNReal

namespace FPPFluctuations.Tube

theorem tube_normalized_tail {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P)
    {Q q lam k C C' : ℝ} (hQ : 0 < Q) (hq : 0 < q) (hlam : 0 < lam)
    (hk : 0 < k) (hcomp : k * q ≤ lam * Q) (hC : C ≤ C') (hC' : 1 ≤ C')
    (h : ∫⁻ ω, ENNReal.ofReal (Real.exp (lam * Y ω / q)) ∂P ≤ ENNReal.ofReal C)
    (t : ℝ) :
    P {ω | t ≤ Y ω / Q} ≤ ENNReal.ofReal (C' * Real.exp (-k * t)) := by
  by_cases ht : 0 ≤ t
  · have h' : ∫⁻ ω, ENNReal.ofReal (Real.exp ((lam / q) * Y ω)) ∂P ≤ ENNReal.ofReal C := by
      simpa only [div_mul_eq_mul_div] using h
    have he := tube_measure_ge_of_lintegral hY (div_pos hlam hq) (t := t * Q) h'
    have hsub : {ω | t ≤ Y ω / Q} ⊆ {ω | t * Q ≤ Y ω} :=
      fun ω hω => (le_div_iff₀ hQ).mp hω
    have hk' : k ≤ lam / q * Q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq]
      exact hcomp
    have hx : -(lam / q) * (t * Q) ≤ -k * t := by
      have := mul_le_mul_of_nonneg_right hk' ht
      linarith only [this, show -(lam / q) * (t * Q) = -(lam / q * Q * t) by ring]
    exact (measure_mono hsub).trans (he.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul hC (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _) (by linarith))))
  · calc
      _ ≤ P univ := measure_mono (subset_univ _)
      _ = 1 := measure_univ
      _ ≤ ENNReal.ofReal (C' * Real.exp (-k * t)) := by
        rw [← ENNReal.ofReal_one]
        apply ENNReal.ofReal_le_ofReal
        have hx : 1 ≤ Real.exp (-k * t) := Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
          (neg_nonpos.mpr hk.le) (le_of_not_ge ht))
        exact one_le_mul_of_one_le_of_one_le hC' hx

private theorem tube_gaussian_sum {c : ℝ} (hc : 0 < c) :
    (∑' j : ℤ, ENNReal.ofReal (Real.exp (-c * (j : ℝ) ^ 2))) ≤
      ENNReal.ofReal (2 / (1 - Real.exp (-c))) := by
  let e : ℤ ≃ (Fin 1 → ℤ) := (Equiv.funUnique (Fin 1) ℤ).symm
  have he (j : ℤ) : e j 0 = j := rfl
  have hsum := e.tsum_eq (fun z => ENNReal.ofReal (Real.exp (-c * ∑ i, ((z i : ℝ)) ^ 2)))
  simp only [Fin.sum_univ_one, he] at hsum
  rw [hsum]
  simpa only [pow_one, Fin.sum_univ_one] using
    IsotropicVariance.Paper.Proofs.Responses.tsum_exp_neg_sq_le hc 1

/-- The factor from the three extension errors and the two Gaussian grid sums. -/
@[expose] noncomputable def tubeCoverConstant (C k δ K : ℝ) : ℝ :=
  3 * C + 2 * (C * Real.exp (5 * k + k * δ / 2)) *
    (2 / (1 - Real.exp (-(k * δ / (4 * K ^ 2))))) *
    (2 / (1 - Real.exp (-(k * δ / 2))))

/-- Factoring a Gaussian bound in the row and longitudinal labels makes the
total weight independent of the radius of the covering grid. -/
theorem tube_measure_cover {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {C k δ K : ℝ} (hC : 0 ≤ C) (hk : 0 < k) (hδ : 0 < δ) (hK : 0 < K) :
    ∀ (H : ℝ) (Upper : Fin 3 → Set Ω) (Lower : ℤ → ℤ → Bool → Set Ω),
      (∀ a, P (Upper a) ≤ ENNReal.ofReal (C * Real.exp (-(k * δ) * H ^ 2))) →
      (∀ i j b, P (Lower i j b) ≤
        ENNReal.ofReal (C * Real.exp (-k * (δ * (H ^ 2 + (j : ℝ) ^ 2) - 5)))) →
      P ((⋃ a, Upper a) ∪ ⋃ (i : ℤ) (j : ℤ) (b : Bool)
        (_ : |(i : ℝ)| ≤ K * (|(j : ℝ)| + 1)), Lower i j b) ≤
        ENNReal.ofReal (tubeCoverConstant C k δ K * Real.exp (-(k * δ) * H ^ 2)) := by
  let c := k * δ
  let cᵢ := c / (4 * K ^ 2)
  let cⱼ := c / 2
  let Gᵢ := 2 / (1 - Real.exp (-cᵢ))
  let Gⱼ := 2 / (1 - Real.exp (-cⱼ))
  let F := C * Real.exp (5 * k + c / 2)
  have hc : 0 < c := mul_pos hk hδ
  have hci : 0 < cᵢ := by dsimp [cᵢ]; positivity
  have hcj : 0 < cⱼ := by dsimp [cⱼ]; positivity
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hGi : 0 ≤ Gᵢ := by
    have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hci)
    dsimp [Gᵢ]
    positivity
  have hGj : 0 ≤ Gⱼ := by
    have h := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hcj)
    dsimp [Gⱼ]
    positivity
  intro H Upper Lower hUpper hLower
  let f := Real.exp (-c * H ^ 2)
  have hf : 0 < f := Real.exp_pos _
  have hU : P (⋃ a, Upper a) ≤ ENNReal.ofReal (3 * C * f) := by
    calc
      _ ≤ ∑' a, P (Upper a) := measure_iUnion_le _
      _ ≤ ∑' _ : Fin 3, ENNReal.ofReal (C * f) := tsum_le_tsum hUpper
      _ = _ := by
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
        norm_num
        rw [← ENNReal.ofReal_ofNat (n := 3), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1
        ring
  let E (i j : ℤ) (b : Bool) := ⋃ (_ : |(i : ℝ)| ≤ K * (|(j : ℝ)| + 1)), Lower i j b
  have hE (i j : ℤ) (b : Bool) : P (E i j b) ≤ ENNReal.ofReal (F * f) *
      ENNReal.ofReal (Real.exp (-cᵢ * (i : ℝ) ^ 2)) *
      ENNReal.ofReal (Real.exp (-cⱼ * (j : ℝ) ^ 2)) := by
    by_cases hij : |(i : ℝ)| ≤ K * (|(j : ℝ)| + 1)
    · have hEeq : E i j b = Lower i j b := by simp [E, hij]
      rw [hEeq]
      refine (hLower i j b).trans ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg hF hf.le), ← ENNReal.ofReal_mul
        (mul_nonneg (mul_nonneg hF hf.le) (Real.exp_nonneg _))]
      apply ENNReal.ofReal_le_ofReal
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hij 2
      rw [sq_abs, mul_pow] at hsq
      have hs : (i : ℝ) ^ 2 / (4 * K ^ 2) ≤ (j : ℝ) ^ 2 / 2 + 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hh : (|(j : ℝ)| + 1) ^ 2 ≤ 2 * ((j : ℝ) ^ 2 + 1) := by
          nlinarith only [sq_nonneg (|(j : ℝ)| - 1), sq_abs (j : ℝ)]
        nlinarith only [hsq, mul_le_mul_of_nonneg_left hh (sq_nonneg K)]
      have hex : -k * (δ * (H ^ 2 + (j : ℝ) ^ 2) - 5) ≤
          5 * k + c / 2 + -c * H ^ 2 + -cᵢ * (i : ℝ) ^ 2 + -cⱼ * (j : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hs hc.le
        dsimp [cᵢ, cⱼ, c] at *
        linarith only [this, show k * δ / (4 * K ^ 2) * (i : ℝ) ^ 2 =
          k * δ * ((i : ℝ) ^ 2 / (4 * K ^ 2)) by ring]
      dsimp [F, f]
      simp_rw [mul_assoc C, ← Real.exp_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hex])) hC
    · simp [E, hij]
  have hL : P (⋃ (i : ℤ) (j : ℤ) (b : Bool), E i j b) ≤
      ENNReal.ofReal (2 * F * Gᵢ * Gⱼ * f) := by
    calc
      _ ≤ ∑' (i : ℤ) (j : ℤ) (b : Bool), P (E i j b) := by
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun i => ?_)
        refine (measure_iUnion_le _).trans (tsum_le_tsum fun j => measure_iUnion_le _)
      _ ≤ ∑' (i : ℤ) (j : ℤ) (_ : Bool), ENNReal.ofReal (F * f) *
          ENNReal.ofReal (Real.exp (-cᵢ * (i : ℝ) ^ 2)) *
          ENNReal.ofReal (Real.exp (-cⱼ * (j : ℝ) ^ 2)) :=
        tsum_le_tsum fun i => tsum_le_tsum fun j => tsum_le_tsum (hE i j)
      _ ≤ _ := by
        simp_rw [tsum_fintype (α := ℝ≥0∞) (β := Bool), Finset.sum_const, nsmul_eq_mul,
        Finset.card_univ, Fintype.card_bool, Nat.cast_ofNat]
        rw [show (∑' (i : ℤ) (j : ℤ), (2 : ℝ≥0∞) * (ENNReal.ofReal (F * f) *
            ENNReal.ofReal (Real.exp (-cᵢ * (i : ℝ) ^ 2)) *
            ENNReal.ofReal (Real.exp (-cⱼ * (j : ℝ) ^ 2)))) =
          2 * ENNReal.ofReal (F * f) *
            (∑' i : ℤ, ENNReal.ofReal (Real.exp (-cᵢ * (i : ℝ) ^ 2))) *
            (∑' j : ℤ, ENNReal.ofReal (Real.exp (-cⱼ * (j : ℝ) ^ 2))) by
              simp_rw [← mul_assoc, ENNReal.tsum_mul_left]
              simp_rw [ENNReal.tsum_mul_right]
              rw [ENNReal.tsum_mul_left]]
        have hprod := mul_le_mul' (mul_le_mul' (le_refl (2 * ENNReal.ofReal (F * f)))
          (tube_gaussian_sum hci)) (tube_gaussian_sum hcj)
        refine hprod.trans_eq ?_
        rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (F * f)),
          ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (F * f) * Gᵢ)]
        congr 1
        ring
  exact (measure_union_le _ _).trans <| (add_le_add hU hL).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    change ENNReal.ofReal (3 * C * f + 2 * F * Gᵢ * Gⱼ * f) =
      ENNReal.ofReal ((3 * C + 2 * F * Gᵢ * Gⱼ) * f)
    congr 1
    ring)

end FPPFluctuations.Tube
