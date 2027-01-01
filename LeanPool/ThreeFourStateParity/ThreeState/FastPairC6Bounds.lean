/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Harmonics

/-! # Bounded-h regular C.6: the full finite numerator has a fixed bound -/

@[expose] public section

noncomputable section
open Matrix Finset Filter Set
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.FastPairC6
open C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

theorem tilted_column_bound (m : PhysicalThree) (i j : Fin 3) (R : ℝ)
    (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) :
    ‖m.tilted z i j‖ ≤ (1+R)*diagonalRate m j := by
  by_cases hij : i = j
  · subst i
    exact slow_diag_norm_bound m j R hR z hz
  · rw [actual_offdiag_Laurent m hij]
    have hj := C153.BoundedPhysical.diagonalRate_nonneg m j
    exact (norm_rateLaurent_le m i j R hR z hz).trans
      ((mul_le_mul_of_nonneg_left (unsignedRate_le_diagonal m hij) (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hj))

theorem E_off_dominant_bound (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) (hij : i ≠ 0 ∨ j ≠ 0) :
    ‖actualE m z i j‖ ≤ 2*(1+R)*K := by
  obtain ⟨_,_,hs,ht⟩ := fastPair_bounds_C3 m h.order12 h.order23 h.positive₂ h.minor12 h.minor13
  have h23 : unsignedRate m 2 1 ≤ K := (le_add_of_nonneg_right (selfOdd_nonneg m 1)).trans hs
  by_cases hj : j = 0
  · subst j
    have hi := hij.resolve_right (by simp)
    have hie : i = 1 := by
      fin_cases i
      · exact (hi rfl).elim
      · rfl
    subst i
    change ‖m.tilted z 2 1‖ ≤ _
    rw [actual_offdiag_Laurent m (by decide : (2 : Fin 3) ≠ 1)]
    exact (norm_rateLaurent_le m _ _ R hR z hz).trans
      ((mul_le_mul_of_nonneg_left h23 (by linarith)).trans (by nlinarith [h.nonneg]))
  · have hje : j = 1 := by
      fin_cases j
      · exact (hj rfl).elim
      · rfl
    subst j
    change ‖m.tilted z i.succ 2‖ ≤ _
    exact (tilted_column_bound m i.succ 2 R hR z hz).trans
      ((mul_le_mul_of_nonneg_left ht (by linarith)).trans_eq (by ring))

theorem V_third_bound (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) :
    ‖actualV m z 1‖ ≤ R*(2*K) := by
  obtain ⟨_,_,_,ht⟩ := fastPair_bounds_C3 m h.order12 h.order23 h.positive₂ h.minor12 h.minor13
  change ‖m.tilted z 0 2‖ ≤ _
  rw [actual_offdiag_Laurent m (by decide : (0 : Fin 3) ≠ 2)]
  exact (norm_rateLaurent_le m _ _ R hR z hz).trans
    (mul_le_mul_of_nonneg_left
      ((unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 2)).trans ht) (by linarith))

theorem U_third_bound (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) :
    ‖actualU m z 1‖ ≤ R*(K*d₁ m/d₂ m) := by
  change ‖m.tilted z 2 0‖ ≤ _
  rw [actual_offdiag_Laurent m (by decide : (2 : Fin 3) ≠ 0)]
  exact (norm_rateLaurent_le m _ _ R hR z hz).trans
    (mul_le_mul_of_nonneg_left (fastExit_deficit_bound m K h).2.2 (by linarith))

theorem exit_outer_off_dominant_norm (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * K ≤ d₂ m) (z : ℂ) (hz : z ∈ band R)
    (i j : Fin 2) (hij : i ≠ 0 ∨ j ≠ 0) :
    ‖actualU m z i * actualV m z j / (fastExit m : ℂ)‖ ≤ 2*R^2*K := by
  have hA := positive_fastExit m K h hlarge
  have hr : 0 ≤ R := by linarith
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hA]
  apply (div_le_iff₀ hA).2
  by_cases hj : j = 0
  · subst j
    have hi := hij.resolve_right (by simp)
    have hie : i = 1 := by
      fin_cases i
      · exact (hi rfl).elim
      · rfl
    subst i
    have hhalf := fastExit_half_of_diagonal m K h hlarge
    calc
      _ ≤ (R*(K*d₁ m/d₂ m)) * (R*d₂ m) :=
        mul_le_mul (U_third_bound m K R h hR z hz) (V_norm_bound m K R h hR z hz 0)
          (norm_nonneg _) (mul_nonneg hr (div_nonneg
            (mul_nonneg h.nonneg (h.positive₂.le.trans h.order12)) h.positive₂.le))
      _ = (2*R^2*K)*(d₁ m/2) := by field_simp [h.positive₂.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hhalf
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) h.nonneg)
  · have hje : j = 1 := by
      fin_cases j
      · exact (hj rfl).elim
      · rfl
    subst j
    calc
      _ ≤ (R*fastExit m)*(R*(2*K)) :=
        mul_le_mul (U_norm_bound m R hR z hz i) (V_third_bound m K R h hR z hz)
          (norm_nonneg _) (mul_nonneg hr hA.le)
      _ = _ := by ring

theorem exitCenter_component (m : PhysicalThree) (z : ℂ) (i j : Fin 2) :
    exitCenter m z i j = actualE m z i j + actualU m z i * actualV m z j / (fastExit m : ℂ) := by
  change actualE m z i j + (fastExit m : ℂ)⁻¹*(actualU m z i*actualV m z j) = _
  rw [div_eq_mul_inv, mul_comm ((fastExit m : ℂ)⁻¹)]

theorem schur_off_dominant_norm (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * (1 + R) * K ≤ d₂ m) (z : ℂ) (hz : z ∈ band R)
    (i j : Fin 2) (hij : i ≠ 0 ∨ j ≠ 0) :
    ‖physicalChartC m z i j‖ ≤ (2*R^2*(1+R)+2*(1+R)+2*R^2)*K := by
  have h1 := denominator_replacement_bound m K R h hR hlarge z hz i j
  have h2 := E_off_dominant_bound m K R h hR z hz i j hij
  have h3 := exit_outer_off_dominant_norm m K R h hR
    (large_implies_basic m K R h.nonneg hR hlarge) z hz i j hij
  calc
    _ ≤ ‖physicalChartC m z i j-exitCenter m z i j‖+‖exitCenter m z i j‖ := by
      have hsum := norm_add_le (physicalChartC m z i j-exitCenter m z i j) (exitCenter m z i j)
      rwa [sub_add_cancel] at hsum
    _ ≤ ‖physicalChartC m z i j-exitCenter m z i j‖ +
      (‖actualE m z i j‖+‖actualU m z i*actualV m z j/(fastExit m : ℂ)‖) := by
      rw [exitCenter_component]
      exact add_le_add le_rfl (norm_add_le _ _)
    _ ≤ _ := by linarith

theorem highModes_norm_bound (m : PhysicalThree) (K R H : ℝ)
    (h : PairHypotheses m K) (hR : 1 ≤ R) (hlarge : 2 * K ≤ d₂ m)
    (hh : harmonicMass m ≤ H) (z : ℂ) (hz : z ∈ band R) :
    ‖highModes m z‖ ≤ (R^2+1)*H := by
  have hA := positive_fastExit m K h hlarge
  have hp : 0 ≤ νplus m :=
    div_nonneg (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _)) hA.le
  have hm : 0 ≤ νminus m :=
    div_nonneg (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _)) hA.le
  have hr : 0 ≤ R := by linarith
  have hb₁ : ‖z^2-1‖ ≤ R^2+1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow, norm_one]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg z) hz.2.1 2) le_rfl
  have hb₂ : ‖(z⁻¹)^2-1‖ ≤ R^2+1 := by
    apply (norm_sub_le _ _).trans
    rw [norm_pow, norm_one]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg z⁻¹) hz.2.2 2) le_rfl
  unfold highModes
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp, abs_of_nonneg hm]
  calc
    _ ≤ νplus m*(R^2+1)+νminus m*(R^2+1) :=
      add_le_add (mul_le_mul_of_nonneg_left hb₁ hp) (mul_le_mul_of_nonneg_left hb₂ hm)
    _ = (R^2+1)*harmonicMass m := by unfold harmonicMass; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hh (by positivity)

/-- The uniform Schur-center bound in the bounded-harmonic-mass branch. -/
def Cbound (K R H : ℝ) : ℝ :=
  (2*R^2*(1+R)+7+2*R+2*R^2)*K + (R^2+1)*H

theorem bounded_h_schur_norm (m : PhysicalThree) (K R H : ℝ)
    (h : PairHypotheses m K) (hH : 0 ≤ H) (hR : 1 ≤ R)
    (hlarge : 2 * (1 + R) * K ≤ d₂ m) (hh : harmonicMass m ≤ H)
    (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) : ‖physicalChartC m z i j‖ ≤ Cbound K R H := by
  by_cases hdom : i = 0 ∧ j = 0
  · obtain ⟨rfl,rfl⟩ := hdom
    have h1 := actual_C6_remainder_bound m K R h hR hlarge z hz
    have h2 := highModes_norm_bound m K R H h hR
      (large_implies_basic m K R h.nonneg hR hlarge) hh z hz
    calc
      _ ≤ ‖physicalChartC m z 0 0-highModes m z‖+‖highModes m z‖ := by
        have hsum := norm_add_le (physicalChartC m z 0 0-highModes m z) (highModes m z)
        rwa [sub_add_cancel] at hsum
      _ ≤ (2*R^2*(1+R)+5+2*R)*K+(R^2+1)*H := add_le_add h1 h2
      _ ≤ _ := by
        unfold Cbound
        have hq := mul_nonneg (sq_nonneg R) h.nonneg
        linarith [h.nonneg]
  · have hn : i ≠ 0 ∨ j ≠ 0 := not_and_or.mp hdom
    have h1 := schur_off_dominant_norm m K R h hR hlarge z hz i j hn
    unfold Cbound
    have hHR := mul_nonneg hH (sq_nonneg R)
    linarith [h.nonneg]

/-- Multiplying the genuine C by D/a₁ yields a finite Laurent numerator.
It is bounded when h is bounded; no interchange of inverse and limit
at a singular D is used. -/
def centerNumerator (m : PhysicalThree) (z : ℂ) (i j : Fin 2) : ℂ :=
  actualE m z i j*(actualD m z/(fastExit m : ℂ)) +
    actualU m z i*actualV m z j/(fastExit m : ℂ)

theorem centerNumerator_factor (m : PhysicalThree) (z : ℂ) (i j : Fin 2) (hD : actualD m z ≠ 0) :
    centerNumerator m z i j = physicalChartC m z i j*(actualD m z/(fastExit m : ℂ)) := by
  unfold centerNumerator
  simp only [physicalChartC, correctedCenter, Matrix.add_apply,
    Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  rw [add_mul]
  congr 1
  ring_nf
  field_simp

theorem bounded_h_numerator_norm (m : PhysicalThree) (K R H : ℝ)
    (h : PairHypotheses m K) (hH : 0 ≤ H) (hR : 1 ≤ R)
    (hlarge : 2 * (1 + R) * K ≤ d₂ m) (hh : harmonicMass m ≤ H)
    (z : ℂ) (hz : z ∈ band R) (i j : Fin 2) :
    ‖centerNumerator m z i j‖ ≤ 2*Cbound K R H := by
  have hb := large_implies_basic m K R h.nonneg hR hlarge
  have hA := positive_fastExit m K h hb
  have hD := D_norm_lower m K R h hR hlarge z hz
  have hDz := norm_pos_iff.mp ((half_pos hA).trans_le hD)
  have hratio := D_ratio_error m K R h hR hb z hz
  have hsmall : (1+R)*K/d₂ m ≤ 1/2 := (div_le_iff₀ h.positive₂).2 (by linarith)
  have hDnorm : ‖actualD m z/(fastExit m : ℂ)‖ ≤ 2 := by
    have ht := norm_add_le (actualD m z/(fastExit m : ℂ) - (1:ℂ)) (1:ℂ)
    rw [sub_add_cancel, norm_one] at ht
    have hq := hratio.trans hsmall
    linarith
  have hC := bounded_h_schur_norm m K R H h hH hR hlarge hh z hz i j
  have hCn : 0 ≤ Cbound K R H := (norm_nonneg _).trans hC
  rw [centerNumerator_factor m z i j hDz, norm_mul]
  exact (mul_le_mul hC hDnorm (norm_nonneg _) hCn).trans_eq (mul_comm _ _)

end C153.FastPairC6
