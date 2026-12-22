/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs).
-/

module

public import LeanPool.ThreeFourStateParity.ThreeState.FastPairC6Denominator

/-! # Exact even modes of C.6 and uniformly bounded finite remainders -/

@[expose] public section

noncomputable section
open Matrix Finset Filter Set
open scoped Matrix.Norms.Operator Topology BigOperators

namespace C153.FastPairC6
open C153.BoundedLostMass C153.BoundedPhysical C153.FiniteSampleCH C153.ThreeStateC1
open C153.RegularFastSlow C153.RegularTwoState

/-- The combined two-positive-mark coefficient in the exceptional diagonal. -/
def νplus (m : PhysicalThree) : ℝ := m.rates 1 0 1 * m.rates 0 1 1 / fastExit m
/-- The combined two-negative-mark coefficient in the exceptional diagonal. -/
def νminus (m : PhysicalThree) : ℝ := m.rates 1 0 (-1) * m.rates 0 1 (-1) / fastExit m
/-- The sum of the exceptional nonnegative harmonic weights. -/
def harmonicMass (m : PhysicalThree) : ℝ := νplus m + νminus m

/-- The unnormalized return-pair coefficient with one positive and one zero mark. -/
def oddPlusRaw (m : PhysicalThree) : ℝ :=
  m.rates 1 0 0 * m.rates 0 1 1 + m.rates 1 0 1 * m.rates 0 1 0

/-- The unnormalized return-pair coefficient with one negative and one zero mark. -/
def oddMinusRaw (m : PhysicalThree) : ℝ :=
  m.rates 1 0 0 * m.rates 0 1 (-1) + m.rates 1 0 (-1) * m.rates 0 1 0

/-- The exceptional centered quadratic Laurent terms of the fast pair. -/
def highModes (m : PhysicalThree) (z : ℂ) : ℂ :=
  (νplus m : ℂ)*(z^2-1) + (νminus m : ℂ)*((z⁻¹)^2-1)

/-- The centered Laurent contribution of the two odd return-pair coefficients. -/
def oddModes (m : PhysicalThree) (z : ℂ) : ℂ :=
  ((oddPlusRaw m / fastExit m : ℝ) : ℂ)*(z-1) +
    ((oddMinusRaw m / fastExit m : ℝ) : ℂ)*(z⁻¹-1)

theorem positive_fastExit (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K)
    (hlarge : 2 * K ≤ d₂ m) : 0 < fastExit m :=
  (half_pos (h.positive₂.trans_le h.order12)).trans_le (fastExit_half_of_diagonal m K h hlarge)

theorem oddPlus_nonneg (m : PhysicalThree) : 0 ≤ oddPlusRaw m :=
  add_nonneg (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _))
    (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _))

theorem oddMinus_nonneg (m : PhysicalThree) : 0 ≤ oddMinusRaw m :=
  add_nonneg (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _))
    (mul_nonneg (m.rates_nonneg _ _ _) (m.rates_nonneg _ _ _))

theorem odd_mass_from_signed_pair (m : PhysicalThree) :
    2*(oddPlusRaw m+oddMinusRaw m) =
      unsignedRate m 1 0 * unsignedRate m 0 1 - signedRate m 1 0 * signedRate m 0 1 := by
  unfold oddPlusRaw oddMinusRaw unsignedRate signedRate
  ring

/-- The exact odd mass estimate uses the checked signed principal minor:
the odd convolution mass is half the unsigned/signed product gap.
No assumption about picking a minority sign is needed. -/
theorem odd_mass_le (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K)
    (hlarge : 2 * K ≤ d₂ m) :
    (oddPlusRaw m+oddMinusRaw m)/fastExit m ≤ K := by
  have hp := positive_fastExit m K h hlarge
  have hqp : unsignedRate m 1 0 * unsignedRate m 0 1 ≤ d₁ m*d₂ m :=
    mul_le_mul (unsignedRate_le_diagonal m (by decide : (1 : Fin 3) ≠ 0))
      (unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 1))
      (unsignedRate_nonneg _ _ _) (h.positive₂.le.trans h.order12)
  have hm := h.minor12
  unfold principalMinor at hm
  have hsmall : 2*(oddPlusRaw m + oddMinusRaw m) ≤ K*d₁ m := by
    rw [odd_mass_from_signed_pair, mul_comm (signedRate m 1 0)]
    linarith
  have hb := fastExit_half_of_diagonal m K h hlarge
  have hmul := mul_le_mul_of_nonneg_left hb h.nonneg
  apply (div_le_iff₀ hp).2
  linarith

private theorem norm_one_sub_pair (R : ℝ) (z : ℂ) (hz : z ∈ band R) :
    ‖z-1‖ ≤ 1+R ∧ ‖z⁻¹-1‖ ≤ 1+R := by
  constructor
  · simpa only [norm_one, add_comm R 1] using
      ((norm_sub_le z (1:ℂ)).trans (add_le_add hz.2.1 (le_refl ‖(1:ℂ)‖)))
  · simpa only [norm_one, add_comm R 1] using
      ((norm_sub_le z⁻¹ (1:ℂ)).trans (add_le_add hz.2.2 (le_refl ‖(1:ℂ)‖)))

theorem oddModes_norm_le (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (hlarge : 2 * K ≤ d₂ m) (z : ℂ) (hz : z ∈ band R) :
    ‖oddModes m z‖ ≤ (1+R)*K := by
  have hp := positive_fastExit m K h hlarge
  obtain ⟨hzf,hzg⟩ := norm_one_sub_pair R z hz
  let a := oddPlusRaw m / fastExit m
  let b := oddMinusRaw m / fastExit m
  have ha : 0 ≤ a := div_nonneg (oddPlus_nonneg m) hp.le
  have hb : 0 ≤ b := div_nonneg (oddMinus_nonneg m) hp.le
  have hab : a+b ≤ K := by
    change oddPlusRaw m / fastExit m + oddMinusRaw m / fastExit m ≤ K
    rw [← add_div]
    exact odd_mass_le m K h hlarge
  change ‖(a:ℂ)*(z-1)+(b:ℂ)*(z⁻¹-1)‖ ≤ _
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
  calc
    _ ≤ a*(1+R)+b*(1+R) :=
      add_le_add (mul_le_mul_of_nonneg_left hzf ha) (mul_le_mul_of_nonneg_left hzg hb)
    _ = (1+R)*(a+b) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hab (by linarith)

theorem fast_product_excess (m : PhysicalThree) (z : ℂ) (hz : z ≠ 0) :
    actualU m z 0 * actualV m z 0 -
      ((unsignedRate m 1 0 * unsignedRate m 0 1 : ℝ) : ℂ) =
      ((m.rates 1 0 1 * m.rates 0 1 1 : ℝ) : ℂ)*(z^2-1) +
      ((m.rates 1 0 (-1) * m.rates 0 1 (-1) : ℝ) : ℂ)*((z⁻¹)^2-1) +
      (oddPlusRaw m : ℂ)*(z-1)+(oddMinusRaw m : ℂ)*(z⁻¹-1) := by
  have hm : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  have hu : actualU m z 0 = rateLaurent m 1 0 z :=
    actual_offdiag_Laurent m (by decide : (1 : Fin 3) ≠ 0) z
  have hv : actualV m z 0 = rateLaurent m 0 1 z :=
    actual_offdiag_Laurent m (by decide : (0 : Fin 3) ≠ 1) z
  rw [hu,hv]
  norm_num [rateLaurent,hm, Finset.sum_insert, unsignedRate, oddPlusRaw, oddMinusRaw,
    _root_.zpow_neg, Complex.ofReal_add, Complex.ofReal_mul]
  field_simp
  ring

/-- The total rate of leaving a phase for a different phase. -/
def offExit (m : PhysicalThree) (j : Fin 3) : ℝ :=
  ∑ i ∈ (Finset.univ : Finset (Fin 3)).erase j, unsignedRate m i j

theorem offExit_nonneg (m : PhysicalThree) (j : Fin 3) : 0 ≤ offExit m j :=
  Finset.sum_nonneg fun i _ => unsignedRate_nonneg m i j

theorem diag_rate_split (m : PhysicalThree) (j : Fin 3) :
    diagonalRate m j = offExit m j + selfOddTwice m j := rfl

theorem diagonal_Laurent (m : PhysicalThree) (j : Fin 3) (z : ℂ) :
    m.tilted z j j = -(offExit m j : ℂ) +
      (m.rates j j 1 : ℂ)*(z-1) + (m.rates j j (-1) : ℂ)*(z⁻¹-1) := by
  have hm : Finset.Icc (-1 : ℤ) 1 = {-1,0,1} := by decide
  have he : m.exitRate j = offExit m j+unsignedRate m j j := by
    have h : m.exitRate j = ∑ i : Fin 3, unsignedRate m i j := by
      unfold Model.exitRate
      apply Finset.sum_congr rfl
      intro i _
      norm_num [unsignedRate, hm, Finset.sum_insert]
      ring
    rw [h, ← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
    rfl
  simp only [Model.tilted, Nat.cast_one, he, hm, ite_true, Complex.ofReal_add]
  norm_num [unsignedRate, Finset.sum_insert, _root_.zpow_neg, Complex.ofReal_add]
  ring

theorem slow_diag_norm_bound (m : PhysicalThree) (j : Fin 3) (R : ℝ)
    (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) :
    ‖m.tilted z j j‖ ≤ (1+R)*diagonalRate m j := by
  obtain ⟨hzf,hzg⟩ := norm_one_sub_pair R z hz
  have hA := offExit_nonneg m j
  have hplus := m.rates_nonneg j j 1
  have hminus := m.rates_nonneg j j (-1)
  rw [diagonal_Laurent]
  calc
    _ ≤ ‖(-(offExit m j : ℂ))‖ + ‖(m.rates j j 1 : ℂ)*(z-1)‖ +
      ‖(m.rates j j (-1) : ℂ)*(z⁻¹-1)‖ := (norm_add_le _ _).trans (add_le_add
        (norm_add_le _ _) le_rfl)
    _ ≤ offExit m j + m.rates j j 1*(1+R)+m.rates j j (-1)*(1+R) := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hA, abs_of_nonneg hplus, abs_of_nonneg hminus]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzf hplus))
        (mul_le_mul_of_nonneg_left hzg hminus)
    _ ≤ _ := by
      rw [diag_rate_split, selfOddTwice]
      nlinarith

/-- The same-phase marked terms and escape to the third phase in the slow diagonal. -/
def slowSelfAndThird (m : PhysicalThree) (z : ℂ) : ℂ :=
  -(unsignedRate m 2 1 : ℂ) + (m.rates 1 1 1 : ℂ)*(z-1) +
    (m.rates 1 1 (-1) : ℂ)*(z⁻¹-1)

theorem slow11_large_piece (m : PhysicalThree) (z : ℂ) :
    actualE m z 0 0 = -(unsignedRate m 0 1 : ℂ) + slowSelfAndThird m z := by
  change m.tilted z 1 1 = _
  rw [diagonal_Laurent]
  have hf : (Finset.univ : Finset (Fin 3)).erase 1 = {0,2} := by decide
  unfold offExit slowSelfAndThird
  rw [hf]
  norm_num [Finset.sum_insert, Complex.ofReal_add]
  ring

theorem slowSelfAndThird_norm (m : PhysicalThree) (K R : ℝ) (h : PairHypotheses m K)
    (hR : 1 ≤ R) (z : ℂ) (hz : z ∈ band R) :
    ‖slowSelfAndThird m z‖ ≤ (2+R)*K := by
  obtain ⟨_,_,hs,_⟩ := fastPair_bounds_C3 m h.order12 h.order23 h.positive₂ h.minor12 h.minor13
  obtain ⟨hzf,hzg⟩ := norm_one_sub_pair R z hz
  have hA := unsignedRate_nonneg m 2 1
  have hplus := m.rates_nonneg 1 1 1
  have hminus := m.rates_nonneg 1 1 (-1)
  unfold slowSelfAndThird
  calc
    _ ≤ ‖(-(unsignedRate m 2 1 : ℂ))‖ + ‖(m.rates 1 1 1 : ℂ)*(z-1)‖ +
      ‖(m.rates 1 1 (-1) : ℂ)*(z⁻¹-1)‖ := (norm_add_le _ _).trans (add_le_add
        (norm_add_le _ _) le_rfl)
    _ ≤ unsignedRate m 2 1 + m.rates 1 1 1*(1+R)+m.rates 1 1 (-1)*(1+R) := by
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hA, abs_of_nonneg hplus, abs_of_nonneg hminus]
      exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hzf hplus))
        (mul_le_mul_of_nonneg_left hzg hminus)
    _ ≤ _ := by
      unfold selfOddTwice at hs
      nlinarith

/-- The loss of returning mass caused by leakage through phase three. -/
def massDefect (m : PhysicalThree) : ℝ :=
  unsignedRate m 0 1 * unsignedRate m 2 0 / fastExit m

theorem massDefect_le (m : PhysicalThree) (K : ℝ) (h : PairHypotheses m K)
    (hlarge : 2 * K ≤ d₂ m) : 0 ≤ massDefect m ∧ massDefect m ≤ 2*K := by
  have hA := positive_fastExit m K h hlarge
  have hu := (fastExit_deficit_bound m K h).2.2
  have hv := unsignedRate_le_diagonal m (by decide : (0 : Fin 3) ≠ 1)
  have hmult : unsignedRate m 0 1 * unsignedRate m 2 0 ≤ K*d₁ m := by
    calc
      _ ≤ d₂ m*(K*d₁ m/d₂ m) :=
        mul_le_mul hv hu (unsignedRate_nonneg _ _ _) h.positive₂.le
      _ = _ := by field_simp [h.positive₂.ne']
  constructor
  · exact div_nonneg (mul_nonneg (unsignedRate_nonneg _ _ _) (unsignedRate_nonneg _ _ _)) hA.le
  · unfold massDefect
    apply (div_le_iff₀ hA).2
    have hh := mul_le_mul_of_nonneg_left (fastExit_half_of_diagonal m K h hlarge) h.nonneg
    nlinarith

theorem exitCenter_fast_exact (m : PhysicalThree) (z : ℂ) (hz : z ≠ 0)
    (hA : (fastExit m : ℂ) ≠ 0) :
    exitCenter m z 0 0 - highModes m z =
      slowSelfAndThird m z - (massDefect m : ℂ) + oddModes m z := by
  have hmass :
      (unsignedRate m 1 0 : ℂ) * (unsignedRate m 0 1 : ℂ) / (fastExit m : ℂ) -
        (unsignedRate m 0 1 : ℂ) = -(massDefect m : ℂ) := by
    unfold massDefect
    push_cast
    field_simp [hA]
    rw [fastExit_breakdown, Complex.ofReal_add]
    ring
  have hprod := congrArg (fun x : ℂ => x / (fastExit m : ℂ)) (fast_product_excess m z hz)
  simp only [Complex.ofReal_mul, div_eq_mul_inv] at hprod
  simp only [exitCenter, correctedCenter, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, vecMulVec_apply,
    slow11_large_piece, highModes, oddModes, νplus, νminus, Complex.ofReal_div, Complex.ofReal_mul]
  linear_combination hprod + hmass

/-- The actual remainder in (C6) is uniformly bounded independently of
the possibly divergent even harmonics, on a common fixed annular band. -/
theorem actual_C6_remainder_bound (m : PhysicalThree) (K R : ℝ)
    (h : PairHypotheses m K) (hR : 1 ≤ R) (hlarge : 2 * (1 + R) * K ≤ d₂ m)
    (z : ℂ) (hz : z ∈ band R) :
    ‖physicalChartC m z 0 0 - highModes m z‖ ≤ (2*R^2*(1+R)+5+2*R)*K := by
  have hb := large_implies_basic m K R h.nonneg hR hlarge
  have hA := positive_fastExit m K h hb
  have h1 := denominator_replacement_bound m K R h hR hlarge z hz 0 0
  have h2 := slowSelfAndThird_norm m K R h hR z hz
  have h3 := massDefect_le m K h hb
  have h4 := oddModes_norm_le m K R h hR hb z hz
  have he : physicalChartC m z 0 0 - highModes m z =
      (physicalChartC m z 0 0 - exitCenter m z 0 0) +
        (exitCenter m z 0 0 - highModes m z) := by ring
  rw [he, exitCenter_fast_exact m z hz.1 (Complex.ofReal_ne_zero.mpr hA.ne')]
  calc
    _ ≤ ‖physicalChartC m z 0 0 - exitCenter m z 0 0‖ +
      (‖slowSelfAndThird m z‖+‖(massDefect m : ℂ)‖+‖oddModes m z‖) :=
      (norm_add_le _ _).trans (add_le_add le_rfl
        ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)))
    _ ≤ _ := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h3.1]
      linarith [h3.2]

end C153.FastPairC6
