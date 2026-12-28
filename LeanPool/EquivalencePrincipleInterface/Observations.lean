/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.EquivalencePrincipleInterface.Attainment
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Admissible Eötvös measurements and signed displacement

A finite nonnegative interface width at positive scale gives a hesitance in
the half-open interval [0, 1). The physical coupling range [0, 1] then bounds
each modeled acceleration. An Eötvös ratio together with a signed displacement
second difference provides both a feasibility test and an acceleration
reconstruction when the ratio is nonzero. A measured ratio separated from
zero by more than its error budget also certifies the nonzero ratio needed
for the reconstruction. A shared field ceiling lets the error bound apply
pointwise to samples at different field strengths.
-/

namespace LeanPool.EquivalencePrincipleInterface

public section

private theorem exists_width_of_hesitance {H h : Rat} (hH : 0 < H) (h0 : 0 ≤ h) (h1 : h < 1) :
    ∃ sigma : Rat, 0 ≤ sigma ∧ hesitance sigma H = h := by
  let width := H * h / (1 - h)
  have hd := sub_pos.mpr h1
  have hw : 0 ≤ width := div_nonneg (mul_nonneg hH.le h0) hd.le
  refine ⟨width, hw, ?_⟩
  unfold hesitance
  apply (div_eq_iff (add_pos_of_pos_of_nonneg hH hw).ne').2
  dsimp [width]
  field_simp [hd.ne']
  ring

private theorem normalized_denominator_pos {h c1 c2 : Rat}
    (hh : 0 ≤ h) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) :
    0 < 2 + h * (c1 + c2) :=
  add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg hh (add_nonneg hc1 hc2))

/-- Limiting Eötvös ratio as width increases without bound at fixed scale and couplings. -/
@[expose] def eotvosWidthLimit (c1 c2 : Rat) : Rat :=
  2 * (c1 - c2) / (2 + c1 + c2)

private theorem eotvos_one_eq_widthLimit {g c1 c2 : Rat} (hg : g ≠ 0) :
    eotvos g 1 c1 c2 = eotvosWidthLimit c1 c2 := by
  rw [eotvos_formula hg]
  simp only [eotvosWidthLimit, mul_one, one_mul, add_assoc]

private theorem eotvosWidthLimit_swap (c1 c2 : Rat) :
    eotvosWidthLimit c2 c1 = -eotvosWidthLimit c1 c2 := by
  unfold eotvosWidthLimit
  rw [show 2 + c2 + c1 = 2 + c1 + c2 by ring]
  ring

private theorem eotvos_width_range_of_lt {g H c1 c2 : Rat} (hg : g ≠ 0) (hH : 0 < H)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc : c2 < c1) (eta : Rat) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ eotvos g (hesitance sigma H) c1 c2 = eta) ↔
      0 ≤ eta ∧ eta < eotvosWidthLimit c1 c2 := by
  constructor
  · rintro ⟨sigma, hs, hreadout⟩
    have hh0 := hesitance_nonneg hs hH
    have hh1 := hesitance_lt_one hs hH
    rw [← hreadout]
    constructor
    · rw [eotvos_formula hg]
      exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hh0) (sub_nonneg.mpr hc.le))
        (normalized_denominator_pos hh0 hc1 hc2).le
    · rw [← eotvos_one_eq_widthLimit hg]
      exact eotvos_mono_hesitance hg hc hh1 (normalized_denominator_pos hh0 hc1 hc2)
        (normalized_denominator_pos (by norm_num) hc1 hc2)
  · rintro ⟨heta, hlimit⟩
    unfold eotvosWidthLimit at hlimit
    have hcross := (lt_div_iff₀ (by linarith only [hc1, hc2])).1 hlimit
    have hden : 0 < 2 * (c1 - c2) - eta * (c1 + c2) := by
      linarith only [hcross, heta]
    have hh0 : 0 ≤ driveHesitance eta c1 c2 := by
      exact div_nonneg (mul_nonneg (by norm_num) heta) hden.le
    have hh1 : driveHesitance eta c1 c2 < 1 := by
      unfold driveHesitance
      apply (div_lt_iff₀ hden).2
      linarith only [hcross]
    obtain ⟨sigma, hsigma, hwidth⟩ := exists_width_of_hesitance hH hh0 hh1
    refine ⟨sigma, hsigma, ?_⟩
    rw [hwidth]
    exact driveHesitance_attains hg hden.ne' (normalized_denominator_pos hh0 hc1 hc2).ne'

private theorem eotvos_width_range_swap {g H c1 c2 eta : Rat} (hg : g ≠ 0) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ eotvos g (hesitance sigma H) c1 c2 = eta) ↔
      ∃ sigma : Rat, 0 ≤ sigma ∧ eotvos g (hesitance sigma H) c2 c1 = -eta := by
  constructor
  · rintro ⟨sigma, hsigma, h⟩
    exact ⟨sigma, hsigma, (eotvos_swap hg).trans (congrArg Neg.neg h)⟩
  · rintro ⟨sigma, hsigma, h⟩
    refine ⟨sigma, hsigma, (eotvos_swap hg).trans ?_⟩
    rw [h, neg_neg]

/-- At fixed nonnegative couplings and positive scale, the width can reach every ratio
between zero (included) and its limiting value (excluded), with the order set by the
coupling gap. Equal couplings give only zero. -/
theorem physical_eotvos_fixed_couplings_iff {g H c1 c2 : Rat} (hg : 0 < g) (hH : 0 < H)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (eta : Rat) :
    (∃ sigma : Rat, 0 ≤ sigma ∧ eotvos g (hesitance sigma H) c1 c2 = eta) ↔
      (c1 = c2 ∧ eta = 0) ∨
        (c2 < c1 ∧ 0 ≤ eta ∧ eta < eotvosWidthLimit c1 c2) ∨
        (c1 < c2 ∧ eotvosWidthLimit c1 c2 < eta ∧ eta ≤ 0) := by
  rcases lt_trichotomy c1 c2 with hlt | rfl | hgt
  · rw [eotvos_width_range_swap hg.ne', eotvos_width_range_of_lt hg.ne' hH hc2 hc1 hlt,
      eotvosWidthLimit_swap c1 c2]
    simp only [hlt, lt_asymm hlt, hlt.ne, false_and, false_or, true_and]
    constructor <;> rintro ⟨hlo, hhi⟩ <;>
      exact ⟨by linarith only [hhi, hlo], by linarith only [hhi, hlo]⟩
  · simp only [eotvos_equal_coupling hg.ne', lt_irrefl, true_and, false_and, or_false]
    constructor
    · rintro ⟨_, _, h⟩
      exact h.symm
    · intro h
      exact ⟨0, le_rfl, h.symm⟩
  · rw [eotvos_width_range_of_lt hg.ne' hH hc1 hc2 hgt]
    simp [hgt, hgt.ne', lt_asymm hgt]

/-- The physical domain uses nonnegative width and both couplings in [0, 1]. -/
@[expose] def AdmissiblePair (sigma c1 c2 : Rat) : Prop :=
  0 ≤ sigma ∧ (0 ≤ c1 ∧ c1 ≤ 1) ∧ (0 ≤ c2 ∧ c2 ≤ 1)

private theorem physical_accel_bounds {g h c : Rat} (hg : 0 < g)
    (hh0 : 0 ≤ h) (hh1 : h < 1) (hc : 0 ≤ c ∧ c ≤ 1) :
    g ≤ accel g h c ∧ accel g h c < 2 * g := by
  have hproduct := mul_nonneg hc.1 hh0
  have hproduct_lt : c * h < 1 := by
    have h := mul_le_mul_of_nonneg_right hc.2 hh0
    rw [one_mul] at h
    exact h.trans_lt hh1
  unfold accel
  exact ⟨by nlinarith only [mul_nonneg hg.le hproduct],
    by nlinarith only [mul_pos hg (sub_pos.mpr hproduct_lt)]⟩

/-- When both couplings are free in [0, 1], the exact attainable ratio range is (-2/3, 2/3). -/
theorem physical_eotvos_unit_couplings_iff {g H : Rat} (hg : 0 < g) (hH : 0 < H) (eta : Rat) :
    (∃ sigma c1 c2 : Rat, AdmissiblePair sigma c1 c2 ∧ eotvos g (hesitance sigma H) c1 c2 = eta) ↔
      -(2 / 3 : Rat) < eta ∧ eta < 2 / 3 := by
  constructor
  · rintro ⟨sigma, c1, c2, ⟨hs, hc1, hc2⟩, hreadout⟩
    have h1 := physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc1
    have h2 := physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc2
    have hden : 0 < accel g (hesitance sigma H) c1 + accel g (hesitance sigma H) c2 :=
      add_pos (hg.trans_le h1.1) (hg.trans_le h2.1)
    rw [← hreadout, eotvos]
    exact ⟨(lt_div_iff₀ hden).2 (by linarith only [h1.1, h2.2]),
      (div_lt_iff₀ hden).2 (by linarith only [h1.2, h2.1])⟩
  · rintro ⟨hlo, hhi⟩
    by_cases hs : 0 ≤ eta
    · have he := (eotvos_width_range_of_lt hg.ne' hH (by norm_num : (0 : Rat) ≤ 1)
        (show (0 : Rat) ≤ 0 from le_rfl) (by norm_num) eta).2
        ⟨hs, by
          have hlimit : eotvosWidthLimit 1 0 = 2 / 3 := by norm_num [eotvosWidthLimit]
          rwa [hlimit]⟩
      obtain ⟨sigma, hsigma, h⟩ := he
      exact ⟨sigma, 1, 0, ⟨hsigma, by norm_num, by norm_num⟩, h⟩
    · have he := (eotvos_width_range_of_lt hg.ne' hH (by norm_num : (0 : Rat) ≤ 1)
        (show (0 : Rat) ≤ 0 from le_rfl) (by norm_num) (-eta)).2
        ⟨by linarith only [hs], by
          have hlimit : eotvosWidthLimit 1 0 = 2 / 3 := by norm_num [eotvosWidthLimit]
          rw [hlimit]
          linarith only [hlo]⟩
      obtain ⟨sigma, hsigma, h⟩ := he
      have heq : eotvos g (hesitance sigma H) 0 1 = eta := by
        rw [eotvos_swap hg.ne', h, neg_neg]
      exact ⟨sigma, 0, 1, ⟨hsigma, by norm_num, by norm_num⟩, heq⟩

/-- Simultaneous feasibility means one admissible parameter choice realizes both readouts. -/
@[expose] def FeasiblePairReadouts (g H tau d0 u0 eta curvature : Rat) (n : Nat) : Prop :=
  ∃ sigma c1 c2 : Rat, AdmissiblePair sigma c1 c2 ∧
    eotvos g (hesitance sigma H) c1 c2 = eta ∧
      displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n = curvature

/-- Recover the two accelerations from the nonzero ratio and the signed displacement curvature. -/
@[expose] def recoveredAccelerations (tau eta curvature : Rat) : Rat × Rat :=
  let delta := curvature / (tau * tau)
  (delta / eta + delta / 2, delta / eta - delta / 2)

/-- Every admissible explanation of the same nonzero readout pair has the same accelerations. -/
theorem physical_readouts_identify_accelerations {g H tau d0 u0 sigma c1 c2 eta curvature : Rat}
    (hg : 0 < g) (hH : 0 < H) (htau : tau ≠ 0) (heta : eta ≠ 0)
    (hadm : AdmissiblePair sigma c1 c2) (hreadout : eotvos g (hesitance sigma H) c1 c2 = eta)
    (n : Nat)
    (hcurve : displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n =
      curvature) :
    (accel g (hesitance sigma H) c1, accel g (hesitance sigma H) c2) =
      recoveredAccelerations tau eta curvature := by
  obtain ⟨hs, hc1, hc2⟩ := hadm
  have h1 := physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc1
  have h2 := physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc2
  have hden : 0 < accel g (hesitance sigma H) c1 + accel g (hesitance sigma H) c2 :=
    add_pos (hg.trans_le h1.1) (hg.trans_le h2.1)
  have hdelta := delta_of_second_diff (delta := diffAccel g (hesitance sigma H) c1 c2)
    (d0 := d0) (u0 := u0) htau n
  change diffAccel g (hesitance sigma H) c1 c2 =
    displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n /
      (tau * tau) at hdelta
  rw [hcurve] at hdelta
  change accel g (hesitance sigma H) c1 - accel g (hesitance sigma H) c2 =
    curvature / (tau * tau) at hdelta
  have hratio := (div_eq_iff hden.ne').1 hreadout
  rw [hdelta] at hratio
  have hmean :
      (accel g (hesitance sigma H) c1 + accel g (hesitance sigma H) c2) / 2 =
        (curvature / (tau * tau)) / eta := by
    apply (eq_div_iff heta).2
    linarith only [hratio]
  apply Prod.ext <;> simp only [recoveredAccelerations] <;>
    linarith only [hmean, hdelta]

private theorem divided_error_bound {error denominator separation bound : Rat}
    (separationPositive : 0 < separation) (separated : separation ≤ |denominator|)
    (errorBound : |error| ≤ bound) : |error / denominator| ≤ bound / separation := by
  rw [abs_div]
  exact (div_le_div_of_nonneg_right errorBound (abs_nonneg _)).trans
    (div_le_div_of_nonneg_left ((abs_nonneg _).trans errorBound) separationPositive separated)

private theorem reconstructed_mean_error {exactRatio measuredRatio difference measuredDifference
    mean meanBound ratioError differenceError separation : Rat}
    (meanTimesRatio : mean * exactRatio = difference) (boundedMean : |mean| ≤ meanBound)
    (separationPositive : 0 < separation) (separated : separation ≤ |measuredRatio|)
    (ratioNoise : |measuredRatio - exactRatio| ≤ ratioError)
    (differenceNoise : |measuredDifference - difference| ≤ differenceError) :
    |measuredDifference / measuredRatio - mean| ≤
      differenceError / separation + meanBound * ratioError / separation := by
  have ratioNonzero : measuredRatio ≠ 0 := abs_pos.mp (separationPositive.trans_le separated)
  have ratioNumerator : |mean * (exactRatio - measuredRatio)| ≤ meanBound * ratioError := by
    rw [abs_mul, abs_sub_comm exactRatio measuredRatio]
    exact mul_le_mul boundedMean ratioNoise (abs_nonneg _) ((abs_nonneg _).trans boundedMean)
  have differenceForm : measuredDifference / measuredRatio - mean =
      (measuredDifference - mean * measuredRatio) / measuredRatio := by
    rw [sub_div, mul_div_cancel_right₀ _ ratioNonzero]
  have splitNumerator : measuredDifference - mean * measuredRatio =
      measuredDifference - difference + mean * (exactRatio - measuredRatio) := by
    rw [← meanTimesRatio]
    ring
  rw [differenceForm, splitNumerator, ← add_div]
  exact divided_error_bound separationPositive separated
    ((abs_add_le _ _).trans (add_le_add differenceNoise ratioNumerator))

private theorem reconstruction_component_error {exactRatio measuredRatio difference
    measuredDifference mean meanBound ratioError differenceError separation weight : Rat}
    (meanTimesRatio : mean * exactRatio = difference) (boundedMean : |mean| ≤ meanBound)
    (separationPositive : 0 < separation) (separated : separation ≤ |measuredRatio|)
    (ratioNoise : |measuredRatio - exactRatio| ≤ ratioError)
    (differenceNoise : |measuredDifference - difference| ≤ differenceError)
    (unitWeight : |weight| ≤ 1) :
    |(measuredDifference / measuredRatio + weight * (measuredDifference / 2)) -
      (mean + weight * (difference / 2))| ≤
      differenceError * (1 / separation + 1 / 2) + meanBound * ratioError / separation := by
  have meanError := reconstructed_mean_error meanTimesRatio boundedMean separationPositive
    separated ratioNoise differenceNoise
  have halfError : |weight * ((measuredDifference - difference) / 2)| ≤ differenceError / 2 := by
    rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : Rat) ≤ 2)]
    calc
      _ ≤ 1 * (differenceError / 2) := mul_le_mul unitWeight
        (div_le_div_of_nonneg_right differenceNoise (by norm_num : (0 : Rat) ≤ 2))
        (div_nonneg (abs_nonneg _) (by norm_num)) (by norm_num : (0 : Rat) ≤ 1)
      _ = _ := one_mul _
  have splitError :
      (measuredDifference / measuredRatio + weight * (measuredDifference / 2)) -
        (mean + weight * (difference / 2)) =
      (measuredDifference / measuredRatio - mean) +
        weight * ((measuredDifference - difference) / 2) := by
    rw [sub_div]
    ring
  rw [splitError]
  calc
    _ ≤ |measuredDifference / measuredRatio - mean| +
        |weight * ((measuredDifference - difference) / 2)| := abs_add_le _ _
    _ ≤ differenceError / separation + meanBound * ratioError / separation +
        differenceError / 2 := add_le_add meanError halfError
    _ = _ := by ring

/-- The componentwise error bound for an Eötvös ratio and signed curvature measurement. -/
@[expose] def accelerationReconstructionError
    (fieldBound tau separation ratioError curvatureError : Rat) : Rat :=
  curvatureError / (tau * tau) * (1 / separation + 1 / 2) +
    2 * fieldBound * ratioError / separation

/-- A measured ratio separated from zero by more than its error budget certifies
both reconstructed accelerations. The field may vary across samples below the
same field ceiling. Each sample uses its own displacement window and step size. -/
theorem physical_readout_reconstruction_error
    {g fieldBound H tau d0 u0 sigma c1 c2 measuredRatio measuredCurvature separation
      ratioError curvatureError : Rat}
    (fieldPositive : 0 < g) (fieldCeiling : g ≤ fieldBound) (scalePositive : 0 < H)
    (stepNonzero : tau ≠ 0) (admissible : AdmissiblePair sigma c1 c2)
    (ratioBudget : ratioError < separation) (separated : separation ≤ |measuredRatio|)
    (n : Nat)
    (ratioNoise : |measuredRatio - eotvos g (hesitance sigma H) c1 c2| ≤ ratioError)
    (curvatureNoise :
      |measuredCurvature -
        displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n| ≤
        curvatureError) :
    |(recoveredAccelerations tau measuredRatio measuredCurvature).1 -
        accel g (hesitance sigma H) c1| ≤
      accelerationReconstructionError fieldBound tau separation ratioError curvatureError ∧
    |(recoveredAccelerations tau measuredRatio measuredCurvature).2 -
        accel g (hesitance sigma H) c2| ≤
      accelerationReconstructionError fieldBound tau separation ratioError curvatureError := by
  let exactRatio := eotvos g (hesitance sigma H) c1 c2
  let exactCurvature := displacementCurvature tau (diffAccel g (hesitance sigma H) c1 c2) d0 u0 n
  let difference := exactCurvature / (tau * tau)
  let mean := difference / exactRatio
  change |measuredRatio - exactRatio| ≤ ratioError at ratioNoise
  have separationPositive : 0 < separation := ((abs_nonneg _).trans ratioNoise).trans_lt ratioBudget
  have exactRatioNonzero : exactRatio ≠ 0 := by
    intro zeroRatio
    rw [zeroRatio, sub_zero] at ratioNoise
    exact (not_lt_of_ge (separated.trans ratioNoise)) ratioBudget
  have exactPair := physical_readouts_identify_accelerations
    (eta := exactRatio) (curvature := exactCurvature)
    fieldPositive scalePositive stepNonzero exactRatioNonzero admissible rfl n rfl
  have firstExact : accel g (hesitance sigma H) c1 = mean + difference / 2 :=
    congrArg Prod.fst exactPair
  have secondExact : accel g (hesitance sigma H) c2 = mean - difference / 2 :=
    congrArg Prod.snd exactPair
  obtain ⟨width, firstCoupling, secondCoupling⟩ := admissible
  have firstBounds := physical_accel_bounds fieldPositive (hesitance_nonneg width scalePositive)
    (hesitance_lt_one width scalePositive) firstCoupling
  have secondBounds := physical_accel_bounds fieldPositive (hesitance_nonneg width scalePositive)
    (hesitance_lt_one width scalePositive) secondCoupling
  have meanBound : |mean| ≤ 2 * fieldBound := by
    have positive : 0 < mean := by linarith only [fieldPositive, firstBounds.1, secondBounds.1,
      firstExact, secondExact]
    rw [abs_of_pos positive]
    linarith only [fieldCeiling, firstBounds.2, secondBounds.2, firstExact, secondExact]
  have stepSquarePositive : 0 < tau * tau := mul_self_pos.mpr stepNonzero
  have differenceNoise : |measuredCurvature / (tau * tau) - difference| ≤
      curvatureError / (tau * tau) := by
    change |measuredCurvature / (tau * tau) - exactCurvature / (tau * tau)| ≤ _
    rw [← sub_div, abs_div, abs_of_pos stepSquarePositive]
    exact div_le_div_of_nonneg_right curvatureNoise stepSquarePositive.le
  have meanTimesRatio : mean * exactRatio = difference := div_mul_cancel₀ _ exactRatioNonzero
  constructor
  · rw [firstExact]
    simpa only [recoveredAccelerations, one_mul, accelerationReconstructionError] using
      reconstruction_component_error meanTimesRatio meanBound separationPositive separated
        ratioNoise differenceNoise (weight := 1) (by norm_num)
  · rw [secondExact]
    simpa only [recoveredAccelerations, neg_one_mul, sub_eq_add_neg,
        accelerationReconstructionError] using
      reconstruction_component_error meanTimesRatio meanBound separationPositive separated
        ratioNoise differenceNoise (weight := -1) (by norm_num)

private theorem realize_acceleration_pair {g H a1 a2 : Rat} (hg : 0 < g) (hH : 0 < H)
    (ha1 : g ≤ a1 ∧ a1 < 2 * g) (ha2 : g ≤ a2 ∧ a2 < 2 * g) :
    ∃ sigma c1 c2 : Rat, AdmissiblePair sigma c1 c2 ∧
      accel g (hesitance sigma H) c1 = a1 ∧ accel g (hesitance sigma H) c2 = a2 := by
  let x1 := (a1 - g) / g
  let x2 := (a2 - g) / g
  have hx1 : 0 ≤ x1 ∧ x1 < 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha1.1) hg.le,
      (div_lt_iff₀ hg).2 (by linarith only [ha1.2])⟩
  have hx2 : 0 ≤ x2 ∧ x2 < 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ha2.1) hg.le,
      (div_lt_iff₀ hg).2 (by linarith only [ha2.2])⟩
  let h := (max x1 x2 + 1) / 2
  have hmax0 := hx1.1.trans (le_max_left x1 x2)
  have hmax1 := max_lt_iff.mpr ⟨hx1.2, hx2.2⟩
  have hh0 : 0 < h := by dsimp [h]; linarith only [hmax0]
  have hh1 : h < 1 := by dsimp [h]; linarith only [hmax1]
  have hmaxh : max x1 x2 ≤ h := by dsimp [h]; linarith only [hmax1]
  have hc1 : 0 ≤ x1 / h ∧ x1 / h ≤ 1 :=
    ⟨div_nonneg hx1.1 hh0.le, (div_le_iff₀ hh0).2 (by simpa using (le_max_left x1 x2).trans hmaxh)⟩
  have hc2 : 0 ≤ x2 / h ∧ x2 / h ≤ 1 :=
    ⟨div_nonneg hx2.1 hh0.le, (div_le_iff₀ hh0).2 (by simpa using (le_max_right x1 x2).trans hmaxh)⟩
  obtain ⟨sigma, hsigma, hwidth⟩ := exists_width_of_hesitance hH hh0.le hh1
  refine ⟨sigma, x1 / h, x2 / h, ⟨hsigma, hc1, hc2⟩, ?_, ?_⟩ <;>
    simp only [hwidth, accel, div_mul_cancel₀ _ hh0.ne', x1, x2] <;>
    field_simp [hg.ne'] <;> ring

/-- A nonzero Eötvös ratio and a displacement curvature are simultaneously feasible
exactly when both recovered accelerations lie in the admissible interval [g, 2g). -/
theorem physical_nonzero_readouts_feasible_iff {g H tau d0 u0 eta curvature : Rat}
    (hg : 0 < g) (hH : 0 < H) (htau : tau ≠ 0) (heta : eta ≠ 0) (n : Nat) :
    FeasiblePairReadouts g H tau d0 u0 eta curvature n ↔
      (g ≤ (recoveredAccelerations tau eta curvature).1 ∧
        (recoveredAccelerations tau eta curvature).1 < 2 * g) ∧
      (g ≤ (recoveredAccelerations tau eta curvature).2 ∧
        (recoveredAccelerations tau eta curvature).2 < 2 * g) := by
  constructor
  · rintro ⟨sigma, c1, c2, hadm, hr, hk⟩
    rw [← physical_readouts_identify_accelerations hg hH htau heta hadm hr n hk]
    obtain ⟨hs, hc1, hc2⟩ := hadm
    exact ⟨physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc1,
      physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc2⟩
  · rintro ⟨ha1, ha2⟩
    obtain ⟨sigma, c1, c2, hadm, h1, h2⟩ := realize_acceleration_pair hg hH ha1 ha2
    have hdelta : diffAccel g (hesitance sigma H) c1 c2 = curvature / (tau * tau) := by
      rw [diffAccel, h1, h2]
      dsimp [recoveredAccelerations]
      ring
    have hden : 0 < accel g (hesitance sigma H) c1 + accel g (hesitance sigma H) c2 := by
      rw [h1, h2]
      exact add_pos (hg.trans_le ha1.1) (hg.trans_le ha2.1)
    refine ⟨sigma, c1, c2, hadm, ?_, ?_⟩
    · change 2 * diffAccel g (hesitance sigma H) c1 c2 /
        (accel g (hesitance sigma H) c1 + accel g (hesitance sigma H) c2) = eta
      apply (div_eq_iff hden.ne').2
      rw [hdelta, h1, h2]
      dsimp [recoveredAccelerations]
      field_simp [htau, heta]; ring
    · rw [sep_second_diff, hdelta]
      field_simp [htau]

/-- A zero Eötvös ratio and a signed displacement curvature are feasible together
exactly when the curvature is zero. -/
theorem physical_zero_readout_feasible_iff {g H tau d0 u0 curvature : Rat}
    (hg : 0 < g) (hH : 0 < H) (n : Nat) :
    FeasiblePairReadouts g H tau d0 u0 0 curvature n ↔ curvature = 0 := by
  constructor
  · rintro ⟨sigma, c1, c2, ⟨hs, hc1, hc2⟩, hreadout, hcurve⟩
    have h1 := physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc1
    have h2 := physical_accel_bounds hg (hesitance_nonneg hs hH) (hesitance_lt_one hs hH) hc2
    have hden : 0 < accel g (hesitance sigma H) c1 + accel g (hesitance sigma H) c2 :=
      add_pos (hg.trans_le h1.1) (hg.trans_le h2.1)
    change 2 * diffAccel g (hesitance sigma H) c1 c2 /
      (accel g (hesitance sigma H) c1 + accel g (hesitance sigma H) c2) = 0 at hreadout
    have hzero := (div_eq_iff hden.ne').1 hreadout
    have hdelta : diffAccel g (hesitance sigma H) c1 c2 = 0 := by linarith only [hzero]
    rw [sep_second_diff, hdelta, mul_zero] at hcurve
    exact hcurve.symm
  · intro h
    refine ⟨0, 0, 0, ⟨le_rfl, ⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, ?_, ?_⟩
    · simp [eotvos]
    · rw [sep_second_diff, diffAccel_equal_coupling, mul_zero, h]

end

end LeanPool.EquivalencePrincipleInterface
