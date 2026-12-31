/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19RydbergBinding.TrialSpectrum

/-! # Projection of the reciprocal regulator force -/

@[expose] public section

namespace Rydberg.Quiet

open Stage1Native Stage1Native.SharedAction LeanEinstein LeanEinstein.Stage2
open scoped BigOperators ComplexConjugate Topology
noncomputable section

/-- A link energy controls the live χ field at each site. The weight
comes from the face path from the source, with the native pin at its origin. -/
theorem packet_energy_controls_regulator_site {s : ℝ} (bg : PacketSource s)
    (n : ℕ) (x y : Packet) (i : CubicSite) :
    s * ‖y.2 i‖ ^ 2 ≤ 15000 * (1 + latticeRadius i) * packetEnergy bg n x y := by
  let m := RotatingEnergy.midpoint x y
  let d := y - x
  let E := packetEnergy bg n x y
  let r := latticeRadius i
  have hr : 0 ≤ r := lattice_radius_nonnegative i
  have hE : 0 ≤ E := packet_energy_nonnegative bg n x y
  have hs := bg.strength.1.le
  have hs1 := bg.strength.2
  have split : y.2 = m.2 + (1 / 2 : ℝ) • d.2 := by
    change y.2 = (2 : ℝ)⁻¹ • (x.2 + y.2) + (1 / 2 : ℝ) • (y.2 - x.2)
    module
  have clock := packet_clock_controls bg d
  have stiffNonneg := (packet_stiffness_cfl bg n m).1
  have energy : (1 / 2 : ℝ) * packetClock s d d + packetStiffness bg n m m ≤ E :=
    packet_energy_coercive bg n x y
  have stiff : packetStiffness bg n m m ≤ E := by
    linarith only [energy, packet_clock_nonnegative bg d]
  have dNorm : ‖d.2‖ ^ 2 ≤ 2 * E := by
    nlinarith only [clock, energy, stiffNonneg, sq_nonneg ‖d.1‖]
  obtain ⟨_, pin, spring, _⟩ := packet_spatial_budgets bg n m
  let B := springWork m.2 m.2
  have hB : 0 ≤ B := spring_nonnegative m.2
  have Bbound : B ≤ 361 * E := by dsimp [B]; linarith
  have pinbound : s * ‖m.2 0‖ ^ 2 ≤ 722 * E := by
    rw [Complex.normSq_eq_norm_sq] at pin
    linarith
  have faces := face_budget_from_native_spring m.2 B (directed_form_le_spring m.2)
  have site := regulator_path_control m.2 B hB faces i
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at site
  have midBound : s * ‖m.2 i‖ ^ 2 ≤ (1444 + 6498 * r) * E := by
    have sB : s * B ≤ 361 * E :=
      (mul_le_of_le_one_left hB hs1).trans Bbound
    change ‖m.2 i‖ ^ 2 ≤ 2 * ‖m.2 0‖ ^ 2 + 18 * r * B at site
    nlinarith only [mul_le_mul_of_nonneg_left site hs,
      mul_le_mul_of_nonneg_left sB hr, pinbound]
  have diffAt : ‖d.2 i‖ ^ 2 ≤ 2 * E := by
    have h := mass_at_site d.2 i
    rw [Complex.normSq_eq_norm_sq] at h
    exact h.trans dNorm
  have raw : ‖y.2 i‖ ^ 2 ≤ 2 * ‖m.2 i‖ ^ 2 + ‖d.2 i‖ ^ 2 / 2 := by
    have point : y.2 i = m.2 i + (1 / 2 : ℂ) * d.2 i := by
      rw [split]
      change m.2 i + ((1 / 2 : ℝ) : ℂ) * d.2 i = _
      norm_num
    have norm : ‖y.2 i‖ ≤ ‖m.2 i‖ + ‖d.2 i‖ / 2 := by
      rw [point]
      refine (norm_add_le _ _).trans_eq ?_
      norm_num [norm_mul, norm_div]
      ring
    have squared := pow_le_pow_left₀ (norm_nonneg _) norm 2
    nlinarith only [squared, sq_nonneg (‖m.2 i‖ - ‖d.2 i‖ / 2)]
  have diffSmall := (mul_le_of_le_one_left (sq_nonneg ‖d.2 i‖) hs1).trans diffAt
  change s * ‖y.2 i‖ ^ 2 ≤ 15000 * (1 + r) * E
  nlinarith only [mul_le_mul_of_nonneg_left raw hs, midBound, diffSmall, mul_nonneg hr hE, hE]

private theorem complex_multiply_apply (a : ℂ) (u : L2) (i : CubicSite) :
    (a • u) i = a * u i := rfl

private theorem packet_response_complex_scale {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (a : ℂ) (u : Packet) :
    packetResponse bg n (a • u) = a • packetResponse bg n u := by
  have stencilScale (f : Native.Profile) (i : CubicSite) :
      Native.stencil (fun j => a * f j) i = a * Native.stencil f i := by
    simp only [scalarC19Laplacian, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  let p := rotatingResident s n
  let c := radialProfile s
  have areaScale : Native.area p c (a • u.1 : L2) (a • u.2 : L2) =
      fun i => a * Native.area p c u.1 u.2 i := by
    funext i
    simp only [Native.area, complex_multiply_apply]
    ring
  have chiScale : ((a • u.2 : L2) : Native.Profile) = fun j => a * u.2 j := rfl
  have point (i : CubicSite) :
      (packetResponse bg n (a • u)).1 i = a * (packetResponse bg n u).1 i ∧
      (packetResponse bg n (a • u)).2 i = a * (packetResponse bg n u).2 i := by
    obtain ⟨h₁, h₂⟩ := packet_response_sites bg n (a • u) i
    obtain ⟨g₁, g₂⟩ := packet_response_sites bg n u i
    change (packetResponse bg n (a • u)).1 i = Native.matter p c
      (a • u.1 : L2) (a • u.2 : L2) i - (matterRate s 0 : ℂ) * (a • u.1 : L2) i at h₁
    change (packetResponse bg n (a • u)).2 i = Native.restoring p c
      (a • u.1 : L2) (a • u.2 : L2) i at h₂
    change (packetResponse bg n u).1 i = Native.matter p c u.1 u.2 i- _ at g₁
    change (packetResponse bg n u).2 i = Native.restoring p c u.1 u.2 i at g₂
    constructor
    · rw [h₁, g₁]
      simp only [Native.matter, areaScale, stencilScale, complex_multiply_apply]
      ring
    · rw [h₂, g₂]
      simp only [Native.restoring]
      rw [areaScale, chiScale, stencilScale, stencilScale]
      ring
  apply Prod.ext
  · apply lp.ext
    funext i
    exact (point i).1
  · apply lp.ext
    funext i
    exact (point i).2

private theorem work_imaginary_right (x y : L2) :
    work x (Complex.I • y) = (inner ℂ y x).im := by
  rw [work_comm, work, inner_smul_left]
  simp [Complex.mul_re]

/-- Error in the matter row when a radial trial is tested at a candidate stiffness. -/
def scalarTrialDefect {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (trial : L2) (q : ℝ) : L2 :=
  (packetResponse bg n (trial, 0)).1 - (q - matterRate s 0) • trial

/-- Reciprocity is valid for the full complex overlap, including its
imaginary part, which is needed to control the measured phase. -/
theorem live_trial_complex_reciprocity {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (u : Packet) (trial : L2) (q : ℝ) :
    inner ℂ trial (packetResponse bg n u).1 -
        ((q - matterRate s 0 : ℝ) : ℂ) * inner ℂ trial u.1 =
      inner ℂ (scalarTrialDefect bg n trial q) u.1 +
        inner ℂ (packetResponse bg n (trial, 0)).2 u.2 := by
  have re := native_projection_defect bg n u trial (q - matterRate s 0)
  have im := native_projection_defect bg n u (Complex.I • trial) (q - matterRate s 0)
  have entry : (Complex.I • (trial, 0) : Packet) = (Complex.I • trial, 0) := by
    simp [Prod.smul_mk]
  have force := packet_response_complex_scale bg n Complex.I (trial, 0)
  rw [entry] at force
  have trialScale : scalarTrialDefect bg n (Complex.I • trial) q =
      Complex.I • scalarTrialDefect bg n trial q := by
    unfold scalarTrialDefect
    rw [force]
    change Complex.I • (packetResponse bg n (trial, 0)).1 -
      (q - matterRate s 0) • (Complex.I • trial) = _
    rw [smul_sub, smul_comm]
  change _ = work (scalarTrialDefect bg n (Complex.I • trial) q) u.1+
    work (packetResponse bg n (Complex.I • trial, 0)).2 u.2 at im
  rw [trialScale, force] at im
  change _ = work (Complex.I • scalarTrialDefect bg n trial q) u.1+
    work (Complex.I • (packetResponse bg n (trial, 0)).2) u.2 at im
  apply Complex.ext
  · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.add_re]
    change work trial (packetResponse bg n u).1 - (q - matterRate s 0) * work trial u.1 = _
    rw [work_comm trial (packetResponse bg n u).1, work_comm trial u.1]
    exact re
  · rw [work_comm (Complex.I • scalarTrialDefect bg n trial q),
      work_comm (Complex.I • (packetResponse bg n (trial, 0)).2)] at im
    simp only [work_imaginary_right] at im
    simpa only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Complex.add_im] using im

/-- Ratio of the rotating matter profile to the local axial regulator amplitude. -/
def residentRatio (s : ℝ) (n : ℕ) (i : CubicSite) : ℂ :=
  rotatingResident s n i / (dentRadius s i : ℂ)

private theorem resident_ratio_normSq {s : ℝ} (bg : PacketSource s) (n : ℕ) (i : CubicSite) :
    Complex.normSq (residentRatio s n i) ≤ pointPopulation s i / 324 := by
  rw [residentRatio, Complex.normSq_div, rotating_resident_density bg n i, Complex.normSq_ofReal]
  apply div_le_div_of_nonneg_left (bg.population i).1 (by norm_num)
  nlinarith only [(bg.radius i).1, sq_nonneg (dentRadius s i - 18)]

private theorem resident_ratio_bounded {s : ℝ} (bg : PacketSource s) (n : ℕ) :
    BoundedField (residentRatio s n) :=
  ⟨2 / 324, by norm_num, fun i => (resident_ratio_normSq bg n i).trans
    (div_le_div_of_nonneg_right (bg.population i).2 (by norm_num))⟩

/-- Resident-to-radius multiplier used in the reciprocal force pairing. -/
def regulatorTest {s : ℝ} (bg : PacketSource s) (n : ℕ) (v : L2) : L2 :=
  multiply (residentRatio s n) (by exact resident_ratio_bounded bg n) v

/-- The reciprocal regulator test with the contribution at the origin removed. -/
def exteriorRegulatorTest {s : ℝ} (bg : PacketSource s) (n : ℕ) (v : L2) : L2 :=
  multiply (fun i => if i = 0 then 0 else residentRatio s n i)
    ⟨2 / 324, by norm_num, fun i => by
      change Complex.normSq (if i = 0 then 0 else residentRatio s n i) ≤ 2 / 324
      by_cases h : i = 0
      · norm_num [h]
      · rw [ite_eq_right h]
        exact (resident_ratio_normSq bg n i).trans
          (div_le_div_of_nonneg_right (bg.population i).2 (by norm_num))⟩ v

private theorem exterior_regulator_test_apply {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (v : L2) (i : CubicSite) :
    exteriorRegulatorTest bg n v i = (if i = 0 then 0 else residentRatio s n i) * v i := rfl

theorem regulator_test_split {s : ℝ} (bg : PacketSource s) (n : ℕ) (v : L2) :
    regulatorTest bg n v = lp.single 2 0 (regulatorTest bg n v 0)+
      exteriorRegulatorTest bg n v := by
  apply lp.ext
  funext i
  by_cases h : i = 0
  · subst i
    simp [exterior_regulator_test_apply]
  · rw [FunLike.coe_add, Pi.add_apply, lp.single_apply_ne _ _ _ h, zero_add,
    exterior_regulator_test_apply,
      ite_eq_right h]
    rfl

/-- Away from the source cube, the weighted live χ response is
fourth order in source strength at the squared-norm level. -/
theorem exterior_regulator_test_energy {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet) :
    ‖exteriorRegulatorTest bg (n + 1) y.2‖ ^ 2 ≤
      (15000 * (3 * 38 ^ 5 / (324 * 19 ^ 8)) * (∑' i : CubicSite,
        (1 + latticeRadius i) * c19SliceKernel i ^ 5))*
        s ^ 4 * packetEnergy bg n x y := by
  let v := exteriorRegulatorTest bg (n + 1) y.2
  let E := packetEnergy bg n x y
  let C := (15000 * (3 * 38 ^ 5 / (324 * 19 ^ 8)) : ℝ)
  let tail (i : CubicSite) := (1 + latticeRadius i) * c19SliceKernel i ^ 5
  have hE : 0 ≤ E := packet_energy_nonnegative bg n x y
  have hs := bg.strength.1
  have tailPos (i : CubicSite) : 0 ≤ tail i :=
    mul_nonneg (by linarith [lattice_radius_nonnegative i]) (pow_nonneg (green_nonnegative i) _)
  have each (i : CubicSite) : Complex.normSq (v i) ≤ C * s ^ 4 * E * tail i := by
    have point := packet_energy_controls_regulator_site bg n x y i
    by_cases hi : i = 0
    · subst i
      have rhs : 0 ≤ C * s ^ 4 * E * tail 0 :=
        mul_nonneg (by dsimp [C]; positivity) (tailPos 0)
      simpa [v, exterior_regulator_test_apply] using rhs
    have pop := exterior_population_bound s i hi hs.le (by linarith [(bg.radius i).1])
    have ratio := (resident_ratio_normSq bg (n + 1) i).trans
      (div_le_div_of_nonneg_right pop (by norm_num))
    have ratBound : Complex.normSq (residentRatio s (n + 1) i) ≤
        (3 * 38 ^ 5 / (324 * 19 ^ 8) : ℝ) * s ^ 5 * c19SliceKernel i ^ 5 := by
      convert ratio using 1
      ring
    have hmul := mul_le_mul_of_nonneg_right ratBound (sq_nonneg ‖y.2 i‖)
    have hpoint := mul_le_mul_of_nonneg_left point
      (show 0 ≤ (3 * 38 ^ 5 / (324 * 19 ^ 8) : ℝ) * s ^ 4 * c19SliceKernel i ^ 5 from
        mul_nonneg (by positivity) (pow_nonneg (green_nonnegative i) _))
    simp only [v, exterior_regulator_test_apply, ite_eq_right hi,
      Complex.normSq_mul, Complex.normSq_eq_norm_sq (y.2 i)]
    dsimp [tail, C, E]
    nlinarith only [hmul, hpoint]
  change ‖v‖ ^ 2 ≤ C * (∑' i, tail i) * s ^ 4 * E
  rw [← mass_eq]
  have htail : Summable tail := weighted_green_fifth_summable
  calc
    _ ≤ ∑' i, C * s ^ 4 * E * tail i :=
      (mass_summable v).tsum_le_tsum each (htail.mul_left _)
    _ = _ := by rw [htail.tsum_mul_left]; ring

theorem core_regulator_test_energy {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet) :
    ‖regulatorTest bg (n + 1) y.2 0‖ ^ 2 ≤
      (15000 * populationEnvelope 0 / 324) * packetEnergy bg n x y := by
  have rzero : latticeRadius 0 = 0 := by
    have coeff : (fun j : Fin 3 => ((0 : CubicSite) j : ℝ)) = 0 := by funext j; simp
    unfold latticeRadius
    rw [coeff]
    simp
  have p := packet_energy_controls_regulator_site bg n x y 0
  rw [rzero, add_zero, mul_one] at p
  have hpop := population_le_source_envelope s 0 ⟨bg.strength.1.le, bg.strength.2⟩ (bg.radius 0)
  have h := (resident_ratio_normSq bg (n + 1) 0).trans
    (div_le_div_of_nonneg_right hpop (by norm_num))
  rw [← Complex.normSq_eq_norm_sq, regulatorTest, multiply_apply,
    Complex.normSq_mul, Complex.normSq_eq_norm_sq (y.2 0)]
  have hp := mul_le_mul_of_nonneg_left p
    (div_nonneg (population_envelope_nonnegative 0) (by norm_num : (0 : ℝ) ≤ 324))
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg ‖y.2 0‖), hp]

/-- Matter bond contribution of a trial field after removing the onsite term. -/
def trialBondPart {s : ℝ} (bg : PacketSource s) (n : ℕ) (trial : L2) : L2 :=
  (packetResponse bg n (trial, 0)).1 - matterShift bg trial

theorem trial_bond_from_scalar_defect {s : ℝ} (bg : PacketSource s) (n : ℕ)
    (trial : L2) (q : ℝ) (i : CubicSite) :
    trialBondPart bg n trial i =
      scalarTrialDefect bg n trial q i + ((q - matterRate s i : ℝ) : ℂ) * trial i := by
  unfold trialBondPart scalarTrialDefect matterShift
  simp only [FunLike.coe_sub, Pi.sub_apply, multiply_apply, FunLike.coe_smul, Pi.smul_apply,
    Complex.real_smul,
    shiftedRate, Complex.ofReal_sub]
  ring

theorem radial_trial_uniform_detuning (k : ℝ) :
    ∃ C ≥ 0, ∀ s (_bg : PacketSource s) (i : CubicSite), |trialRate k s - matterRate s i| ≤ C * s
      := by
  obtain ⟨M, hM, green⟩ := c19_slice_kernel_inverse_distance_bound
  let Q := 38 * M + ((3 * 38 ^ 5 / 19 ^ 8) * M ^ 5 + 2 / 3)
  refine ⟨12 * k ^ 2 + Q, by dsimp [Q]; positivity, fun s bg i => ?_⟩
  have greenBound (j : CubicSite) : c19SliceKernel j ≤ M :=
    (le_abs_self _).trans ((green j).trans
      (div_le_self hM (by linarith [lattice_radius_nonnegative j])))
  have h := uniform_matter_rate s ⟨bg.strength.1.le, bg.strength.2⟩ bg.radius
    (fun j => (bg.population j).1) M hM greenBound i
  change |matterRate s i - 361| ≤ s * Q at h
  rw [show trialRate k s - matterRate s i =
    -(12 * k ^ 2 * s ^ 2) - (matterRate s i - 361) by unfold trialRate; ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 12 * k ^ 2 * s ^ 2)]
  have small : s ^ 2 ≤ s := by
    simpa only [pow_two] using mul_le_of_le_one_left bg.strength.1.le bg.strength.2
  have hsmall := mul_le_mul_of_nonneg_left small (show 0 ≤ 12 * k ^ 2 by positivity)
  nlinarith only [h, hsmall]

private theorem trial_bond_part_apply {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : L2)
    (i : CubicSite) : trialBondPart bg n u i =
      (2 / 361 : ℂ) * (dentRadius s i : ℂ) * stencilOp (areaOp bg n (u, 0)) i := by
  simp only [trialBondPart, packetResponse, add_sub_cancel_left, FunLike.coe_smul, Pi.smul_apply,
    Complex.real_smul, multiply_apply, radialProfile]
  norm_num
  ring

private theorem regulator_row_apply {s : ℝ} (bg : PacketSource s) (n : ℕ) (u : L2)
    (i : CubicSite) :
    (packetResponse bg n (u, 0)).2 i =
      -(2 / 361 : ℂ) * conj (rotatingResident s n i) * stencilOp (areaOp bg n (u, 0)) i := by
  simp only [packetResponse, map_zero, smul_zero, add_zero, zero_sub, FunLike.coe_neg, Pi.neg_apply,
    FunLike.coe_smul, Pi.smul_apply, Complex.real_smul, multiply_apply]
  norm_num
  ring

/-- The reciprocal force tested against live χ can be read using only
the trial's matter bond row and the live population-to-radius multiplier. -/
theorem regulator_pairing_exact {s : ℝ} (bg : PacketSource s) (n : ℕ) (trial v : L2) :
    inner ℂ (packetResponse bg n (trial, 0)).2 v =
      -inner ℂ (trialBondPart bg n trial) (regulatorTest bg n v) := by
  rw [← inner_neg_left]
  change (∑' i, inner ℂ ((packetResponse bg n (trial, 0)).2 i) (v i)) =
    ∑' i, inner ℂ ((-trialBondPart bg n trial) i) (regulatorTest bg n v i)
  apply tsum_congr
  intro i
  have radius : (dentRadius s i : ℂ) ≠ 0 := by
    exact_mod_cast (show dentRadius s i ≠ 0 by linarith [(bg.radius i).1])
  change v i * conj ((packetResponse bg n (trial, 0)).2 i) =
    regulatorTest bg n v i * conj ((-trialBondPart bg n trial) i)
  simp only [regulatorTest, multiply_apply, residentRatio, trial_bond_part_apply,
    regulator_row_apply,
    FunLike.coe_neg, Pi.neg_apply, map_neg, map_mul, Complex.conj_conj, Complex.conj_ofReal]
  field_simp [radius]

theorem live_regulator_pairing_split {s : ℝ} (bg : PacketSource s) (n : ℕ) (trial v : L2) :
    ‖inner ℂ (packetResponse bg n (trial, 0)).2 v‖ ≤
      ‖trialBondPart bg n trial‖ * ‖exteriorRegulatorTest bg n v‖+
      ‖trialBondPart bg n trial 0‖ * ‖regulatorTest bg n v 0‖ := by
  conv_lhs =>
    rw [regulator_pairing_exact, norm_neg, regulator_test_split, inner_add_right,
      lp.inner_single_right]
  refine (norm_add_le _ _).trans ?_
  rw [add_comm]
  apply add_le_add (norm_inner_le_norm _ _)
  change ‖regulatorTest bg n v 0 * conj (trialBondPart bg n trial 0)‖ ≤ _
  rw [norm_mul, Complex.norm_conj, mul_comm]

/-- On a binding-scale link with energy at most U·s, the regulator
contribution to the trial frequency defect is below order s².
Only the size of the incident spatial trial row is required here. -/
theorem live_regulator_pairing_on_binding_scale {s : ℝ} (bg : PacketSource s)
    (n : ℕ) (x y : Packet) (trial : L2) (U A B : ℝ)
    (hU : 0 ≤ U) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (energy : packetEnergy bg n x y ≤ U * s)
    (row : ‖trialBondPart bg (n + 1) trial‖ ≤ A * s)
    (atCore : ‖trialBondPart bg (n + 1) trial 0‖ ≤ B * s ^ 2) :
    ‖inner ℂ (packetResponse bg (n + 1) (trial, 0)).2 y.2‖ ≤
      (A * Real.sqrt ((15000 * (3 * 38 ^ 5 / (324 * 19 ^ 8))*
        (∑' i : CubicSite, (1 + latticeRadius i) * c19SliceKernel i ^ 5)) * U) +
        B * Real.sqrt ((15000 * populationEnvelope 0 / 324) * U)) * s ^ 2 * Real.sqrt s := by
  let C := (15000 * (3 * 38 ^ 5 / (324 * 19 ^ 8))*
    (∑' i : CubicSite, (1 + latticeRadius i) * c19SliceKernel i ^ 5) : ℝ)
  let D := 15000 * populationEnvelope 0 / 324
  have hs := bg.strength.1.le
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (by norm_num) (tsum_nonneg fun i =>
      mul_nonneg (by linarith [lattice_radius_nonnegative i]) (pow_nonneg (green_nonnegative i) _))
  have hD : 0 ≤ D := by dsimp [D]; positivity [population_envelope_nonnegative 0]
  have core : ‖regulatorTest bg (n + 1) y.2 0‖ ≤ Real.sqrt (D * U) * Real.sqrt s := by
    have h := (core_regulator_test_energy bg n x y).trans (mul_le_mul_of_nonneg_left energy hD)
    change ‖regulatorTest bg (n + 1) y.2 0‖ ^ 2 ≤ D * (U * s) at h
    rw [← mul_assoc] at h
    simpa [Real.sqrt_mul (mul_nonneg hD hU)] using Real.le_sqrt_of_sq_le h
  have ext : ‖exteriorRegulatorTest bg (n + 1) y.2‖ ≤
      Real.sqrt (C * U) * s ^ 2 * Real.sqrt s := by
    have h := (exterior_regulator_test_energy bg n x y).trans
      (mul_le_mul_of_nonneg_left energy (mul_nonneg hC (pow_nonneg hs _)))
    change ‖exteriorRegulatorTest bg (n + 1) y.2‖ ^ 2 ≤ C * s ^ 4 * (U * s) at h
    rw [show C * s ^ 4 * (U * s) = (C * U) * ((s ^ 2) ^ 2) * s by ring] at h
    simpa only [Real.sqrt_mul (mul_nonneg (mul_nonneg hC hU) (sq_nonneg (s ^ 2))),
      Real.sqrt_mul (mul_nonneg hC hU), Real.sqrt_sq (sq_nonneg s)] using Real.le_sqrt_of_sq_le h
  have total := (live_regulator_pairing_split bg (n + 1) trial y.2).trans (add_le_add
    (mul_le_mul row ext (norm_nonneg _) (mul_nonneg hA hs))
    (mul_le_mul atCore core (norm_nonneg _) (mul_nonneg hB (sq_nonneg s))))
  refine total.trans ?_
  change A * s * (Real.sqrt (C * U) * s ^ 2 * Real.sqrt s) + B * s ^ 2 * (Real.sqrt (D * U) *
    Real.sqrt s) ≤
    (A * Real.sqrt (C * U) + B * Real.sqrt (D * U)) * s ^ 2 * Real.sqrt s
  have small : A * s ≤ A := mul_le_of_le_one_right hA bg.strength.2
  have term := mul_le_mul_of_nonneg_right small
    (show 0 ≤ Real.sqrt (C * U) * s ^ 2 * Real.sqrt s by positivity)
  nlinarith only [term]

/-- The native reciprocal split bounds the complex overlap defect using
the scalar spatial error and the actual live regulator pairing. -/
theorem native_binding_force_bound {s : ℝ} (bg : PacketSource s) (n : ℕ) (x y : Packet)
    (trial : L2) (q U : ℝ) (energy : packetEnergy bg n x y ≤ U * s) :
    ‖inner ℂ trial (packetResponse bg (n + 1) y).1 -
      ((q - matterRate s 0 : ℝ) : ℂ) * inner ℂ trial y.1‖ ≤
      ‖scalarTrialDefect bg (n + 1) trial q‖ * Real.sqrt (15000 * U)+
        ‖inner ℂ (packetResponse bg (n + 1) (trial, 0)).2 y.2‖ := by
  have hmass := packet_energy_controls_matter bg n x y
  have scale : s * ‖y.1‖ ^ 2 ≤ s * (15000 * U) := by
    nlinarith only [hmass, energy]
  have mass : ‖y.1‖ ≤ Real.sqrt (15000 * U) :=
    Real.le_sqrt_of_sq_le (le_of_mul_le_mul_left scale bg.strength.1)
  rw [live_trial_complex_reciprocity]
  apply (norm_add_le _ _).trans
  apply add_le_add _ le_rfl
  exact (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_left mass (norm_nonneg _))

end
end Rydberg.Quiet
