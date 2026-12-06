/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CPNoiseTail
public import LeanPool.FiniteStrictKMSLocality.C113PhysicalResetChannel

/-! Literal DRE13 §6–7 physical-family Eq.33, Eq.36 and Eq.37.
The norms below are the L2 operator norm and the previously proved genuine
all-input, all-finite-ancilla diamond norm. Scientific novelty is not asserted. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113Physical

/-- The real part of the modular trace mean of the physical intensity. -/
def alpha (N : ℕ) : ℝ := (C113.traceMean (modularWeight N) (intensity N)).re

lemma traceMean_eq_alpha (N : ℕ) :
    C113.traceMean (modularWeight N) (intensity N) = (alpha N : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using C113.traceMean_im (modularWeight_posDef N) (intensity_posDef N).posSemidef

lemma lift_trace_eq (N : ℕ) :
    Matrix.trace (lift N) = (alpha N : ℂ) * (2 ^ N : ℂ) := by
  have hd : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h := traceMean_eq_alpha N
  unfold C113.traceMean at h
  rw [basis_card] at h
  push_cast at h
  exact (div_eq_iff hd).mp h

lemma alpha_pos (N : ℕ) : 0 < alpha N := by
  have ht := C113.positiveLift_trace_pos (modularWeight_posDef N) (intensity_posDef N)
  change 0 < (Matrix.trace (lift N)).re at ht
  rw [lift_trace_eq] at ht
  norm_cast at ht
  have hd : (0 : ℝ) < 2 ^ N := pow_pos (by norm_num) _
  nlinarith

lemma centeredJump_strength (N : ℕ) :
    Matrix.trace ((centeredJump N)ᴴ * centeredJump N) / (2 ^ N : ℂ) =
      1 - (alpha N : ℂ)^2 := by
  have hd : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hq := (div_eq_iff hd).mp (intensity_normalized_trace N)
  have ht := lift_trace_eq N
  rw [centeredJump, C113.centeredLift_intensity (modularWeight_posDef N)
    (intensity_posDef N).posSemidef, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose,
    Matrix.trace_one, traceMean_eq_alpha, basis_card]
  simp only [smul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  change (Matrix.trace (intensity N) - (alpha N : ℂ) *
    (Matrix.trace (lift N) + star (Matrix.trace (lift N))) +
      (alpha N : ℂ)^2 * (2 ^ N : ℂ)) / (2 ^ N : ℂ) = _
  rw [hq, ht]
  simp only [one_mul, star_mul, Complex.star_def, Complex.conj_ofReal,
    map_pow, map_ofNat]
  field_simp
  ring

lemma alpha_sq_le_one (N : ℕ) : alpha N ^ 2 ≤ 1 := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (centeredJump N)).trace_nonneg
  have ht := centeredJump_strength N
  have hd : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  have he := (div_eq_iff hd).mp ht
  rw [he] at hp
  norm_cast at hp
  push_cast at hp
  have hdpos : (0 : ℝ) < 2 ^ N := pow_pos (by norm_num) _
  nlinarith

lemma alpha_le_one (N : ℕ) : alpha N ≤ 1 := by
  have ha := alpha_pos N
  have hs := alpha_sq_le_one N
  nlinarith

lemma lift_norm_sq (N : ℕ) : ‖lift N‖ ^ 2 = ‖intensity N‖ := by
  rw [pow_two, ← Matrix.l2_opNorm_conjTranspose_mul_self,
    show (lift N)ᴴ * lift N = intensity N from
      C113.positiveLift_intensity (modularWeight_posDef N) (intensity_posDef N).posSemidef]

lemma centeredJump_norm_lt_five_halves (N : ℕ) : ‖centeredJump N‖ < 5 / 2 := by
  have hl := lift_norm_sq N
  have hq := intensity_norm_lt_two N
  have hc : ‖centeredJump N‖ ≤ ‖lift N‖ + alpha N := by
    change ‖lift N - C113.traceMean (modularWeight N) (intensity N) • (1 : Op N)‖ ≤ _
    calc
      _ ≤ ‖lift N‖ + ‖C113.traceMean (modularWeight N) (intensity N) • (1 : Op N)‖ :=
        norm_sub_le _ _
      _ = ‖lift N‖ + alpha N := by
        rw [traceMean_eq_alpha, norm_smul, norm_one, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (alpha_pos N)]
  have ha := alpha_le_one N
  nlinarith [norm_nonneg (lift N)]

/-- The normalized Gibbs weights used in the reset channel. -/
def resetWeights (N : ℕ) : Basis N → ℝ :=
  C113.resetGibbsWeights 4 (energy (N := N))

lemma resetWeights_nonneg (N : ℕ) (x : Basis N) : 0 ≤ resetWeights N x :=
  C113.resetGibbsWeights_nonneg 4 _ x

lemma resetWeights_sum (N : ℕ) : ∑ x, resetWeights N x = 1 :=
  C113.resetGibbsWeights_sum 4 _

/-- The jump intensity of the centered Gibbs reset family. -/
def resetNoiseIntensity (N : ℕ) : Op N :=
  C113.jumpIntensity (C113.centeredResetJump (resetWeights N))

/-- The reference noise map from the unperturbed physical jump. -/
def referenceNoise {N : ℕ} (hN : 1 ≤ N) : Op N →ₗ[ℂ] Op N :=
  (C113.conjugationOperator (pauliZ (firstSite hN))).toLinearMap

/-- The physical noise map for the reset-perturbed jump family. -/
def physicalNoise {N : ℕ} (hN : 1 ≤ N) (a : ℝ) : Op N →ₗ[ℂ] Op N :=
  referenceNoise hN + C113.SchattenOne.cpNoiseTail (centeredJump N) (resetWeights N) a

lemma physicalNoise_eq_source {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    physicalNoise hN a = referenceNoise hN +
      (a : ℂ) • (C113.conjugationOperator (centeredJump N)).toLinearMap +
      (a : ℂ) • (C113.noiseOperator (C113.centeredResetJump (resetWeights N))).toLinearMap := by
  simp only [physicalNoise, C113.SchattenOne.cpNoiseTail, smul_add, add_assoc]

lemma resetNoiseIntensity_eq (N : ℕ) :
    resetNoiseIntensity N = (1 + 1 / (2 ^ N : ℂ)^2) • (1 : Op N) -
      (2 / (2 ^ N : ℂ)) • gibbsState N := by
  rw [resetNoiseIntensity, C113.centeredResetJump_intensity _
    (resetWeights_nonneg N) (resetWeights_sum N), basis_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat]
  rw [gibbsState, C113.diagonalGibbs_eq_diagonal]
  rfl

lemma dimension_ge_two {N : ℕ} (hN : 1 ≤ N) : (2 : ℝ) ≤ 2 ^ N := by
  exact_mod_cast (show 2 ≤ 2 ^ N from by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ 2) hN)

lemma resetNoiseIntensity_norm_le {N : ℕ} (hN : 1 ≤ N) : ‖resetNoiseIntensity N‖ ≤ 5 / 4 := by
  have hd := dimension_ge_two hN
  have hb := (C113.centeredResetJump_intensity_bounds (resetWeights N)
    (resetWeights_nonneg N) (resetWeights_sum N)).2
  rw [basis_card] at hb
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
  have he : resetNoiseIntensity N ≤
      ((1 + 1 / (2 ^ N : ℝ)^2 : ℝ) : ℂ) • (1 : Op N) := by
    exact Matrix.le_iff.mpr hb
  have hm := CStarAlgebra.norm_le_norm_of_le_of_nonneg he
    (C113.SchattenOne.jumpIntensity_posSemidef (C113.centeredResetJump (resetWeights N))).nonneg
  rw [norm_smul, norm_one, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hm
  have hi : 1 / (2 ^ N : ℝ)^2 ≤ 1 / 4 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)).mpr
    nlinarith
  linarith

lemma resetNoiseIntensity_lower {N : ℕ} (hN : 1 ≤ N) :
    ((1 / 4 : ℝ) : ℂ) • (1 : Op N) ≤ resetNoiseIntensity N := by
  have hd := dimension_ge_two hN
  have hb := (C113.centeredResetJump_intensity_bounds (resetWeights N)
    (resetWeights_nonneg N) (resetWeights_sum N)).1
  rw [basis_card] at hb
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hb
  have he : (((1 - 1 / (2 ^ N : ℝ))^2 : ℝ) : ℂ) • (1 : Op N) ≤
      resetNoiseIntensity N := Matrix.le_iff.mpr hb
  apply le_trans ?_ he
  apply smul_le_smul_of_nonneg_right ?_ (zero_le_one : (0 : Op N) ≤ 1)
  have hi : 1 / (2 ^ N : ℝ) ≤ 1 / 2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)).mpr
    linarith
  exact_mod_cast (show (1 / 4 : ℝ) ≤ (1 - 1 / (2 ^ N : ℝ))^2 from by nlinarith)

lemma actual_tail_intensity_norm_lower {N : ℕ} (hN : 1 ≤ N) :
    1 / 4 ≤ ‖(centeredJump N)ᴴ * centeredJump N + resetNoiseIntensity N‖ := by
  have hp := (Matrix.posSemidef_conjTranspose_mul_self (centeredJump N)).nonneg
  have he : ((1 / 4 : ℝ) : ℂ) • (1 : Op N) ≤
      (centeredJump N)ᴴ * centeredJump N + resetNoiseIntensity N :=
    (resetNoiseIntensity_lower hN).trans (le_add_of_nonneg_left hp)
  have hn := CStarAlgebra.norm_le_norm_of_le_of_nonneg he
    (by positivity : (0 : Op N) ≤ ((1 / 4 : ℝ) : ℂ) • 1)
  simpa [norm_smul] using hn

lemma actual_tail_intensity_norm_lt_eight {N : ℕ} (hN : 1 ≤ N) :
    ‖(centeredJump N)ᴴ * centeredJump N + resetNoiseIntensity N‖ < 8 := by
  have hc := centeredJump_norm_lt_five_halves N
  have hr := resetNoiseIntensity_norm_le hN
  have ht := norm_add_le ((centeredJump N)ᴴ * centeredJump N) (resetNoiseIntensity N)
  rw [Matrix.l2_opNorm_conjTranspose_mul_self] at ht
  nlinarith [norm_nonneg (centeredJump N)]

/-- Source Eq.36 for the actual 2^N-dimensional centered compatible CP noise. -/
theorem physicalNoise_diamond_error_eq {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    C113.SchattenOne.diamondNorm (physicalNoise hN a - referenceNoise hN) =
      a * ‖(centeredJump N)ᴴ * centeredJump N + resetNoiseIntensity N‖ := by
  rw [physicalNoise, add_sub_cancel_left]
  rw [C113.SchattenOne.cpNoiseTail_diamondNorm_eq _ _
    (resetWeights_nonneg N) (resetWeights_sum N) ha]
  rw [resetNoiseIntensity, C113.centeredResetJump_intensity _
    (resetWeights_nonneg N) (resetWeights_sum N)]

/-- Both literal source constants; positivity of a and N≥1 are explicit. -/
theorem physicalNoise_diamond_error_bounds {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 < a) :
    a / 4 ≤ C113.SchattenOne.diamondNorm (physicalNoise hN a - referenceNoise hN) ∧
      C113.SchattenOne.diamondNorm (physicalNoise hN a - referenceNoise hN) < 8 * a := by
  rw [physicalNoise_diamond_error_eq hN ha.le]
  constructor
  · simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left
      (actual_tail_intensity_norm_lower hN) ha.le
  · simpa [mul_comm] using mul_lt_mul_of_pos_left
      (actual_tail_intensity_norm_lt_eight hN) ha

/-- Kraus realization of precisely the physical source gauge, including the
onsite reference. The square-root scale is an amplitude, not an assumed effect. -/
def physicalKraus {N : ℕ} (hN : 1 ≤ N) (a : ℝ) :
    Unit ⊕ (Unit ⊕ (Basis N × Basis N)) → Op N :=
  C113.SchattenOne.joinedKraus (fun _ : Unit => pauliZ (firstSite hN))
    (fun j => (Real.sqrt a : ℂ) • C113.SchattenOne.joinedKraus
      (fun _ : Unit => centeredJump N) (C113.centeredResetJump (resetWeights N)) j)

lemma scaledKraus_intensity {n k : Type*} [Fintype n] [Fintype k]
    (L : k → Matrix n n ℂ) {a : ℝ} (ha : 0 ≤ a) :
    C113.jumpIntensity (fun j => (Real.sqrt a : ℂ) • L j) =
      (a : ℂ) • C113.jumpIntensity L := by
  have hs : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ha
  simp only [C113.jumpIntensity, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm, smul_smul, hs, Finset.smul_sum]

lemma scaledKraus_noise {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]
    (L : k → Matrix n n ℂ) {a : ℝ} (ha : 0 ≤ a) :
    (C113.noiseOperator (fun j => (Real.sqrt a : ℂ) • L j)).toLinearMap =
      (a : ℂ) • (C113.noiseOperator L).toLinearMap := by
  have hs : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ha
  apply LinearMap.ext
  intro X
  change C113.noiseMap (fun j => (Real.sqrt a : ℂ) • L j) X = (a : ℂ) • C113.noiseMap L X
  simp only [C113.noiseMap, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, smul_mul_assoc, mul_smul_comm,
    smul_smul, hs, Finset.smul_sum]

lemma pauliZ_intensity {N : ℕ} (i : Fin N) : (pauliZ i)ᴴ * pauliZ i = 1 := by
  simp only [pauliZ, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  ext x y
  by_cases hxy : x = y
  · subst y
    cases hx : x i <;> simp [hx]
  · simp [hxy]

lemma physicalKraus_noise {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    (C113.noiseOperator (physicalKraus hN a)).toLinearMap = physicalNoise hN a := by
  rw [physicalKraus, C113.SchattenOne.joinedKraus_noise, scaledKraus_noise _ ha,
    C113.SchattenOne.joinedKraus_noise]
  have hs (C : Op N) :
      (C113.noiseOperator (fun _ : Unit => C)).toLinearMap =
        (C113.conjugationOperator C).toLinearMap := by
    ext X i j
    simp [C113.noiseMap]
  rw [hs, hs]
  rfl

/-- The sum of the adjoint-square products of the physical jumps. -/
def physicalNoiseIntensity {N : ℕ} (hN : 1 ≤ N) (a : ℝ) : Op N :=
  C113.jumpIntensity (physicalKraus hN a)

lemma physicalNoiseIntensity_eq {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    physicalNoiseIntensity hN a = (1 : Op N) +
      (a : ℂ) • ((centeredJump N)ᴴ * centeredJump N + resetNoiseIntensity N) := by
  simp only [physicalNoiseIntensity, physicalKraus, C113.SchattenOne.joinedKraus_intensity,
    scaledKraus_intensity _ ha]
  simp only [C113.jumpIntensity, Finset.univ_unique, Finset.sum_singleton,
    pauliZ_intensity]
  rfl

/-- S is the real normalized trace of the actual source-gauge Kraus intensity. -/
def physicalStrength {N : ℕ} (hN : 1 ≤ N) (a : ℝ) : ℝ :=
  (Matrix.trace (physicalNoiseIntensity hN a) / (2 ^ N : ℂ)).re

lemma resetNoiseIntensity_strength (N : ℕ) :
    Matrix.trace (resetNoiseIntensity N) / (2 ^ N : ℂ) = 1 - 1 / (2 ^ N : ℂ)^2 := by
  simpa only [resetNoiseIntensity, basis_card, Nat.cast_pow, Nat.cast_ofNat] using
    C113.centeredResetJump_strength (resetWeights N) (resetWeights_nonneg N) (resetWeights_sum N)

lemma physicalNoiseIntensity_normalized_trace {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    Matrix.trace (physicalNoiseIntensity hN a) / (2 ^ N : ℂ) =
      1 + (a : ℂ) * (1 - (alpha N : ℂ)^2 + 1 - 1 / (2 ^ N : ℂ)^2) := by
  have hd : (2 ^ N : ℂ) ≠ 0 := pow_ne_zero _ (by norm_num)
  rw [physicalNoiseIntensity_eq hN ha, Matrix.trace_add, Matrix.trace_one,
    Matrix.trace_smul, Matrix.trace_add, basis_card]
  simp only [Nat.cast_pow, Nat.cast_ofNat, smul_eq_mul]
  rw [add_div, div_self hd, mul_div_assoc, add_div, centeredJump_strength,
    resetNoiseIntensity_strength]
  ring

/-- Eq.37 exact identity, with the actual alpha and d=2^N. -/
theorem physicalStrength_eq {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    physicalStrength hN a = 1 + a * (1 - alpha N ^ 2 + 1 - 1 / (2 ^ N : ℝ)^2) := by
  rw [physicalStrength, physicalNoiseIntensity_normalized_trace hN ha]
  have he : 1 + (a : ℂ) * (1 - (alpha N : ℂ)^2 + 1 - 1 / (2 ^ N : ℂ)^2) =
      ((1 + a * (1 - alpha N ^ 2 + 1 - 1 / (2 ^ N : ℝ)^2) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he, Complex.ofReal_re]

/-- Eq.37 bounds require no desired-strength or alpha-bound premise. -/
theorem physicalStrength_bounds {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    1 ≤ physicalStrength hN a ∧ physicalStrength hN a ≤ 1 + 2 * a := by
  rw [physicalStrength_eq hN ha]
  have hc := alpha_sq_le_one N
  have hd := dimension_ge_two hN
  have hi : 0 ≤ 1 / (2 ^ N : ℝ)^2 := by positivity
  have hu : 1 / (2 ^ N : ℝ)^2 ≤ 1 := by
    apply (div_le_one (by positivity : (0 : ℝ) < (2 ^ N : ℝ)^2)).mpr
    nlinarith
  constructor <;>
    nlinarith [sq_nonneg (alpha N),
      mul_nonneg ha (by linarith : 0 ≤ 1 - alpha N ^ 2 + 1 - 1 / (2 ^ N : ℝ) ^ 2)]

lemma physicalStrength_pos {N : ℕ} (hN : 1 ≤ N) {a : ℝ} (ha : 0 ≤ a) :
    0 < physicalStrength hN a := lt_of_lt_of_le (by norm_num) (physicalStrength_bounds hN ha).1

/-- The literal Eq.35 noise has a true finite Kraus realization and is CP at
all finite ancillary dimensions for nonnegative a. -/
theorem physicalNoise_amplification_posSemidef {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha : 0 ≤ a) {m : Type*} [Finite m]
    {X : Matrix (Basis N × m) (Basis N × m) ℂ} (hX : X.PosSemidef) :
    (C113.matrixAmplification (physicalNoise hN a) X).PosSemidef := by
  classical
  let := Fintype.ofFinite m
  rw [← physicalKraus_noise hN ha]
  exact C113.noiseMap_amplification_posSemidef _ hX

/-- Exact source gauge: B=a Bc and the displayed Kraus CP part generate the
same physical G whose CPTP exponential/KMS/reset properties were proved. -/
theorem physicalKraus_actual_generator {N : ℕ} (hN : 1 ≤ N) {a : ℝ}
    (ha : 0 ≤ a) (X : Op N) :
    C113.generator ((a : ℂ) • centeredCompletion N) (physicalKraus hN a) X =
      physicalResetGenerator hN a X := by
  have hg : Matrix.diagonal (fun x => (resetWeights N x : ℂ)) = gibbsState N := by
    rw [gibbsState, C113.diagonalGibbs_eq_diagonal]
    rfl
  rw [physical_reset_actual_generator, physicalKraus]
  unfold C113.SchattenOne.joinedKraus
  rw [← zero_add ((a : ℂ) • centeredCompletion N), C113.generator_sum_jumps,
    C113.generator_sqrt_scale _ _ ha]
  rw [← add_zero (centeredCompletion N), C113.generator_sum_jumps,
    C113.centeredResetJump_generator _ (resetWeights_nonneg N) (resetWeights_sum N), hg]
  simp only [smul_add, add_assoc, add_zero]

open scoped C113 Matrix.Norms.Elementwise in
/-- Actual Eq.37 strength specializes the unit-strength semigroup estimate.
No independent positive strength S is assumed. -/
theorem physical_normalized_density_bound {N : ℕ} (hN : 1 ≤ N) {t a : ℝ}
    (ht : 0 ≤ t) (ha : 0 ≤ a) {X : Op N} (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    C113.SchattenOne.norm ((NormedSpace.exp ((t : ℂ) •
      (((physicalStrength hN a)⁻¹ : ℝ) : ℂ) • physicalResetGenerator hN a) :
      Op N →L[ℂ] Op N) X - gibbsState N) ≤
      2 * Real.exp (-a * (t / physicalStrength hN a)) := by
  exact C113.normalized_gibbs_reset_density_bound 4 (energy (N := N))
    (firstPauliValues hN) _ (fun _ => actual_centeredJump_modular N) ht ha
    (physicalStrength_pos hN ha) hX htrace

open scoped C113 Matrix.Norms.Elementwise in
/-- The source normalized mixing time gate uses precisely the verified
actual intensity trace S_(N,a), with no assumed-strength proxy. -/
theorem physical_normalized_mixing_time_bound {N : ℕ} (hN : 1 ≤ N) {t a ε : ℝ}
    (ht : 0 ≤ t) (ha : 0 < a) (hε : 0 < ε)
    (hgate : (physicalStrength hN a / a) * Real.log (2 / ε) ≤ t)
    {X : Op N} (hX : X.PosSemidef) (htrace : Matrix.trace X = 1) :
    C113.SchattenOne.norm ((NormedSpace.exp ((t : ℂ) •
      (((physicalStrength hN a)⁻¹ : ℝ) : ℂ) • physicalResetGenerator hN a) :
      Op N →L[ℂ] Op N) X - gibbsState N) ≤ ε := by
  exact C113.normalized_gibbs_reset_mixing_time_bound 4 (energy (N := N))
    (firstPauliValues hN) _ (fun _ => actual_centeredJump_modular N) ht ha
    (physicalStrength_pos hN ha.le) hε hgate hX htrace

end C113Physical
