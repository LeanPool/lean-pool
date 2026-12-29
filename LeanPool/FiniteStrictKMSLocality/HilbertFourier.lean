/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Tactic

/-!
# C113 / CXS61-06p: the all-size bounded positive Hilbert input

This is the DRE13 §6 Fourier-compression dependency. The finite matrix is
exactly A_ij = I/(ν_i-ν_j) off the diagonal for distinct integer frequencies,
and zero on the diagonal. The norm is the L2 operator norm on complex
Euclidean space, selected by Matrix.Norms.L2Operator.

The proof computes the Fourier coefficients of θ-π on (0,2π], proves the
finite Gram and quadratic-form integral identities, bounds the sawtooth by
π, and then obtains the operator norm using the self-adjoint Rayleigh
quotient characterization. The Q corollaries use the proved bound and π<4.

These statements establish bounded strictly positive input in every finite
size. They do not establish logarithmic amplification, the physical 2^N
embedding, or the CP/primitivity assertions in the subsequent objectives.
The classical Hilbert-multiplier ingredient is not a novelty claim.
-/

@[expose] public section

open MeasureTheory Complex AddCircle
open scoped ComplexConjugate ComplexOrder BigOperators Interval

noncomputable section
namespace C113Hilbert

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The additive circle of circumference `2 * π`. -/
abbrev Circle := AddCircle (2 * Real.pi)

/-- The real sawtooth from source §6, with the endpoint convention irrelevant to integration. -/
def saw : Circle → ℂ := AddCircle.liftIoc (2 * Real.pi) 0 (fun x => (x - Real.pi : ℝ))

lemma constant_coeff (n : ℤ) :
    AddCircle.fourierCoeffOn (show (0 : ℝ) < 0 + 2 * Real.pi by positivity) (fun _ => (1 : ℂ)) n =
      if n = 0 then 1 else 0 := by
  rw [← AddCircle.fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0)]
  have hc : AddCircle.liftIoc (2 * Real.pi) 0 (fun _ : ℝ => (1 : ℂ)) =
      fun x : Circle => AddCircle.fourier 0 x := by
    ext x
    simp [AddCircle.liftIoc]
  rw [hc, AddCircle.fourierCoeff_fourier]
  simp [Pi.single_apply]

lemma saw_coeff_nonzero (n : ℤ) (hn : n ≠ 0) :
    AddCircle.fourierCoeff saw n = Complex.I / (n : ℂ) := by
  rw [saw, AddCircle.fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0)]
  rw [AddCircle.fourierCoeffOn_of_hasDeriv_right (f' := fun _ => 1) _ hn]
  · rw [constant_coeff, ite_eq_right hn]
    simp only [zero_add, ofReal_sub, ofReal_zero, ofReal_mul, ofReal_ofNat, mul_zero, sub_zero]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp
    simp [Complex.I_sq]; ring
  · fun_prop
  · intro x hx
    simpa only [ofReal_sub, id_eq] using ((hasDerivAt_id (x : ℂ)).comp_ofReal.sub_const
      (Real.pi : ℂ)).hasDerivWithinAt
  · exact intervalIntegrable_const

lemma saw_coeff_zero : AddCircle.fourierCoeff saw 0 = 0 := by
  rw [saw, AddCircle.fourierCoeff_liftIoc_eq (T := 2 * Real.pi) (a := 0),
    AddCircle.fourierCoeffOn_eq_integral]
  simp only [neg_zero, AddCircle.fourier_zero, one_smul]
  rw [intervalIntegral.integral_ofReal, intervalIntegral.integral_sub]
  · rw [integral_id, intervalIntegral.integral_const]
    simp
    ring
  · exact continuous_id.intervalIntegrable _ _
  · exact intervalIntegrable_const

lemma saw_coeff (n : ℤ) : AddCircle.fourierCoeff saw n = if n = 0 then 0 else Complex.I / (n : ℂ) :=
    by
  split_ifs with hn
  · subst n; exact saw_coeff_zero
  · exact saw_coeff_nonzero n hn

lemma saw_norm_le (x : Circle) : ‖saw x‖ ≤ Real.pi := by
  have hx := (AddCircle.equivIoc (2 * Real.pi) 0 x).property
  simp only [zero_add] at hx
  change ‖(((AddCircle.equivIoc (2 * Real.pi) 0 x).val - Real.pi : ℝ) : ℂ)‖ ≤ _
  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
  constructor <;> linarith [hx.1, hx.2]

lemma saw_integrable : Integrable saw haarAddCircle := by
  have hf : IntegrableOn (fun x : ℝ => (x - Real.pi : ℂ))
      (Set.Ioc 0 (0 + 2 * Real.pi)) volume :=
    (by fun_prop : Continuous (fun x : ℝ => (x - Real.pi : ℂ))).integrableOn_Ioc
  have hm := (memLp_one_iff_integrable.mpr hf).memLp_liftIoc.haarAddCircle
  simpa only [saw, Complex.ofReal_sub] using memLp_one_iff_integrable.mp hm

variable {ι : Type*} [Fintype ι]

/-- The Fourier polynomial with the specified frequencies and coefficients. -/
def poly (ν : ι → ℤ) (v : ι → ℂ) : C(Circle, ℂ) :=
  ∑ i, v i • AddCircle.fourier (ν i)

lemma poly_gram (ν : ι → ℤ) (hν : Function.Injective ν) (v w : ι → ℂ) :
    (∫ x : Circle, poly ν w x * conj (poly ν v x) ∂haarAddCircle) =
      ∑ i, conj (v i) * w i := by
  classical
  rw [← ContinuousMap.inner_toLp]
  simp only [poly, map_sum, map_smul]
  have horth := (AddCircle.orthonormal_fourier (T := 2 * Real.pi)).comp ν hν
  simpa using horth.inner_sum v w Finset.univ

lemma poly_energy (ν : ι → ℤ) (hν : Function.Injective ν) (v : ι → ℂ) :
    (∫ x : Circle, ‖poly ν v x‖ ^ 2 ∂haarAddCircle) = ∑ i, ‖v i‖ ^ 2 := by
  have h := poly_gram ν hν v v
  simp_rw [mul_comm (conj _), Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  rw [integral_complex_ofReal] at h
  simpa only [← Complex.ofReal_sum, Complex.ofReal_inj] using h

/-- The actual finite matrix in source §6, including zero diagonal. -/
def hilbert (ν : ι → ℤ) : Matrix ι ι ℂ :=
  fun i j => if ν i = ν j then 0 else Complex.I / ((ν i : ℂ) - (ν j : ℂ))

omit [Fintype ι] in
lemma hilbert_eq_coeff (ν : ι → ℤ) (i j : ι) :
    hilbert ν i j = AddCircle.fourierCoeff saw (ν i - ν j) := by
  simp only [hilbert, saw_coeff, sub_eq_zero, Int.cast_sub]

lemma poly_integrable (ν : ι → ℤ) (v w : ι → ℂ) :
    Integrable (fun x : Circle => poly ν w x * conj (poly ν v x)) haarAddCircle :=
  ((map_continuous (poly ν w)).mul
    (Complex.continuous_conj.comp (map_continuous (poly ν v)))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

lemma saw_poly_integrable (ν : ι → ℤ) (v w : ι → ℂ) :
    Integrable (fun x : Circle => saw x * (poly ν w x * conj (poly ν v x))) haarAddCircle :=
  (poly_integrable ν v w).bdd_mul saw_integrable.aestronglyMeasurable
    (Filter.Eventually.of_forall saw_norm_le)

lemma hilbert_form_integral (ν : ι → ℤ) (v w : ι → ℂ) :
    star v ⬝ᵥ (hilbert ν).mulVec w =
      ∫ x : Circle, saw x * (poly ν w x * conj (poly ν v x)) ∂haarAddCircle := by
  classical
  have hx (x : Circle) : saw x * (poly ν w x * conj (poly ν v x)) =
      ∑ i, ∑ j, (conj (v i) * w j) * (AddCircle.fourier (-(ν i - ν j)) x * saw x) := by
    simp only [poly, sum_apply, smul_apply, smul_eq_mul,
      map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [show -(ν i - ν j) = ν j + -ν i by ring, AddCircle.fourier_add, AddCircle.fourier_neg]
    ring
  simp_rw [hx]
  rw [integral_finsetSum]
  · simp only [Matrix.mulVec, dotProduct, Pi.star_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro j hj
      rw [integral_const_mul, hilbert_eq_coeff, AddCircle.fourierCoeff]
      simp only [smul_eq_mul, starRingEnd_apply]
      ring
    · intro j hj
      simpa only [smul_eq_mul] using (saw_integrable.fourier_smul (-(ν i - ν j))).const_mul
        (conj (v i) * w j)
  · intro i hi
    apply integrable_finsetSum
    intro j hj
    simpa only [smul_eq_mul] using (saw_integrable.fourier_smul (-(ν i - ν j))).const_mul
      (conj (v i) * w j)

lemma hilbert_form_norm_le (ν : ι → ℤ) (hν : Function.Injective ν) (v : ι → ℂ) :
    ‖star v ⬝ᵥ (hilbert ν).mulVec v‖ ≤ Real.pi * ∑ i, ‖v i‖ ^ 2 := by
  rw [hilbert_form_integral]
  calc
    _ ≤ ∫ x : Circle, ‖saw x * (poly ν v x * conj (poly ν v x))‖ ∂haarAddCircle :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ x : Circle, Real.pi * ‖poly ν v x‖ ^ 2 ∂haarAddCircle := by
      apply integral_mono_ae (saw_poly_integrable ν v v).norm
      · exact ((map_continuous (poly ν v)).norm.pow 2).const_mul Real.pi
          |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      · apply Filter.Eventually.of_forall
        intro x
        dsimp only
        rw [norm_mul, norm_mul, norm_conj, ← pow_two]
        exact mul_le_mul_of_nonneg_right (saw_norm_le x) (sq_nonneg _)
    _ = _ := by rw [integral_const_mul, poly_energy ν hν]

omit [Fintype ι] in
lemma hilbert_hermitian (ν : ι → ℤ) : (hilbert ν).IsHermitian := by
  classical
  change (hilbert ν).conjTranspose = hilbert ν
  ext i j
  by_cases h : ν i = ν j
  · simp only [Matrix.conjTranspose_apply, hilbert, ite_eq_left h, ite_eq_left h.symm,
      star_zero]
  · have h' : ν j ≠ ν i := Ne.symm h
    simp only [Matrix.conjTranspose_apply, hilbert, ite_eq_right h, ite_eq_right h',
      Complex.star_def, map_div₀, map_sub, map_intCast, Complex.conj_I]
    rw [show (ν j : ℂ) - (ν i : ℂ) = -((ν i : ℂ) - (ν j : ℂ)) by ring]
    exact neg_div_neg_eq _ _

open scoped Matrix.Norms.L2Operator

lemma hilbert_inner_form [DecidableEq ι] (ν : ι → ℤ) (x : EuclideanSpace ℂ ι) :
    inner ℂ x (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hilbert ν) x) =
      star (WithLp.ofLp x) ⬝ᵥ (hilbert ν).mulVec (WithLp.ofLp x) := by
  simp only [PiLp.inner_apply, Matrix.ofLp_toEuclideanCLM, RCLike.inner_apply,
    dotProduct, Pi.star_apply, starRingEnd_apply]
  apply Finset.sum_congr rfl
  intro i hi
  ring

lemma hilbert_norm_le [DecidableEq ι] (ν : ι → ℤ) (hν : Function.Injective ν) :
    ‖hilbert ν‖ ≤ Real.pi := by
  rw [Matrix.cstar_norm_def]
  let T := Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (hilbert ν)
  have hT : T.toLinearMap.IsSymmetric := by
    dsimp only [T]
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (hilbert_hermitian ν)
  change ‖T‖ ≤ Real.pi
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hT]
  apply ciSup_le
  intro x
  have h := hilbert_form_norm_le ν hν (WithLp.ofLp x)
  rw [← hilbert_inner_form, ← EuclideanSpace.norm_sq_eq] at h
  have hre : |(inner ℂ (T x) x).re| ≤ Real.pi * ‖x‖ ^ 2 := by
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_inner_symm]
    exact h
  change |(inner ℂ (T x) x).re / ‖x‖ ^ 2| ≤ Real.pi
  rw [abs_div, abs_of_nonneg (sq_nonneg ‖x‖)]
  by_cases hx : ‖x‖ ^ 2 = 0
  · simp [hx, Real.pi_pos.le]
  · exact (div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hx))).mpr hre

open scoped MatrixOrder

omit [Fintype ι] in
lemma hilbert_order_bounds [Finite ι] [DecidableEq ι] (ν : ι → ℤ) (hν : Function.Injective ν) :
    -(Real.pi • (1 : Matrix ι ι ℂ)) ≤ hilbert ν ∧
      hilbert ν ≤ Real.pi • (1 : Matrix ι ι ℂ) := by
  let : Fintype ι := Fintype.ofFinite ι
  have hself : IsSelfAdjoint (hilbert ν) := hilbert_hermitian ν
  have hm := algebraMap_mono (Matrix ι ι ℂ) (hilbert_norm_le ν hν)
  constructor
  · have h := (neg_le_neg hm).trans
      (IsSelfAdjoint.neg_algebraMap_norm_le_self (hilbert ν) hself)
    simpa only [Algebra.algebraMap_eq_smul_one] using h
  · have h := (IsSelfAdjoint.le_algebraMap_norm_self (hilbert ν) hself).trans hm
    simpa only [Algebra.algebraMap_eq_smul_one] using h

/-- The positive input Q = I + A/4 required by source §6. -/
def intensity [DecidableEq ι] (ν : ι → ℤ) : Matrix ι ι ℂ :=
  1 + (1 / 4 : ℝ) • hilbert ν

omit [Fintype ι] in
lemma intensity_sandwich [Finite ι] [DecidableEq ι] (ν : ι → ℤ) (hν : Function.Injective ν) :
    (1 - Real.pi / 4) • (1 : Matrix ι ι ℂ) ≤ intensity ν ∧
      intensity ν ≤ (1 + Real.pi / 4) • (1 : Matrix ι ι ℂ) := by
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨hl, hu⟩ := hilbert_order_bounds ν hν
  have hl' := add_le_add_left (smul_le_smul_of_nonneg_left hl (show (0 : ℝ) ≤ 1 / 4 by positivity))
    (1 : Matrix ι ι ℂ)
  have hu' := add_le_add_left (smul_le_smul_of_nonneg_left hu (show (0 : ℝ) ≤ 1 / 4 by positivity))
    (1 : Matrix ι ι ℂ)
  constructor
  · convert hl' using 1 <;> simp only [intensity, smul_neg, smul_smul] <;> module
  · convert hu' using 1 <;> simp only [intensity, smul_smul] <;> module

omit [Fintype ι] in
lemma intensity_posDef [Finite ι] [DecidableEq ι] (ν : ι → ℤ) (hν : Function.Injective ν) :
    (intensity ν).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  have hp : (0 : ℝ) < 1 - Real.pi / 4 := by linarith [Real.pi_lt_four]
  have hl : ((1 - Real.pi / 4) • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul hp
  exact Matrix.isStrictlyPositive_iff_posDef.mp
    (hl.isStrictlyPositive.of_le (intensity_sandwich ν hν).1)

omit [Fintype ι] in
lemma intensity_upper_gap_posDef [Finite ι] [DecidableEq ι] (ν : ι → ℤ)
    (hν : Function.Injective ν) :
    ((2 : ℝ) • (1 : Matrix ι ι ℂ) - intensity ν).PosDef := by
  let : Fintype ι := Fintype.ofFinite ι
  have hp : (0 : ℝ) < 1 - Real.pi / 4 := by linarith [Real.pi_lt_four]
  have hl : ((1 - Real.pi / 4) • (1 : Matrix ι ι ℂ)).PosDef := Matrix.PosDef.one.smul hp
  have hu := (intensity_sandwich ν hν).2
  have hle := sub_le_sub_left hu ((2 : ℝ) • (1 : Matrix ι ι ℂ))
  have heq : (2 : ℝ) • (1 : Matrix ι ι ℂ) - (1 + Real.pi / 4) • (1 : Matrix ι ι ℂ) =
      (1 - Real.pi / 4) • (1 : Matrix ι ι ℂ) := by module
  rw [heq] at hle
  exact Matrix.isStrictlyPositive_iff_posDef.mp (hl.isStrictlyPositive.of_le hle)

lemma intensity_norm_lt_two [DecidableEq ι] [Nonempty ι] (ν : ι → ℤ)
    (hν : Function.Injective ν) : ‖intensity ν‖ < 2 := by
  calc
    ‖intensity ν‖ ≤ ‖(1 : Matrix ι ι ℂ)‖ + ‖(1 / 4 : ℝ) • hilbert ν‖ :=
      norm_add_le _ _
    _ = 1 + (1 / 4 : ℝ) * ‖hilbert ν‖ := by
      rw [norm_one, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / 4)]
    _ ≤ 1 + (1 / 4 : ℝ) * Real.pi := by
      gcongr
      exact hilbert_norm_le ν hν
    _ < 2 := by linarith [Real.pi_lt_four]

lemma trace_hilbert (ν : ι → ℤ) : Matrix.trace (hilbert ν) = 0 := by
  simp [Matrix.trace, hilbert]

lemma trace_intensity [DecidableEq ι] (ν : ι → ℤ) :
    Matrix.trace (intensity ν) = Fintype.card ι := by
  simp [intensity, Matrix.trace_add, Matrix.trace_smul, trace_hilbert]

lemma normalized_trace_intensity [DecidableEq ι] [Nonempty ι] (ν : ι → ℤ) :
    Matrix.trace (intensity ν) / (Fintype.card ι : ℂ) = 1 := by
  rw [trace_intensity]
  have hc : (Fintype.card ι : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact div_self hc

lemma fin_frequencies_injective (N : ℕ) :
    Function.Injective (fun i : Fin (N + 1) => (i.val : ℤ)) := by
  intro i j hij
  apply Fin.ext
  change (i.val : ℤ) = (j.val : ℤ) at hij
  exact_mod_cast hij

/-- The all-size operator norm claim in DRE13 §6. -/
theorem finite_hilbert_norm_le (N : ℕ) :
    ‖hilbert (fun i : Fin (N + 1) => (i.val : ℤ))‖ ≤ Real.pi :=
  hilbert_norm_le _ (fin_frequencies_injective N)

/-- The all-size strictly positive input conclusion in DRE13 §6. -/
theorem finite_intensity_posDef (N : ℕ) :
    (intensity (fun i : Fin (N + 1) => (i.val : ℤ))).PosDef :=
  intensity_posDef _ (fin_frequencies_injective N)

end C113Hilbert
