/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module
public import LeanPool.OrdinaryKramers.NativeAcquisition
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.PosPart.Isometric

public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.List.FinRange
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Data.Finset.Max
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Analysis.Fourier.ZMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Module
public import Mathlib.Tactic.NoncommRing
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! # Orientation selection and final projector error for Kramers doublets -/

@[expose] public section
open Matrix WithLp
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator Kronecker ComplexConjugate

/-! DRE14 Eq14.13. The selected pivot and its candidate σ_min are actual
functions of V. Local Gram-entry bounds imply the positive true spectral gap,
invertibility and coefficient perturbation; none is assumed as a certificate.
The positive-gap chart is conditional, and does not replace lower-rank fallback. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace GRR01.RelativePivotCoefficients
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback

/-- Three-by-three real matrix used for the selected pivot. -/
abbrev M3 := Matrix (Fin 3) (Fin 3) ℝ

/-- Gram matrix of the three pivot columns. -/
def pivotGram (P : M3) : M3 := Pᵀ * P

/-- Euclidean vector of coordinates of one column in the selected pivot. -/
def coefficientVector {n : Type*}
    (V : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) (e : n) : R3 :=
  WithLp.toLp 2 (coefficients V t e)

lemma gram_quadratic (P : M3) (x : R3) :
    inner ℝ ((pivotGram P).toEuclideanLin x) x = ‖P.toEuclideanLin x‖^2 := by
  rw [real_inner_comm, pivotGram, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
    inner_matrix_apply, Matrix.transpose_transpose, real_inner_self_eq_norm_sq]

/-- The same variational s used in fallback is the actual right singular floor. -/
lemma actual_singular_floor (P : M3) (x : R3) :
    leastLeftSingularValue P * ‖x‖ ≤ ‖P.toEuclideanLin x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let u : R3 := ‖x‖⁻¹ • x
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, ne_of_gt hn]
  have hm := leastLeftSingularValue_min Pᵀ u hu
  rw [leastLeftSingularValue_transpose, Matrix.transpose_transpose] at hm
  dsimp [u] at hm
  rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (le_of_lt hn))] at hm
  have hmul := mul_le_mul_of_nonneg_right hm (le_of_lt hn)
  simpa [mul_right_comm, ne_of_gt hn] using hmul

lemma matrix_action_norm (M : M3) (x : R3) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm x
  rw [← Matrix.cstar_norm_def] at h
  exact h

/-- A quadratic spectral lower bound gives the inverse-action lower bound. -/
lemma coercivity_norm_lower (A : M3) (g : ℝ)
    (hco : ∀ x : R3, g * ‖x‖^2 ≤ inner ℝ (A.toEuclideanLin x) x) (x : R3) :
    g * ‖x‖ ≤ ‖A.toEuclideanLin x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hi := real_inner_le_norm (A.toEuclideanLin x) x
  have hc := (hco x).trans hi
  nlinarith

lemma det_ne_zero_of_coercivity (A : M3) (g : ℝ) (hg : 0 < g)
    (hco : ∀ x : R3, g * ‖x‖^2 ≤ inner ℝ (A.toEuclideanLin x) x) : A.det ≠ 0 := by
  intro hd
  obtain ⟨z, hz0, hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  let x : R3 := WithLp.toLp 2 z
  have hx0 : x ≠ 0 := by
    intro h
    exact hz0 (congrArg WithLp.ofLp h)
  have hAx : A.toEuclideanLin x = 0 := by
    exact WithLp.ofLp_injective 2 hz
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hc := hco x
  rw [hAx, inner_zero_left] at hc
  nlinarith [sq_pos_of_pos hn]

/-- This is the literal true-Gram inverse, with its operator budget derived. -/
lemma inverse_operator_bound_of_coercivity (A : M3) (g : ℝ) (hg : 0 < g)
    (hco : ∀ x : R3, g * ‖x‖^2 ≤ inner ℝ (A.toEuclideanLin x) x) :
    ‖A⁻¹‖ ≤ 1/g := by
  have hd := det_ne_zero_of_coercivity A g hg hco
  rw [Matrix.cstar_norm_def]
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ) A⁻¹).opNorm_le_bound (by positivity)
  intro y
  have hh := coercivity_norm_lower A g hco (A⁻¹.toEuclideanLin y)
  have hinv : A.toEuclideanLin (A⁻¹.toEuclideanLin y) = y := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
    simp
  rw [hinv] at hh
  change ‖A⁻¹.toEuclideanLin y‖ ≤ (1/g) * ‖y‖
  have hi : ‖A⁻¹.toEuclideanLin y‖ ≤ ‖y‖/g :=
    (le_div_iff₀ hg).mpr (by simpa [mul_comm] using hh)
  simpa [div_eq_mul_inv, mul_comm] using hi

/-- The pivot's Gram gap is derived from its actual candidate singular value. -/
lemma true_gram_coercive (P Q : M3) (b : ℝ)
    (hbudget : ‖pivotGram Q - pivotGram P‖ ≤ 3 * b) :
    ∀ x : R3, (leastLeftSingularValue P^2 - 3*b) * ‖x‖^2 ≤
      inner ℝ ((pivotGram Q).toEuclideanLin x) x := by
  intro x
  have hs := actual_singular_floor P x
  have hsq : (leastLeftSingularValue P * ‖x‖)^2 ≤ ‖P.toEuclideanLin x‖^2 :=
    pow_le_pow_left₀ (mul_nonneg (leastLeftSingularValue_nonneg P) (norm_nonneg x)) hs 2
  have hact := (matrix_action_norm (pivotGram Q-pivotGram P) x).trans
    (mul_le_mul_of_nonneg_right hbudget (norm_nonneg x))
  have hi := norm_inner_le_norm (𝕜 := ℝ)
    ((pivotGram Q-pivotGram P).toEuclideanLin x) x
  rw [Real.norm_eq_abs] at hi
  have hi' := hi.trans (mul_le_mul_of_nonneg_right hact (norm_nonneg x))
  have heq : inner ℝ ((pivotGram Q).toEuclideanLin x) x =
      inner ℝ ((pivotGram P).toEuclideanLin x) x +
      inner ℝ ((pivotGram Q-pivotGram P).toEuclideanLin x) x := by
    have he : pivotGram Q = pivotGram P + (pivotGram Q-pivotGram P) := by abel
    conv_lhs => rw [he]
    rw [map_add, LinearMap.add_apply, inner_add_left]
  rw [gram_quadratic P] at heq
  have hlo := (abs_le.mp hi').1
  nlinarith

/-- Matrix-order form of the derived quadratic Gram lower bound. -/
lemma gram_order_of_coercivity (Q : M3) (g : ℝ)
    (hco : ∀ x : R3, g*‖x‖^2 ≤ inner ℝ ((pivotGram Q).toEuclideanLin x) x) :
    g • (1 : M3) ≤ pivotGram Q := by
  rw [Matrix.le_iff]
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · change (Qᴴ*Q-g • (1 : M3)).IsHermitian
    exact (Matrix.isHermitian_conjTranspose_mul_self Q).sub
      (Matrix.isHermitian_one.smul (show IsSelfAdjoint g from rfl))
  · intro z
    let x : R3 := WithLp.toLp 2 z
    have hs : inner ℝ ((g • (1 : M3)).toEuclideanLin x) x = g*‖x‖^2 := by
      simp [map_smul, LinearMap.smul_apply, inner_smul_left]
    have hn : 0 ≤ inner ℝ ((pivotGram Q-g • (1 : M3)).toEuclideanLin x) x := by
      rw [map_sub, LinearMap.sub_apply, inner_sub_left, hs]
      exact sub_nonneg.mpr (hco x)
    simpa [x, real_inner_comm, PiLp.inner_apply, RCLike.inner_apply, dotProduct,
      Matrix.sub_mulVec, Matrix.smul_mulVec, mul_comm] using hn

/-- Actual candidate Gram floor needed by the relative square-root step. -/
lemma candidate_gram_floor (P : M3) :
    leastLeftSingularValue P^2 • (1 : M3) ≤ pivotGram P := by
  apply gram_order_of_coercivity
  intro x
  rw [gram_quadratic]
  have hs := actual_singular_floor P x
  have hsq := pow_le_pow_left₀
    (mul_nonneg (leastLeftSingularValue_nonneg P) (norm_nonneg x)) hs 2
  nlinarith

/-- The lower bound refers to the actual attained true singular value. -/
lemma squared_singular_floor_of_coercivity (Q : M3) (g : ℝ)
    (hco : ∀ x : R3, g*‖x‖^2 ≤ inner ℝ ((pivotGram Q).toEuclideanLin x) x) :
    g ≤ leastLeftSingularValue Q^2 := by
  obtain ⟨x, hx, hQx, _⟩ := exists_least_right_normal Q
  have h := hco x
  rw [gram_quadratic, hx, hQx] at h
  simpa using h

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
lemma pivotGram_entry (V : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) (i j : Fin 3) :
    pivotGram (pivot V t) i j = (Vᵀ*V) (t i) (t j) := by
  rfl

omit [Fintype n] [DecidableEq n] in
lemma pivot_gram_operator_error (V W : Matrix (Fin 3) n ℝ) (t : Fin 3 → n)
    (b : ℝ) (hb : 0 ≤ b) (hentry : ∀ i j, |(Wᵀ * W - Vᵀ * V) i j| ≤ b) :
    ‖pivotGram (pivot W t)-pivotGram (pivot V t)‖ ≤ 3*b := by
  simpa using GRR01.RawVectorGram.entrywise_operator_bound
    (pivotGram (pivot W t)-pivotGram (pivot V t)) b hb (by
      intro i j
      simpa only [Matrix.sub_apply, pivotGram_entry] using hentry (t i) (t j))

/-- Difference of the measured and reference cross terms at a selected column. -/
def crossError (V W : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) (e : n) : R3 :=
  WithLp.toLp 2 (fun k => (Wᵀ*W-Vᵀ*V) (t k) e)

omit [Fintype n] [DecidableEq n] in
lemma cross_error_action (V W : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) (e : n) :
    crossError V W t e =
      (pivot W t)ᵀ.toEuclideanLin (column W e) -
      (pivot V t)ᵀ.toEuclideanLin (column V e) := by
  ext k
  rfl

omit [Fintype n] [DecidableEq n] in
/-- The actual cross-dot error is a three-entry vector, hence sqrt(3)b. -/
lemma cross_error_norm (V W : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) (e : n)
    (b : ℝ) (hb : 0 ≤ b) (hentry : ∀ i j, |(Wᵀ * W - Vᵀ * V) i j| ≤ b) :
    ‖crossError V W t e‖ ≤ Real.sqrt 3*b := by
  have hsq : ‖crossError V W t e‖^2 ≤ 3*b^2 := by
    rw [EuclideanSpace.norm_sq_eq]
    calc
      _ ≤ ∑ _k : Fin 3, b^2 := Finset.sum_le_sum (by
        intro k _
        change ‖(Wᵀ*W-Vᵀ*V) (t k) e‖^2 ≤ b^2
        rw [Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hentry (t k) e) 2)
      _ = 3*b^2 := by simp
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hb)).mp
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

omit [Fintype n] [DecidableEq n] in
lemma coefficient_reconstruction (V : Matrix (Fin 3) n ℝ) (t : Fin 3 → n)
    (hd : (pivot V t).det ≠ 0) (e : n) :
    (pivot V t).toEuclideanLin (coefficientVector V t e) = column V e := by
  ext k
  exact congrFun (reconstruction V t hd e) k

omit [DecidableEq n] in
/-- Local positive-gap Eq14.13 for actual selected columns. The input is only
an entrywise dot-product error budget, not true rank or desired coefficients. -/
theorem actual_relative_pivot_coefficients [Nonempty n]
    (V W : Matrix (Fin 3) n ℝ) (b : ℝ) (hb : 0 ≤ b)
    (hvol : maximumVolume V ≠ 0)
    (hentry : ∀ i j, |(Wᵀ * W - Vᵀ * V) i j| ≤ b)
    (hgap : 0 < leastLeftSingularValue (pivot V (maxTuple V)) ^ 2 - 3 * b) :
    let t := maxTuple V
    let g := leastLeftSingularValue (pivot V t)^2 - 3*b
    (pivot W t).det ≠ 0 ∧
    (∀ x : R3, g*‖x‖^2 ≤ inner ℝ ((pivotGram (pivot W t)).toEuclideanLin x) x) ∧
    g • (1 : M3) ≤ pivotGram (pivot W t) ∧
    g ≤ leastLeftSingularValue (pivot W t)^2 ∧
    ‖(pivotGram (pivot W t))⁻¹‖ ≤ 1/g ∧
    ∀ e, ‖coefficientVector W t e - coefficientVector V t e‖ ≤ 4*Real.sqrt 3*b/g := by
  dsimp only
  let t := maxTuple V
  let P := pivot V t
  let Q := pivot W t
  let g := leastLeftSingularValue P^2 - 3*b
  have hbudget : ‖pivotGram Q-pivotGram P‖ ≤ 3*b :=
    pivot_gram_operator_error V W t b hb hentry
  have hco : ∀ x : R3, g*‖x‖^2 ≤ inner ℝ ((pivotGram Q).toEuclideanLin x) x :=
    true_gram_coercive P Q b hbudget
  have hg : 0 < g := hgap
  have hdG := det_ne_zero_of_coercivity (pivotGram Q) g hg hco
  have hdQ : Q.det ≠ 0 := by
    intro hd
    apply hdG
    simp [pivotGram, Matrix.det_mul, hd]
  have hdP : P.det ≠ 0 := by
    intro hd
    apply hvol
    rw [← maxTuple_volume, volume]
    change |P.det| = 0
    rw [hd, abs_zero]
  refine ⟨hdQ, hco, gram_order_of_coercivity Q g hco,
    squared_singular_floor_of_coercivity Q g hco,
    inverse_operator_bound_of_coercivity _ g hg hco, ?_⟩
  intro e
  let c := coefficientVector W t e
  let ch := coefficientVector V t e
  have hc : Q.toEuclideanLin c = column W e := coefficient_reconstruction W t hdQ e
  have hch : P.toEuclideanLin ch = column V e := coefficient_reconstruction V t hdP e
  have hGc : (pivotGram Q).toEuclideanLin c = Qᵀ.toEuclideanLin (column W e) := by
    rw [pivotGram, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hc]
  have hCch : (pivotGram P).toEuclideanLin ch = Pᵀ.toEuclideanLin (column V e) := by
    rw [pivotGram, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hch]
  have hres : (pivotGram Q).toEuclideanLin (c-ch) =
      crossError V W t e - (pivotGram Q-pivotGram P).toEuclideanLin ch := by
    rw [map_sub, hGc, cross_error_action, map_sub, LinearMap.sub_apply, hCch]
    change Qᵀ.toEuclideanLin (column W e) - (pivotGram Q).toEuclideanLin ch =
      Qᵀ.toEuclideanLin (column W e) - Pᵀ.toEuclideanLin (column V e) -
        ((pivotGram Q).toEuclideanLin ch-Pᵀ.toEuclideanLin (column V e))
    abel
  have hchn : ‖ch‖ ≤ Real.sqrt 3 := (actual_maximum_pivot_control V hvol).2.2 e
  have hcn := cross_error_norm V W t e b hb hentry
  have hr : ‖(pivotGram Q).toEuclideanLin (c-ch)‖ ≤ 4*Real.sqrt 3*b := by
    rw [hres]
    calc
      _ ≤ ‖crossError V W t e‖+‖(pivotGram Q-pivotGram P).toEuclideanLin ch‖ := norm_sub_le _ _
      _ ≤ Real.sqrt 3*b + (3*b)*Real.sqrt 3 := add_le_add hcn
        ((matrix_action_norm _ ch).trans (mul_le_mul hbudget hchn (norm_nonneg _) (by positivity)))
      _ = 4*Real.sqrt 3*b := by ring
  have hlo := (coercivity_norm_lower (pivotGram Q) g hco (c-ch)).trans hr
  change ‖c-ch‖ ≤ 4*Real.sqrt 3*b/g
  exact (le_div_iff₀ hg).mpr (by simpa [mul_comm] using hlo)

end GRR01.RelativePivotCoefficients

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
namespace C110.SingleStrength.NativeMenu.BaseTranscript
open GRR01.RelativePivotCoefficients GRR01.ProperReflectionFallback GRR01.MaximumVolumePivot

variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- The original, measured maximum-volume tuple is reused on both
    representatives and on the hidden true factor. -/
def selectedPivotTuple (R : S.BaseTranscript) (h : 0 < EdgeCount k) : Fin 3 → NonanchorId k :=
  @maxTuple (NonanchorId k) _ R.normalizedImagFactor ⟨⟨0,h⟩⟩

/-- Measured pivot before choosing the positive orientation representative. -/
def unflippedPivot (R : S.BaseTranscript) (h : 0 < EdgeCount k) : M3 :=
  pivot R.normalizedImagFactor (R.selectedPivotTuple h)

/-- Measured pivot after choosing the positive orientation representative. -/
def measuredPositivePivot (R : S.BaseTranscript) (h : 0 < EdgeCount k) : M3 :=
  pivot (R.representativeFactor R.pivotRepresentativeFlip) (R.selectedPivotTuple h)

/-- True pivot evaluated on the same triple selected from the measurements. -/
def trueSelectedPivot (R : S.BaseTranscript) (h : 0 < EdgeCount k) : M3 :=
  pivot S.trueVectorFactor (R.selectedPivotTuple h)

/-- Squared empirical scale minus the error allowance for the pivot Gram. -/
def pivotGap (R : S.BaseTranscript) : ℝ :=
  R.empiricalFallbackScale ^ 2 - 3*gainBudget S

/-- Gain error divided by the positive pivot gap. -/
def relativeError (R : S.BaseTranscript) : ℝ :=
  gainBudget S / R.pivotGap

/-- The three printed gates after normalization involve measured quantities
    and the known input noise budget; there is no true-rank premise. -/
def relativePivotGate (R : S.BaseTranscript) : Prop :=
  0 < maximumVolume R.normalizedImagFactor ∧ 0 < R.pivotGap ∧ R.relativeError ≤ 1/2048

theorem measured_positive_pivot_spec (R : S.BaseTranscript) (hg : normalizationGate S) :
    (R.measuredPositivePivot hg.1).det = maximumVolume R.normalizedImagFactor ∧
    leastLeftSingularValue (R.measuredPositivePivot hg.1) =
      leastLeftSingularValue (R.unflippedPivot hg.1) := by
  exact (R.pivot_representative_exact hg).2

theorem measured_pivot_scale (R : S.BaseTranscript) (hg : normalizationGate S) :
    R.empiricalFallbackScale = leastLeftSingularValue (R.measuredPositivePivot hg.1) := by
  have hc := R.measured_positive_pivot_spec hg
  by_cases hz : maximumVolume R.normalizedImagFactor = 0
  · rw [R.empiricalFallbackScale_zero_of_rank_le_two (rank_le_two_of_maximumVolume_zero _ hz)]
    exact ((leastLeftSingularValue_zero_iff_det _).mpr (hc.1.trans hz)).symm
  · exact (R.empiricalFallbackScale_positive_volume_pivot hg hz).1.trans hc.2.symm

private theorem unflipped_pivot_scale (R : S.BaseTranscript) (hg : normalizationGate S) :
    R.empiricalFallbackScale = leastLeftSingularValue (R.unflippedPivot hg.1) :=
  (R.measured_pivot_scale hg).trans (R.measured_positive_pivot_spec hg).2

omit [Nonempty p] in
private lemma observed_gainBudget_nonneg (S : NativeMenu k p) : 0 ≤ gainBudget S := by
  unfold gainBudget
  have := S.noiseBudget_nonneg
  positivity

private theorem normalized_true_candidate_entry (R : S.BaseTranscript) (hg : normalizationGate S)
    (i j : NonanchorId k) :
    |(S.trueVectorFactorᵀ*S.trueVectorFactor-R.normalizedImagFactorᵀ*R.normalizedImagFactor) i j| ≤
      gainBudget S := by
  simpa only [Matrix.sub_apply,abs_sub_comm] using R.normalized_factor_entry_budget hg i j

theorem pivot_gram_mirror_invariant (R : S.BaseTranscript) (h : 0 < EdgeCount k) (flip : Bool) :
    pivotGram (pivot (R.representativeFactor flip) (R.selectedPivotTuple h)) =
      pivotGram (R.unflippedPivot h) := by
  cases flip
  · rfl
  · change pivotGram (-R.unflippedPivot h) = pivotGram (R.unflippedPivot h)
    simp [pivotGram]

/-- Literal selected positive candidate vs. the same three actual true
    columns, from the physical normalized readings. No unknown conditioning
    hypothesis, absolute stage and valid even if d=0. -/
theorem selected_pivot_gram_error (R : S.BaseTranscript) (hg : normalizationGate S) :
    ‖pivotGram (R.trueSelectedPivot hg.1)-pivotGram (R.measuredPositivePivot hg.1)‖ ≤
      3*gainBudget S := by
  have hm := R.pivot_gram_mirror_invariant hg.1 R.pivotRepresentativeFlip
  change ‖pivotGram (R.trueSelectedPivot hg.1) -
      pivotGram (pivot (R.representativeFactor R.pivotRepresentativeFlip)
          (R.selectedPivotTuple hg.1))‖ ≤ _
  rw [hm]
  exact pivot_gram_operator_error _ _ _ _ (observed_gainBudget_nonneg S)
    (R.normalized_true_candidate_entry hg)

/-- The true spectral floor is derived in the exact source scale, not a
    true-pivot assumption; the absolute statement permits nonpositive g. -/
theorem true_selected_pivot_gap (R : S.BaseTranscript) (hg : normalizationGate S) :
    (∀ x : R3, R.pivotGap*‖x‖^2
        ≤ inner ℝ ((pivotGram (R.trueSelectedPivot hg.1)).toEuclideanLin x) x) ∧
    R.pivotGap • (1 : M3) ≤ pivotGram (R.trueSelectedPivot hg.1) ∧
    R.pivotGap ≤ leastLeftSingularValue (R.trueSelectedPivot hg.1)^2 := by
  have hco : ∀ x : R3, R.pivotGap*‖x‖^2 ≤ inner ℝ
      ((pivotGram (R.trueSelectedPivot hg.1)).toEuclideanLin x) x := by
    simpa only [pivotGap,R.measured_pivot_scale hg] using
      true_gram_coercive _ _ _ (R.selected_pivot_gram_error hg)
  exact ⟨hco,gram_order_of_coercivity _ _ hco,squared_singular_floor_of_coercivity _ _ hco⟩

/-- Exact Appendix B.2 coordinate comparison at the same observed tuple.
    Its hypotheses use the observed positive gap and nonzero maximum volume
    only. True nonsingularity and inverse control are conclusions. -/
theorem selected_relative_pivot_certificate (R : S.BaseTranscript) (hg : normalizationGate S)
    (hd : maximumVolume R.normalizedImagFactor ≠ 0) (hgap : 0 < R.pivotGap) :
    (R.trueSelectedPivot hg.1).det ≠ 0 ∧
    ‖(pivotGram (R.trueSelectedPivot hg.1))⁻¹‖ ≤ 1/R.pivotGap ∧
    ∀ i, ‖coefficientVector S.trueVectorFactor (R.selectedPivotTuple hg.1) i -
          coefficientVector R.normalizedImagFactor (R.selectedPivotTuple hg.1) i‖ ≤
        4*Real.sqrt 3*gainBudget S/R.pivotGap := by
  let : Nonempty (NonanchorId k) := ⟨⟨0,hg.1⟩⟩
  have h := actual_relative_pivot_coefficients R.normalizedImagFactor S.trueVectorFactor
    (gainBudget S) (observed_gainBudget_nonneg S) hd (R.normalized_true_candidate_entry hg) (by
      simpa only [pivotGap,R.unflipped_pivot_scale hg,unflippedPivot,selectedPivotTuple] using hgap)
  refine ⟨h.1,?_,?_⟩
  · simpa only [pivotGap,R.unflipped_pivot_scale hg,unflippedPivot,selectedPivotTuple,
      trueSelectedPivot]
      using h.2.2.2.2.1
  · intro i
    simpa only [pivotGap,R.unflipped_pivot_scale hg,unflippedPivot,selectedPivotTuple]
      using h.2.2.2.2.2 i

omit [Nonempty p] in
private theorem observed_gainBudget_pos (S : NativeMenu k p) (hg : normalizationGate S) :
    0 < gainBudget S := by
  have hh := S.hh
  have hD := S.hΔ
  have hη := S.hη
  have hβ := S.hβ
  have hρ := S.hρ
  have hN : 0 < (EdgeCount k : ℝ) := by exact_mod_cast hg.1
  unfold gainBudget NativeMenu.noiseBudget C110.SingleStrength.errorBudget
  positivity

theorem selected_pivot_coefficient_strict (R : S.BaseTranscript) (hg : normalizationGate S)
    (hrel : R.relativePivotGate) (i : NonanchorId k) :
    ‖coefficientVector S.trueVectorFactor (R.selectedPivotTuple hg.1) i -
          coefficientVector R.normalizedImagFactor (R.selectedPivotTuple hg.1) i‖ <
        7*R.relativeError := by
  have he := R.selected_relative_pivot_certificate hg (ne_of_gt hrel.1) hrel.2.1
  have hR := div_pos (observed_gainBudget_pos S hg) hrel.2.1
  have hc : 4*Real.sqrt 3 < 7 := by
    nlinarith [Real.sqrt_nonneg 3,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  exact (he.2.2 i).trans_lt (by
    calc
      _ = (4*Real.sqrt 3)*(gainBudget S/R.pivotGap) := by ring
      _ < _ := mul_lt_mul_of_pos_right hc hR)

end C110.SingleStrength.NativeMenu.BaseTranscript

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
namespace C110.SingleStrength
open AbphLean.GRR01.QuaternionMirror (RQuat imag mirror oneQ toMatrix)
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback
open GRR01.RawVectorGram (rawGram rawGram_symmetric)
open GRR01.RankThreeSpectralTruncation (spectralFactor)
open GRR01.JointQuaternionNormalization (normalizedGain)

/-- Estimate of one scalar quaternion coordinate computed directly from raw data. -/
def dataScalar {k : ℕ} (ρ h : ℝ) (y : BaseQuery k → ℝ) (i : NonanchorId k) : ℝ :=
  oneRingTrace 3 ρ h (y (Sum.inr (Sum.inl i)))

/-- Pair trace reconstructed directly from the raw base catalogue. -/
def dataPairTrace {k : ℕ} (ρ h : ℝ) (y : BaseQuery k → ℝ)
    (i j : NonanchorId k) : ℝ :=
  if h' : i=j then 0 else oneRingTrace 6 ρ h (y (Sum.inr (Sum.inr (sortedPair i j h'))))

lemma dataPairTrace_symm {k : ℕ} (ρ h : ℝ) (y : BaseQuery k → ℝ) (i j : NonanchorId k) :
    dataPairTrace ρ h y i j = dataPairTrace ρ h y j i := by
  by_cases hij : i=j
  · subst j
    rfl
  · simp only [dataPairTrace,dite_eq_right hij,dite_eq_right (Ne.symm hij),
      sortedPair_reverse i j hij]

/-- The decoder's normalized quaternion factors are a function of the
    pre-existing raw measurements, with no source frames or future read. -/
def dataNormalizedGains {k : ℕ} (ρ h : ℝ) (y : BaseQuery k → ℝ) (i : NonanchorId k) : RQuat :=
  let z := dataPairTrace ρ h y
  let a := dataScalar ρ h y
  let M := rawGram a z
  let B := spectralFactor M (Matrix.isHermitian_iff_isSymm.mpr (rawGram_symmetric a z
      (dataPairTrace_symm ρ h y)))
  normalizedGain (a i) (fun t => B t i)

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

theorem data_normalized_gains_exact (R : S.BaseTranscript) :
    dataNormalizedGains S.rho S.h R.rawObservation = R.normalizedCandidate := rfl
end NativeMenu.BaseTranscript

/-- Three-row factor made from the candidate imaginary vectors. -/
def searchVectorFactor {k : ℕ} (U : NonanchorId k → RQuat) : Matrix (Fin 3) (NonanchorId k) ℝ :=
  fun a i => imag (U i) a

/-- Whether the candidate factor must be mirrored to obtain its positive pivot representative. -/
def searchPivotFlip {k : ℕ} (U : NonanchorId k → RQuat) : Bool := by
  classical
  exact if hn : Nonempty (NonanchorId k) then
    decide ((pivot (searchVectorFactor U)
        (@maxTuple (NonanchorId k) _ (searchVectorFactor U) hn)).det < 0)
    else false

/-- Candidate gains put into the selected positive-pivot orientation. -/
def searchPositiveGains {k : ℕ} (U : NonanchorId k → RQuat) (i : NonanchorId k) : RQuat :=
  if searchPivotFlip U then mirror (U i) else U i

/-- The literal labelled directed chart: identity at the anchor or on a
    loop; the reverse direction is the conjugate of its same unordered gain. -/
def labelledGain {k : ℕ} (U : NonanchorId k → RQuat) (i j : Fin (k + 1)) : RQuat := by
  classical
  exact if hf : ∃ e : NonanchorId k, edgeL e=i ∧ edgeR e=j then U (Classical.choose hf)
    else if hr : ∃ e : NonanchorId k, edgeL e=j ∧ edgeR e=i then mirror (U (Classical.choose hr))
    else oneQ

instance candidateWord_neZero (n : Fin 4) : NeZero (n.val+3) := ⟨by omega⟩
/-- A cyclic word of length three, four, five or six on the physical labels. -/
abbrev CandidateWord (k : ℕ) := Σ n : Fin 4, (ZMod (n.val+3) → Fin (k+1))

instance {k : ℕ} : Nonempty (CandidateWord k) := ⟨⟨0,fun _ => 0⟩⟩

/-- Legality condition excluding equal adjacent labels, including across the closing edge. -/
def CandidateWord.admissible {k : ℕ} (w : CandidateWord k) : Prop :=
  ∀ i, w.2 i ≠ w.2 (i+1)

/-- Normalized trace predicted by candidate gains on the given cyclic slots. -/
def predictedTraceFromSlots {k n : ℕ} (slots : ZMod n → Fin (k + 1))
    (U : NonanchorId k → RQuat) : ℝ :=
  wordTrace n (fun i => toMatrix (labelledGain U (slots i) (slots (i + 1))))

/-- Normalized trace predicted on a word in the candidate catalogue. -/
def CandidateWord.predictedTrace {k : ℕ} (U : NonanchorId k → RQuat) (w : CandidateWord k) : ℝ :=
  predictedTraceFromSlots w.2 U

/-- Mean of a prediction evaluated on the original and mirrored gains. -/
def predictedTraceMean {k : ℕ} (trace : (NonanchorId k → RQuat) → ℝ)
    (U : NonanchorId k → RQuat) : ℝ :=
  (trace U + trace (fun e => mirror (U e))) / 2

/-- Difference of a prediction evaluated on the original and mirrored gains. -/
def predictedTraceDifference {k : ℕ} (trace : (NonanchorId k → RQuat) → ℝ)
    (U : NonanchorId k → RQuat) : ℝ :=
  trace U - trace (fun e => mirror (U e))

/-- Mean of the direct and globally mirrored predicted traces. -/
def CandidateWord.evenPart {k : ℕ} (U : NonanchorId k → RQuat) (w : CandidateWord k) : ℝ :=
  predictedTraceMean (fun gains => w.predictedTrace gains) U

/-- Signed difference between the direct and globally mirrored predicted traces. -/
def CandidateWord.oddPart {k : ℕ} (U : NonanchorId k → RQuat) (w : CandidateWord k) : ℝ :=
  predictedTraceDifference (fun gains => w.predictedTrace gains) U

/-- Absolute mirror-trace difference on legal words, and zero on illegal words. -/
def CandidateWord.separation {k : ℕ} (U : NonanchorId k → RQuat) (w : CandidateWord k) : ℝ := by
  classical
  exact if w.admissible then |w.oddPart U| else 0

lemma exists_maximum_candidate_word {k : ℕ} (U : NonanchorId k → RQuat) :
    ∃ w : CandidateWord k, ∀ v : CandidateWord k, v.separation U ≤ w.separation U := by
  classical
  obtain ⟨w,_,hw⟩ := Finset.exists_max_image (Finset.univ : Finset (CandidateWord k))
     (fun w => w.separation U) Finset.univ_nonempty
  exact ⟨w,fun v => hw v (Finset.mem_univ v)⟩

/-- A word attaining the maximum measured separation in the finite catalogue. -/
def maximumCandidateWord {k : ℕ} (U : NonanchorId k → RQuat) : CandidateWord k :=
  Classical.choose (exists_maximum_candidate_word U)

theorem maximum_candidate_word_spec {k : ℕ} (U : NonanchorId k → RQuat) (v : CandidateWord k) :
    v.separation U ≤ (maximumCandidateWord U).separation U :=
  Classical.choose_spec (exists_maximum_candidate_word U) v

lemma CandidateWord.admissible_of_pos {k : ℕ} (U : NonanchorId k → RQuat) (w : CandidateWord k)
    (hs : 0 < w.separation U) : w.admissible := by
  classical
  by_contra hw
  simp only [separation,ite_eq_right hw] at hs
  exact (lt_irrefl _) hs

/-- A candidate word packaged with the proofs that its length and slots are legal. -/
def CandidateWord.toOrientation {k : ℕ} (w : CandidateWord k) (hw : w.admissible) :
    OrientationWord k :=
  ⟨w.1.val+3,by omega,by have := w.1.isLt; omega,w.2,hw⟩


/-- The finite search enumerates every legal width-3..6 orientation word,
    not only a restricted catalogue of distinct-label loops. -/
theorem orientation_word_search_exhaustive {k : ℕ} (w : OrientationWord k) :
    ∃ v : CandidateWord k, ∃ hv : v.admissible, v.toOrientation hv = w := by
  rcases w with ⟨n,hn,hm,z,hl⟩
  have hN : n=3 ∨ n=4 ∨ n=5 ∨ n=6 := by omega
  rcases hN with rfl|rfl|rfl|rfl
  · exact ⟨⟨0,z⟩,hl,rfl⟩
  · exact ⟨⟨1,z⟩,hl,rfl⟩
  · exact ⟨⟨2,z⟩,hl,rfl⟩
  · exact ⟨⟨3,z⟩,hl,rfl⟩

/-- Empirical fallback scale of the candidate vector factor. -/
def selectorScale {k : ℕ} (U : NonanchorId k → RQuat) : ℝ :=
  fallbackScale (searchVectorFactor U)

/-- Maximum absolute three-column determinant of the candidate vector factor. -/
def selectorVolume {k : ℕ} (U : NonanchorId k → RQuat) : ℝ :=
  maximumVolume (searchVectorFactor U)

/-- Edge-count-scaled gain budget used by the selector. -/
def selectorBudget (k : ℕ) (τ : ℝ) : ℝ := 16*(EdgeCount k : ℝ)*τ

/-- Squared empirical scale after subtracting the selector's perturbation allowance. -/
def selectorGap {k : ℕ} (τ : ℝ) (U : NonanchorId k → RQuat) : ℝ :=
  (selectorScale U)^2-3*selectorBudget k τ

/-- Relative perturbation ratio given by the selector budget divided by the gap. -/
def selectorError {k : ℕ} (τ : ℝ) (U : NonanchorId k → RQuat) : ℝ :=
  selectorBudget k τ / selectorGap τ U

/-- Data-dependent normalization and pivot conditions needed for a reliable orientation choice. -/
def selectorRelativeGate {k : ℕ} (τ : ℝ) (U : NonanchorId k → RQuat) : Prop :=
  0 < EdgeCount k ∧ τ ≤ 1/(32*(EdgeCount k : ℝ)) ∧
    0 < selectorVolume U ∧ 0 < selectorGap τ U ∧ selectorError τ U ≤ 1/2048

/-- Minimum separation required for requesting the orientation measurement. -/
def selectorThreshold {k : ℕ} (τ : ℝ) (U : NonanchorId k → RQuat) : ℝ :=
  131072*selectorVolume U*selectorError τ U+2*(τ+306*selectorBudget k τ)

lemma selectorThreshold_nonneg {k : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (U : NonanchorId k → RQuat)
    (hg : selectorRelativeGate τ U) : 0 ≤ selectorThreshold τ U := by
  have hd := hg.2.2.1
  have hgap := hg.2.2.2.1
  unfold selectorThreshold selectorError selectorBudget
  positivity

/-- Classical argmax and gates at the actual fixed list of widths 3–6.
    No admissible contrast above threshold means no extra reading. -/
def candidateSelector {k : ℕ} (τ : ℝ) (hτ : 0 ≤ τ) (U : NonanchorId k → RQuat) :
    Option (OrientationWord k) := by
  classical
  let C := searchPositiveGains U
  let w := maximumCandidateWord C
  exact if hg : selectorRelativeGate τ U then
    if hw : selectorThreshold τ U < w.separation C then
      some (w.toOrientation (w.admissible_of_pos C ((selectorThreshold_nonneg
          τ hτ U hg).trans_lt hw)))
    else none
  else none

/-- On a dependent readout, the purity interface takes the observed numbers
    and the known calibrated parameters only. -/
def rawCandidateSelector {k : ℕ} (ρ h τ : ℝ) (hτ : 0 ≤ τ) (y : BaseQuery k → ℝ) :
    Option (OrientationWord k) := candidateSelector τ hτ (dataNormalizedGains ρ h y)

theorem candidate_selector_none_of_relative_failure {k : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (U : NonanchorId k → RQuat) (hg : ¬selectorRelativeGate τ U) :
    candidateSelector τ hτ U = none := by
  classical
  unfold candidateSelector
  rw [dite_eq_right hg]

theorem candidate_selector_none_of_contrast_failure {k : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (U : NonanchorId k → RQuat)
    (hcontrast : (maximumCandidateWord (searchPositiveGains U)).separation (searchPositiveGains U) ≤
        selectorThreshold τ U) : candidateSelector τ hτ U = none := by
  classical
  by_cases hg : selectorRelativeGate τ U
  · unfold candidateSelector
    dsimp only
    rw [dite_eq_left hg,dite_eq_right (not_lt_of_ge hcontrast)]
  · exact candidate_selector_none_of_relative_failure τ hτ U hg

theorem candidate_selector_picks_maximum {k : ℕ} (τ : ℝ) (hτ : 0 ≤ τ)
    (U : NonanchorId k → RQuat) (hg : selectorRelativeGate τ U)
    (hc : selectorThreshold τ U < (maximumCandidateWord (searchPositiveGains U)).separation
        (searchPositiveGains U)) :
    let C := searchPositiveGains U
    let w := maximumCandidateWord C
    candidateSelector τ hτ U =
      some (w.toOrientation (w.admissible_of_pos C ((selectorThreshold_nonneg
          τ hτ U hg).trans_lt hc))) := by
  classical
  unfold candidateSelector
  dsimp only
  rw [dite_eq_left hg,dite_eq_left hc]

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

theorem raw_selector_selects_candidate (R : S.BaseTranscript) :
    rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation =
      candidateSelector S.noiseBudget S.noiseBudget_nonneg R.normalizedCandidate := by
  rw [rawCandidateSelector,R.data_normalized_gains_exact]

theorem search_positive_gains_actual (R : S.BaseTranscript) :
    searchPositiveGains R.normalizedCandidate
        = R.fallbackRepresentative R.pivotRepresentativeFlip := rfl

theorem raw_selector_relative_gate_exact (R : S.BaseTranscript) :
    selectorRelativeGate S.noiseBudget R.normalizedCandidate ↔
      normalizationGate S ∧ R.relativePivotGate := by
  exact ⟨fun h => ⟨⟨h.1,h.2.1⟩,h.2.2⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩

theorem raw_selector_no_low_rank_orientation (R : S.BaseTranscript)
    (hr : R.normalizedImagFactor.rank ≤ 2) :
    rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation = none := by
  rw [R.raw_selector_selects_candidate]
  apply candidate_selector_none_of_relative_failure
  intro hg
  have hp : 0 < maximumVolume R.normalizedImagFactor := hg.2.2.1
  rw [maximumVolume_zero_of_rank_le_two _ hr] at hp
  exact (lt_irrefl _) hp

theorem raw_selector_extra_read_count (R : S.BaseTranscript) :
    Fintype.card (QueryWithOrientation k (R.tailFlag
      (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg))) ≤ baseCount k+1 :=
  (R.chosen_tail_count _).2

end NativeMenu.BaseTranscript
end C110.SingleStrength

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
namespace C110.SingleStrength
open AbphLean.GRR01.HolonomyReduction (QMat edgeProduct holonomy)
open AbphLean.GRR01.QuaternionMirror (RQuat mirror mirror_mirror imag oneQ
    toMatrix toMatrix_one toMatrix_mirror)
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback

/-- The reconstruction simultaneously mirrors all nonanchor labels, including
    the reversed occurrences of each directed gain. -/
theorem labelledGain_mirror {k : ℕ} (U : NonanchorId k → RQuat) (i j : Fin (k + 1)) :
    labelledGain (fun e => mirror (U e)) i j = mirror (labelledGain U i j) := by
  classical
  unfold labelledGain
  split_ifs
  · rfl
  · rfl
  · ext <;> simp [mirror, oneQ]

/-- The cyclic telescope is for actual ordered slots, including repeated
    labels. This is what lets one physical ring read the anchored trace. -/
theorem anchored_word_trace_invariant (n : ℕ) (U A : ZMod n → QMat)
    (hA : ∀ i, A i ∈ unitary QMat) :
    wordTrace n (fun i => A i*U i*(A (i+1))ᴴ) = wordTrace n U := by
  let V : ZMod n → QMat := fun i => A i*U i*(A (i+1))ᴴ
  have hprod (j : ℕ) : edgeProduct n V j =
      A 0*edgeProduct n U j*(A (j : ZMod n))ᴴ := by
    induction j with
    | zero =>
      simp only [edgeProduct, mul_one, Nat.cast_zero]
      exact (hA 0).2.symm
    | succ j ih =>
      have hu : (A (j : ZMod n))ᴴ * A (j : ZMod n) = 1 := (hA _).1
      simp only [edgeProduct,ih,V,Nat.cast_succ]
      calc
        _ = A 0*edgeProduct n U j*((A (j : ZMod n))ᴴ*A (j : ZMod n))*
              U (j : ZMod n)*(A ((j : ZMod n)+1))ᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hu,mul_one]; simp only [Matrix.mul_assoc]
  have ht : Matrix.trace (edgeProduct n V n) = Matrix.trace (edgeProduct n U n) := by
    rw [hprod,ZMod.natCast_self,Matrix.trace_mul_comm,← Matrix.mul_assoc]
    have h0 : (A 0)ᴴ*A 0 = 1 := (hA 0).1
    rw [h0,one_mul]
  unfold wordTrace wordHolonomy holonomy
  exact congrArg (fun z : ℂ => z.re/2) ht

namespace NativeMenu
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p]

theorem anchorGain_diag_exact (S : NativeMenu k p) (i : Fin (k + 1)) : S.anchorGain i i = 1 := by
  rw [anchorGain,S.hDiag i,mul_one]
  exact (S.edgeUnitary 0 i).2

theorem anchorGain_reverse_exact (S : NativeMenu k p) (i j : Fin (k + 1)) :
    S.anchorGain j i = (S.anchorGain i j)ᴴ := by
  rw [anchorGain,anchorGain,Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose,S.hRev i j,Matrix.mul_assoc]

theorem labelled_gain_true_matrix (S : NativeMenu k p) (i j : Fin (k + 1)) :
    toMatrix (labelledGain S.anchorCoordinates i j) = S.anchorGain i j := by
  classical
  unfold labelledGain
  split_ifs with hF hR
  · obtain ⟨hl,hr⟩ := Classical.choose_spec hF
    rw [S.anchorCoordinates_readback,hl,hr]
  · obtain ⟨hl,hr⟩ := Classical.choose_spec hR
    rw [toMatrix_mirror,S.anchorCoordinates_readback,hl,hr,← S.anchorGain_reverse_exact]
  · rw [toMatrix_one]
    by_cases hi : i=0
    · subst i
      exact (S.anchored_anchor_identity j).1.symm
    by_cases hj : j=0
    · subst j
      exact (S.anchored_anchor_identity i).2.symm
    rcases lt_trichotomy i j with ht|ht|ht
    · exact False.elim (hF (nonanchor_endpoints_complete i j hi hj ht).exists)
    · subst j
      exact (S.anchorGain_diag_exact i).symm
    · exact False.elim (hR (nonanchor_endpoints_complete j i hj hi ht).exists)

theorem true_candidate_word_is_physical (S : NativeMenu k p) (w : CandidateWord k) :
    w.predictedTrace S.anchorCoordinates =
      wordTrace (w.1.val+3) (fun i => S.U (w.2 i) (w.2 (i+1))) := by
  unfold CandidateWord.predictedTrace predictedTraceFromSlots
  simp only [S.labelled_gain_true_matrix,anchorGain]
  exact anchored_word_trace_invariant _ _ _ (fun i => S.edgeUnitary 0 (w.2 i))

end NativeMenu

/-- Literal sign rule from the single measured estimate. False retains
    the positive candidate representative; true takes its global mirror. -/
def orientationSign (F h t : ℝ) : Bool := decide ((t-F)*h < 0)

/-- Resolve the common mirror choice from one measured trace. -/
def orientReconstructionGains {k : ℕ} (U : NonanchorId k → RQuat)
    (mean contrast reading : ℝ) (i : NonanchorId k) : RQuat :=
  if orientationSign mean contrast reading then mirror (U i) else U i

private theorem orientationSign_correct (F h Ftrue htrue ε δ τ t : ℝ) (flip : Bool)
    (hF : |Ftrue - F| ≤ ε) (hO : |htrue - h| ≤ δ)
    (hT : |t - (if flip then Ftrue - htrue / 2 else Ftrue + htrue / 2)| ≤ τ)
    (hthreshold : δ + 2 * (τ + ε) < |h|) : orientationSign F h t = flip := by
  have hε : 0 ≤ ε := (abs_nonneg _).trans hF
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hO
  have hτ : 0 ≤ τ := (abs_nonneg _).trans hT
  have hf := abs_le.mp hF
  have ho := abs_le.mp hO
  cases flip
  · change |t-(Ftrue+htrue/2)| ≤ τ at hT
    have hr := abs_le.mp hT
    have hp : 0 < (t-F)*h := by
      by_cases hie : 0 ≤ h
      · rw [abs_of_nonneg hie] at hthreshold
        exact mul_pos (by linarith [hf.1,ho.1,hr.1]) (by linarith)
      · have hn := lt_of_not_ge hie
        rw [abs_of_neg hn] at hthreshold
        exact mul_pos_of_neg_of_neg (by linarith [hf.2,ho.2,hr.2]) hn
    simp [orientationSign,not_lt_of_ge hp.le]
  · change |t-(Ftrue-htrue/2)| ≤ τ at hT
    have hr := abs_le.mp hT
    have hp : (t-F)*h < 0 := by
      by_cases hie : 0 ≤ h
      · rw [abs_of_nonneg hie] at hthreshold
        exact mul_neg_of_neg_of_pos (by linarith [hf.2,ho.1,hr.2]) (by linarith)
      · have hn := lt_of_not_ge hie
        rw [abs_of_neg hn] at hthreshold
        exact mul_neg_of_pos_of_neg (by linarith [hf.1,ho.2,hr.1]) hn
    simp [orientationSign,hp]

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- Mirror choice for the true gains relative to the selected pivot in the comparison proof. -/
def sourcePivotFlip (R : S.BaseTranscript) (hg : normalizationGate S) : Bool := by
  classical
  exact decide ((R.trueSelectedPivot hg.1).det < 0)

/-- Truth-side chart, used in the proof only, not an input to the selector. -/
def sourceChartGains (R : S.BaseTranscript) (hg : normalizationGate S)
    (i : NonanchorId k) : RQuat :=
  if R.sourcePivotFlip hg then mirror (S.anchorCoordinates i) else S.anchorCoordinates i

theorem source_chart_trace_correct (R : S.BaseTranscript) (hg : normalizationGate S)
    (w : CandidateWord k) :
    (if R.sourcePivotFlip hg then w.evenPart (R.sourceChartGains hg) -
        w.oddPart (R.sourceChartGains hg)/2
     else w.evenPart (R.sourceChartGains hg) + w.oddPart (R.sourceChartGains hg)/2) =
      wordTrace (w.1.val+3) (fun i => S.U (w.2 i) (w.2 (i+1))) := by
  rw [← S.true_candidate_word_is_physical]
  by_cases hf : R.sourcePivotFlip hg = true
  · have ht : R.sourceChartGains hg = fun i => mirror (S.anchorCoordinates i) := by
      funext i
      simp [sourceChartGains,hf]
    simp only [hf, ite_true, CandidateWord.evenPart, CandidateWord.oddPart,
      predictedTraceMean, predictedTraceDifference, ht, mirror_mirror]
    ring
  · have he : R.sourcePivotFlip hg = false := by cases h : R.sourcePivotFlip hg <;> simp_all
    have ht : R.sourceChartGains hg = S.anchorCoordinates := by
      funext i
      simp [sourceChartGains,he]
    simp only [he, Bool.false_eq_true, ite_false, CandidateWord.evenPart, CandidateWord.oddPart,
      predictedTraceMean, predictedTraceDifference, ht]
    ring

/-- Conditional readback of the actual single physical orientation read. The
    two signed stability inequalities are the still-separate word certificate,
    and are not assumed by the data-only selector. -/
theorem measured_orientation_sign_of_word_certificate (R : S.BaseTranscript)
    (hg : normalizationGate S) (w : CandidateWord k) (hw : w.admissible)
    (O : R.radii.WordRead w.2 hw)
    (hEven : |w.evenPart (R.sourceChartGains hg) -
      w.evenPart (searchPositiveGains R.normalizedCandidate)| ≤ 306 * gainBudget S)
    (hOdd : |w.oddPart (R.sourceChartGains hg) -
      w.oddPart (searchPositiveGains R.normalizedCandidate)| ≤
        131072 * maximumVolume R.normalizedImagFactor * R.relativeError)
    (hGate : selectorThreshold S.noiseBudget R.normalizedCandidate <
      |w.oddPart (searchPositiveGains R.normalizedCandidate)|) :
    orientationSign (w.evenPart (searchPositiveGains R.normalizedCandidate))
      (w.oddPart (searchPositiveGains R.normalizedCandidate)) O.estimate
          = R.sourcePivotFlip hg := by
  apply orientationSign_correct _ _ (w.evenPart (R.sourceChartGains hg))
    (w.oddPart (R.sourceChartGains hg)) (306*gainBudget S)
    (131072*maximumVolume R.normalizedImagFactor*R.relativeError) S.noiseBudget _ _ hEven hOdd
  · rw [R.source_chart_trace_correct hg w]
    exact (R.adaptive_word_error (w.toOrientation hw) O).2
  · exact hGate

end NativeMenu.BaseTranscript
end C110.SingleStrength


/-! DRE14 Eq14.14: actual maximum-volume pivot, relative Gram control,
and corresponding oriented determinants. Orientation is explicitly conditional. -/
noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder
namespace GRR01.RelativeOrientedTriples
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback
open GRR01.RelativePivotCoefficients

lemma operator_entry_bound (M : M3) (i j : Fin 3) : |M i j| ≤ ‖M‖ := by
  let z : R3 := EuclideanSpace.single j 1
  have hz : ‖z‖ = 1 := by simp [z]
  have ha := matrix_action_norm M z
  have hi := PiLp.norm_apply_le (M.toEuclideanLin z) i
  have hv : (M.toEuclideanLin z) i = M i j := by
    change (M *ᵥ z) i = M i j
    simp [z, Matrix.mulVec, dotProduct]
  rw [hv, Real.norm_eq_abs] at hi
  rw [hz, mul_one] at ha
  exact hi.trans ha

lemma inverse_operator_bound (P : M3) (hs : 0 < leastLeftSingularValue P)
    (hd : P.det ≠ 0) : ‖P⁻¹‖ ≤ 1 / leastLeftSingularValue P := by
  rw [Matrix.cstar_norm_def]
  apply (Matrix.toEuclideanCLM (𝕜 := ℝ) P⁻¹).opNorm_le_bound (by positivity)
  intro y
  have h := actual_singular_floor P (P⁻¹.toEuclideanLin y)
  have hi : P.toEuclideanLin (P⁻¹.toEuclideanLin y) = y := by
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
    simp
  rw [hi] at h
  change ‖P⁻¹.toEuclideanLin y‖ ≤ (1 / leastLeftSingularValue P) * ‖y‖
  have hh : ‖P⁻¹.toEuclideanLin y‖ ≤ ‖y‖/leastLeftSingularValue P :=
    (le_div_iff₀ hs).mpr (by simpa [mul_comm] using h)
  simpa [div_eq_mul_inv, mul_comm] using hh

/-- Gram of the second pivot normalized on both sides by the inverse of the first. -/
def relativeGram (P Q : M3) : M3 := P⁻¹ᵀ * pivotGram Q * P⁻¹

lemma relativeGram_sub_one (P Q : M3) (hd : P.det ≠ 0) :
    relativeGram P Q - 1 = P⁻¹ᵀ * (pivotGram Q-pivotGram P) * P⁻¹ := by
  have hi : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  have he : P⁻¹ᵀ * pivotGram P * P⁻¹ = 1 := by
    rw [pivotGram, Matrix.mul_assoc, Matrix.mul_assoc, hi, Matrix.mul_one,
      ← Matrix.transpose_mul, hi, Matrix.transpose_one]
  rw [relativeGram, Matrix.mul_sub, Matrix.sub_mul, he]

lemma relative_gram_operator_bound (P Q : M3) (b : ℝ) (hb : 0 ≤ b)
    (hd : P.det ≠ 0) (hg : 0 < leastLeftSingularValue P ^ 2 - 3 * b)
    (hbudget : ‖pivotGram Q - pivotGram P‖ ≤ 3 * b) :
    ‖relativeGram P Q-1‖ ≤ 3*(b/(leastLeftSingularValue P^2-3*b)) := by
  let s := leastLeftSingularValue P
  let g := s^2-3*b
  have hs : 0 < s := by dsimp [s]; nlinarith [leastLeftSingularValue_nonneg P]
  have hI := inverse_operator_bound P hs hd
  have ht : ‖P⁻¹ᵀ‖ = ‖P⁻¹‖ := by
    change ‖star (P⁻¹)‖ = ‖P⁻¹‖
    exact norm_star _
  rw [relativeGram_sub_one P Q hd]
  calc
    _ ≤ ‖P⁻¹ᵀ‖ * ‖pivotGram Q-pivotGram P‖ * ‖P⁻¹‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ (1/s)*(3*b)*(1/s) := by
      rw [ht]
      exact mul_le_mul (mul_le_mul hI hbudget (norm_nonneg _) (by positivity)) hI
        (norm_nonneg _) (by positivity)
    _ = 3*b/s^2 := by field_simp
    _ ≤ 3*(b/g) := by
      have hsg : g ≤ s^2 := by dsimp [g]; linarith
      have he := div_le_div_of_nonneg_left hb hg hsg
      simpa only [g, s, mul_div_assoc] using
        mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 3)

/-- Direct finite polynomial bound; no eigenvalue perturbation certificate. -/
lemma det_near_one (E : M3) (t : ℝ) (ht : 0 ≤ t)
    (hE : ∀ i j, |E i j| ≤ t) :
    |((1 : M3)+E).det-1| ≤ 3*t+6*t^2+6*t^3 := by
  have h2 (i j k l : Fin 3) : |E i j*E k l| ≤ t^2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul (hE i j) (hE k l) (abs_nonneg _) ht
  have h3 (i j k l p q : Fin 3) : |E i j*E k l*E p q| ≤ t^3 := by
    rw [abs_mul]
    calc
      _ ≤ t^2*t := mul_le_mul (h2 i j k l) (hE p q) (abs_nonneg _) (sq_nonneg _)
      _ = t^3 := by ring
  have he : ((1 : M3)+E).det-1 =
    E 0 0+E 1 1+E 2 2 + E 0 0*E 1 1+E 0 0*E 2 2+E 1 1*E 2 2 -
    E 1 2*E 2 1-E 0 1*E 1 0-E 0 2*E 2 0 +
    E 0 0*E 1 1*E 2 2-E 0 0*E 1 2*E 2 1-E 0 1*E 1 0*E 2 2+
    E 0 1*E 1 2*E 2 0+E 0 2*E 1 0*E 2 1-E 0 2*E 1 1*E 2 0 := by
    simp [Matrix.det_fin_three, Matrix.add_apply]
    ring
  rw [he]
  have a := abs_le.mp (hE 0 0)
  have b := abs_le.mp (hE 1 1)
  have c := abs_le.mp (hE 2 2)
  have d := abs_le.mp (h2 0 0 1 1)
  have f := abs_le.mp (h2 0 0 2 2)
  have g := abs_le.mp (h2 1 1 2 2)
  have h := abs_le.mp (h2 1 2 2 1)
  have i := abs_le.mp (h2 0 1 1 0)
  have j := abs_le.mp (h2 0 2 2 0)
  have k := abs_le.mp (h3 0 0 1 1 2 2)
  have l := abs_le.mp (h3 0 0 1 2 2 1)
  have m := abs_le.mp (h3 0 1 1 0 2 2)
  have n := abs_le.mp (h3 0 1 1 2 2 0)
  have p := abs_le.mp (h3 0 2 1 0 2 1)
  have q := abs_le.mp (h3 0 2 1 1 2 0)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

lemma det_relative_gram_error (P Q : M3) (b : ℝ) (hb : 0 ≤ b)
    (hd : P.det ≠ 0) (hg : 0 < leastLeftSingularValue P ^ 2 - 3 * b)
    (hgate : b / (leastLeftSingularValue P ^ 2 - 3 * b) ≤ 1 / 2048)
    (hbudget : ‖pivotGram Q - pivotGram P‖ ≤ 3 * b) :
    |(relativeGram P Q).det-1| ≤ 10*(b/(leastLeftSingularValue P^2-3*b)) := by
  let e := b/(leastLeftSingularValue P^2-3*b)
  have he : 0 ≤ e := div_nonneg hb (le_of_lt hg)
  have ho := relative_gram_operator_bound P Q b hb hd hg hbudget
  have hp := det_near_one (relativeGram P Q-1) (3*e) (by positivity) (by
    intro i j
    exact (operator_entry_bound _ i j).trans ho)
  have hid : (1 : M3)+(relativeGram P Q-1)=relativeGram P Q := by abel
  rw [hid] at hp
  have he2 : e^2 ≤ e/2048 := by nlinarith [mul_nonneg he (sub_nonneg.mpr hgate)]
  have he3 : e^3 ≤ e/(2048^2) := by
    have hh := mul_le_mul_of_nonneg_right he2 he
    nlinarith
  calc
    _ ≤ 3*(3*e)+6*(3*e)^2+6*(3*e)^3 := hp
    _ ≤ 10*e := by nlinarith

lemma det_relativeGram (P Q : M3) :
    (relativeGram P Q).det = (Q.det/P.det)^2 := by
  simp only [relativeGram, pivotGram, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
  simp only [div_eq_mul_inv, pow_two]
  ring

/-- Same-orientation positive pivot-volume ratio, derived from actual Gram error. -/
lemma positive_pivot_ratio (P Q : M3) (b : ℝ) (hb : 0 ≤ b)
    (hd : P.det ≠ 0) (hg : 0 < leastLeftSingularValue P ^ 2 - 3 * b)
    (hgate : b / (leastLeftSingularValue P ^ 2 - 3 * b) ≤ 1 / 2048)
    (hbudget : ‖pivotGram Q - pivotGram P‖ ≤ 3 * b)
    (hor : 0 < P.det * Q.det) :
    0 < Q.det/P.det ∧
    |Q.det/P.det-1| ≤ 12*(b/(leastLeftSingularValue P^2-3*b)) := by
  have hr : 0 < Q.det/P.det := by
    apply div_pos_iff.mpr
    rcases mul_pos_iff.mp hor with h | h
    · exact Or.inl ⟨h.2, h.1⟩
    · exact Or.inr ⟨h.2, h.1⟩
  have hdet := det_relative_gram_error P Q b hb hd hg hgate hbudget
  rw [det_relativeGram] at hdet
  have hle : |Q.det/P.det-1| ≤ |(Q.det/P.det)^2-1| := by
    calc
      _ = |Q.det/P.det-1| *1 := by ring
      _ ≤ |Q.det/P.det-1| *|Q.det/P.det+1| := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        rw [abs_of_nonneg (by linarith)]
        linarith
      _ = |(Q.det/P.det)^2-1| := by
        rw [← abs_mul]
        congr 1
        ring
  refine ⟨hr, (hle.trans hdet).trans ?_⟩
  have he : 0 ≤ b/(leastLeftSingularValue P^2-3*b) := div_nonneg hb (le_of_lt hg)
  nlinarith

lemma triple_product_error (a b c x y z δ : ℝ) (hδ : 0 ≤ δ)
    (_ha : |a| ≤ 2) (hb : |b| ≤ 2) (hc : |c| ≤ 2)
    (hx : |x| ≤ 2) (hy : |y| ≤ 2) (_hz : |z| ≤ 2)
    (hax : |a - x| ≤ δ) (hby : |b - y| ≤ δ) (hcz : |c - z| ≤ δ) :
    |a*b*c-x*y*z| ≤ 12*δ := by
  have h1 : |(a-x)*b*c| ≤ 4*δ := by
    simp only [abs_mul]
    calc
      _ ≤ δ*2*2 := mul_le_mul
        (mul_le_mul hax hb (abs_nonneg _) hδ) hc (abs_nonneg _) (by positivity)
      _ = 4*δ := by ring
  have h2 : |x*(b-y)*c| ≤ 4*δ := by
    simp only [abs_mul]
    calc
      _ ≤ 2*δ*2 := mul_le_mul
        (mul_le_mul hx hby (abs_nonneg _) (by norm_num)) hc (abs_nonneg _) (by positivity)
      _ = 4*δ := by ring
  have h3 : |x*y*(c-z)| ≤ 4*δ := by
    simp only [abs_mul]
    calc
      _ ≤ 2*2*δ := mul_le_mul
        (mul_le_mul hx hy (abs_nonneg _) (by norm_num)) hcz (abs_nonneg _) (by norm_num)
      _ = 4*δ := by ring
  have he : a*b*c-x*y*z=(a-x)*b*c+x*(b-y)*c+x*y*(c-z) := by ring
  rw [he]
  calc
    _ ≤ |(a-x)*b*c+x*(b-y)*c|+|x*y*(c-z)| := abs_add_le _ _
    _ ≤ |(a-x)*b*c|+|x*(b-y)*c|+|x*y*(c-z)| := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 12*δ := by linarith

lemma coefficient_det_error (A B : M3) (δ : ℝ) (hδ : 0 ≤ δ)
    (hA : ∀ i j, |A i j| ≤ 2) (hB : ∀ i j, |B i j| ≤ 2)
    (hdiff : ∀ i j, |A i j - B i j| ≤ δ) : |A.det-B.det| ≤ 72*δ := by
  have h (i j k l p q : Fin 3) :
      |A i j*A k l*A p q-B i j*B k l*B p q| ≤ 12*δ :=
    triple_product_error _ _ _ _ _ _ δ hδ (hA i j) (hA k l) (hA p q)
      (hB i j) (hB k l) (hB p q) (hdiff i j) (hdiff k l) (hdiff p q)
  have a := abs_le.mp (h 0 0 1 1 2 2)
  have b := abs_le.mp (h 0 0 1 2 2 1)
  have c := abs_le.mp (h 0 1 1 0 2 2)
  have d := abs_le.mp (h 0 1 1 2 2 0)
  have e := abs_le.mp (h 0 2 1 0 2 1)
  have f := abs_le.mp (h 0 2 1 1 2 0)
  rw [Matrix.det_fin_three, Matrix.det_fin_three]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Three-column matrix of coefficients for a second triple relative to a chosen pivot. -/
def coefficientTriple (V : Matrix (Fin 3) n ℝ) (t u : Fin 3 → n) : M3 :=
  fun i j => coefficients V t (u j) i

omit [Fintype n] [DecidableEq n] in
lemma triple_reconstruction (V : Matrix (Fin 3) n ℝ) (t u : Fin 3 → n)
    (hd : (pivot V t).det ≠ 0) : pivot V u=pivot V t*coefficientTriple V t u := by
  ext i j
  have h := congrFun (reconstruction V t hd (u j)) i
  exact h.symm

omit [Fintype n] [DecidableEq n] in
lemma coefficientTriple_det (V : Matrix (Fin 3) n ℝ) (t u : Fin 3 → n)
    (hd : (pivot V t).det ≠ 0) :
    (pivot V u).det=(pivot V t).det*(coefficientTriple V t u).det := by
  rw [triple_reconstruction V t u hd, Matrix.det_mul]


omit [Fintype n] [DecidableEq n] in
/-- Perturb the actual already-selected positive pivots. A maximum tuple is
    an explicit input, so the same tuple is used after either global sign
    change, even when maximum volume is attained by multiple tuples. -/
theorem fixed_positive_pivot_triples
    (V W : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) (b : ℝ) (hb : 0 ≤ b)
    (hmax : IsMaximumVolume V t)
    (hdP : 0 < (pivot V t).det) (hdQ' : 0 < (pivot W t).det)
    (hGram : ‖pivotGram (pivot W t) - pivotGram (pivot V t)‖ ≤ 3 * b)
    (hgap : 0 < leastLeftSingularValue (pivot V t) ^ 2 - 3 * b)
    (hgate : b / (leastLeftSingularValue (pivot V t) ^ 2 - 3 * b) ≤ 1 / 2048)
    (hCoeff : ∀ j, ‖coefficientVector W t j - coefficientVector V t j‖ ≤
      7 * (b / (leastLeftSingularValue (pivot V t) ^ 2 - 3 * b))) :
    let e := b/(leastLeftSingularValue (pivot V t)^2-3*b)
    let d := (pivot V t).det
    |(pivot W t).det/d-1| ≤ 12*e ∧
    ∀ u : Fin 3 → n,
      |(pivot W u).det-(pivot V u).det| ≤ 1024*d*e ∧
      |(pivot W u).det| ≤ 2*d := by
  dsimp only
  let P := pivot V t
  let Q := pivot W t
  let g := leastLeftSingularValue P^2-3*b
  let e := b/g
  let d := P.det
  have hd : P.det ≠ 0 := ne_of_gt hdP
  have hdQ : Q.det ≠ 0 := ne_of_gt hdQ'
  have he : 0 ≤ e := div_nonneg hb (le_of_lt hgap)
  have hegate : e ≤ 1/2048 := hgate
  have hr := positive_pivot_ratio P Q b hb hd hgap hgate hGram (mul_pos hdP hdQ')
  let r := Q.det/P.det
  have hrpos : 0 < r := hr.1
  have hrerror : |r-1| ≤ 12*e := hr.2
  have hr2 : r ≤ 2 := by
    have hh := (abs_le.mp hrerror).2
    linarith
  have hdiff (j : n) (a : Fin 3) :
      |coefficients W t j a-coefficients V t j a| ≤ 7*e := by
    have h := PiLp.norm_apply_le (coefficientVector W t j-coefficientVector V t j) a
    have hh : |coefficients W t j a-coefficients V t j a| ≤
      ‖coefficientVector W t j-coefficientVector V t j‖ := by
      simpa only [coefficientVector,PiLp.sub_apply,PiLp.toLp_apply,Real.norm_eq_abs] using h
    exact hh.trans (hCoeff j)
  have hcV := coefficients_entry_le_one V t hmax hd
  have hcW (j : n) (a : Fin 3) : |coefficients W t j a| ≤ 2 := by
    calc
      _ = |(coefficients W t j a-coefficients V t j a)+coefficients V t j a| := by congr 1; ring
      _ ≤ |coefficients W t j a-coefficients V t j a|+|coefficients V t j a| := abs_add_le _ _
      _ ≤ 7*e+1 := add_le_add (hdiff j a) (hcV j a)
      _ ≤ 2 := by linarith
  refine ⟨hrerror,?_⟩
  intro u
  let A := coefficientTriple W t u
  let B := coefficientTriple V t u
  have hAB : |A.det-B.det| ≤ 504*e := by
    have hh := coefficient_det_error A B (7*e) (by positivity)
      (fun i j => hcW (u j) i) (fun i j => (hcV (u j) i).trans (by norm_num))
      (fun i j => hdiff (u j) i)
    nlinarith
  have hmaxdet : |(pivot V u).det| ≤ d := by
    have hp := hmax u
    change |(pivot V u).det| ≤ |P.det| at hp
    rwa [abs_of_pos hdP] at hp
  have hB : |B.det| ≤ 1 := by
    have hx := hmaxdet
    rw [coefficientTriple_det V t u hd,abs_mul,abs_of_pos hdP] at hx
    change d*|B.det| ≤ d at hx
    nlinarith
  have hQ : Q.det=P.det*r := by
    dsimp only [r]
    field_simp [hd]
  have herr : |(pivot W u).det-(pivot V u).det| ≤ 1024*d*e := by
    rw [coefficientTriple_det W t u hdQ,coefficientTriple_det V t u hd]
    change |Q.det*A.det-P.det*B.det| ≤ 1024*d*e
    rw [hQ]
    have hid : P.det*r*A.det-P.det*B.det =
      P.det*(r*(A.det-B.det)+(r-1)*B.det) := by ring
    rw [hid,abs_mul,abs_of_pos hdP]
    have hh : |r*(A.det-B.det)+(r-1)*B.det| ≤ 1020*e := by
      calc
        _ ≤ |r*(A.det-B.det)|+|(r-1)*B.det| := abs_add_le _ _
        _ = r*|A.det-B.det|+|r-1| * |B.det| := by rw [abs_mul,abs_mul,abs_of_pos hrpos]
        _ ≤ 2*(504*e)+(12*e)*1 := add_le_add
          (mul_le_mul hr2 hAB (abs_nonneg _) (by norm_num))
          (mul_le_mul hrerror hB (abs_nonneg _) (by positivity))
        _ = 1020*e := by ring
    have hdd : 0 ≤ d := le_of_lt hdP
    calc
      _ ≤ d*(1020*e) := mul_le_mul_of_nonneg_left hh hdd
      _ ≤ 1024*d*e := by nlinarith [mul_nonneg hdd he]
  refine ⟨herr, ?_⟩
  calc
    _ = |((pivot W u).det-(pivot V u).det)+(pivot V u).det| := by congr 1; ring
    _ ≤ |(pivot W u).det-(pivot V u).det|+|(pivot V u).det| := abs_add_le _ _
    _ ≤ 1024*d*e+d := add_le_add herr hmaxdet
    _ ≤ 2*d := by
      have hh := mul_le_mul_of_nonneg_left hegate (le_of_lt hdP)
      nlinarith

end GRR01.RelativeOrientedTriples

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
namespace C110.SingleStrength
open AbphLean.GRR01.QuaternionMirror (RQuat imag mirror)
open GRR01.RelativePivotCoefficients GRR01.ProperReflectionFallback GRR01.MaximumVolumePivot

private theorem det_neg_pivot {n : Type*} (V : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) :
    (pivot (-V) t).det = -(pivot V t).det := by
  change (-pivot V t).det = _
  rw [Matrix.det_neg]
  norm_num

private theorem coefficientVector_neg {n : Type*}
    (V : Matrix (Fin 3) n ℝ) (t : Fin 3 → n)
    (hd : (pivot V t).det ≠ 0) (i : n) :
    coefficientVector (-V) t i = coefficientVector V t i := by
  have hdn : (pivot (-V) t).det ≠ 0 := by rw [det_neg_pivot]; exact neg_ne_zero.mpr hd
  have hp := reconstruction (-V) t hdn i
  change (-pivot V t) *ᵥ coefficients (-V) t i = -V.col i at hp
  rw [Matrix.neg_mulVec] at hp
  unfold coefficientVector
  congr 1
  have hinv := Matrix.nonsing_inv_mul (pivot V t) (isUnit_iff_ne_zero.mpr hd)
  have hr : coefficients (-V) t i = (pivot V t)⁻¹ *ᵥ ((pivot V t) *ᵥ coefficients (-V) t i) := by
    rw [Matrix.mulVec_mulVec,hinv,Matrix.one_mulVec]
  change coefficients (-V) t i = (pivot V t)⁻¹ *ᵥ V.col i
  exact hr.trans (congrArg (fun x => (pivot V t)⁻¹ *ᵥ x) (neg_injective hp))

theorem search_vector_mirror {k : ℕ} (U : NonanchorId k → RQuat) :
    searchVectorFactor (fun i => mirror (U i)) = -searchVectorFactor U := by
  ext a i
  fin_cases a <;> rfl

open AbphLean.GRR01.QuaternionMirror (normSq dot dot_eq_dotProduct)
open GRR01.QuaternionGainDistance (vector_dot_eq_norm_sq)

/-- A unit quaternion's actual imaginary coordinates lie in the unit ball. -/
private lemma unit_imag_norm_le_one (q : RQuat) (hq : normSq q = 1) :
    ‖WithLp.toLp 2 (imag q)‖ ≤ 1 := by
  have hsq : q.s^2 + ‖WithLp.toLp 2 (imag q)‖^2 = 1 := by
    rw [← vector_dot_eq_norm_sq, ← dot_eq_dotProduct]
    simpa [AbphLean.GRR01.QuaternionMirror.normSq, dot, pow_two, add_assoc] using hq
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  nlinarith [sq_nonneg q.s]

/-- The actual least singular value is bounded by an actual pivot column. -/
private lemma singular_le_first_column (P : M3) :
    leastLeftSingularValue P ≤ ‖WithLp.toLp 2 (fun k => P k 0)‖ := by
  let x : R3 := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
  have hx : ‖x‖ = 1 := by simp [x, PiLp.norm_single]
  have hact : P.toEuclideanLin x = WithLp.toLp 2 (fun k => P k 0) := by
    ext k
    change (P *ᵥ x.ofLp) k = P k 0
    simp [x, Matrix.mulVec, dotProduct, PiLp.single_apply]
  have hs := actual_singular_floor P x
  simpa only [hx, hact,mul_one] using hs

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- True vector factor in the orientation chart used to compare it with measured data. -/
def truePositiveFactor (R : S.BaseTranscript) (hg : normalizationGate S) :
    Matrix (Fin 3) (NonanchorId k) ℝ := searchVectorFactor (R.sourceChartGains hg)

/-- Triple of true positive-oriented columns evaluated at the measured pivot indices. -/
def truePositivePivot (R : S.BaseTranscript) (hg : normalizationGate S) : M3 :=
  pivot (R.truePositiveFactor hg) (R.selectedPivotTuple hg.1)

theorem true_positive_factor_formula (R : S.BaseTranscript) (hg : normalizationGate S) :
    R.truePositiveFactor hg
        = if R.sourcePivotFlip hg then -S.trueVectorFactor else S.trueVectorFactor := by
  have heq : searchVectorFactor S.anchorCoordinates = S.trueVectorFactor := rfl
  by_cases hf : R.sourcePivotFlip hg = true
  · have h : R.sourceChartGains hg = fun i => mirror (S.anchorCoordinates i) := by
      funext i
      simp [sourceChartGains,hf]
    simp only [truePositiveFactor,hf,ite_true,h,search_vector_mirror,heq]
  · have he : R.sourcePivotFlip hg = false := by cases h : R.sourcePivotFlip hg <;> simp_all
    have h : R.sourceChartGains hg = S.anchorCoordinates := by
      funext i
      simp [sourceChartGains,he]
    simp only [truePositiveFactor,he,Bool.false_eq_true,ite_false,h,heq]

theorem true_positive_pivot_det_exact (R : S.BaseTranscript) (hg : normalizationGate S) :
    (R.truePositivePivot hg).det = |(R.trueSelectedPivot hg.1).det| := by
  unfold truePositivePivot
  rw [R.true_positive_factor_formula hg]
  by_cases hn : (R.trueSelectedPivot hg.1).det < 0
  · have hf : R.sourcePivotFlip hg = true := by simp [sourcePivotFlip,hn]
    simp only [hf,ite_true,det_neg_pivot]
    exact (abs_of_neg hn).symm
  · have hf : R.sourcePivotFlip hg = false := by simp [sourcePivotFlip,hn]
    simp only [hf,Bool.false_eq_true,ite_false]
    exact (abs_of_nonneg (le_of_not_gt hn)).symm

theorem true_positive_pivot_gram_exact (R : S.BaseTranscript) (hg : normalizationGate S) :
    pivotGram (R.truePositivePivot hg) = pivotGram (R.trueSelectedPivot hg.1) := by
  unfold truePositivePivot
  rw [R.true_positive_factor_formula hg]
  split_ifs
  · change pivotGram (-R.trueSelectedPivot hg.1) = _
    simp [pivotGram]
  · rfl

theorem true_positive_pivot_is_strict (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) : 0 < (R.truePositivePivot hg).det := by
  rw [R.true_positive_pivot_det_exact hg]
  exact abs_pos.mpr (R.selected_relative_pivot_certificate hg (ne_of_gt hRel.1) hRel.2.1).1

theorem true_positive_coefficients_exact (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) (i : NonanchorId k) :
    coefficientVector (R.truePositiveFactor hg) (R.selectedPivotTuple hg.1) i =
      coefficientVector S.trueVectorFactor (R.selectedPivotTuple hg.1) i := by
  rw [R.true_positive_factor_formula hg]
  split_ifs
  · apply coefficientVector_neg
    exact (R.selected_relative_pivot_certificate hg (ne_of_gt hRel.1) hRel.2.1).1
  · rfl

theorem candidate_positive_coefficients_exact (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) (i : NonanchorId k) :
    coefficientVector (R.representativeFactor R.pivotRepresentativeFlip)
        (R.selectedPivotTuple hg.1) i =
      coefficientVector R.normalizedImagFactor (R.selectedPivotTuple hg.1) i := by
  unfold representativeFactor
  split_ifs with h
  · apply coefficientVector_neg
    intro h0
    have hd0 : (R.measuredPositivePivot hg.1).det = 0 := by
      unfold measuredPositivePivot representativeFactor
      simp only [h,ite_true,det_neg_pivot,h0,neg_zero]
    exact (ne_of_gt hRel.1) ((R.measured_positive_pivot_spec hg).1.symm.trans hd0)
  · rfl

theorem two_positive_chart_coefficients (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) (i : NonanchorId k) :
    ‖coefficientVector (R.truePositiveFactor hg) (R.selectedPivotTuple hg.1) i -
      coefficientVector (R.representativeFactor R.pivotRepresentativeFlip)
          (R.selectedPivotTuple hg.1) i‖ <
      7*R.relativeError := by
  rw [R.true_positive_coefficients_exact hg hRel,R.candidate_positive_coefficients_exact hg hRel]
  exact R.selected_pivot_coefficient_strict hg hRel i


theorem measured_pivot_gap_le_one (R : S.BaseTranscript) (hg : normalizationGate S) :
    R.pivotGap ≤ 1 := by
  let P := R.unflippedPivot hg.1
  have hs : leastLeftSingularValue P ≤ 1 := by
    calc
      _ ≤ ‖WithLp.toLp 2 (fun j => P j 0)‖ := singular_le_first_column P
      _ = ‖WithLp.toLp 2 (imag (R.normalizedCandidate (R.selectedPivotTuple hg.1 0)))‖ := rfl
      _ ≤ 1 := unit_imag_norm_le_one _ ((R.normalized_family_error hg).1 _)
  have hs0 := leastLeftSingularValue_nonneg P
  have hb := observed_gainBudget_nonneg S
  rw [pivotGap,R.unflipped_pivot_scale hg]
  change leastLeftSingularValue P^2-3*gainBudget S ≤ 1
  nlinarith

theorem measured_budget_le_relative (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) : gainBudget S ≤ R.relativeError := by
  unfold relativeError
  apply (le_div_iff₀ hRel.2.1).mpr
  exact (mul_le_mul_of_nonneg_left (R.measured_pivot_gap_le_one hg)
    (observed_gainBudget_nonneg S)).trans_eq (mul_one _)

end NativeMenu.BaseTranscript
end C110.SingleStrength

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
namespace C110.SingleStrength
open AbphLean.GRR01.QuaternionMirror (RQuat imag det3 dot mirror normSq normSq_mirror)
open GRR01.RelativePivotCoefficients GRR01.ProperReflectionFallback GRR01.MaximumVolumePivot
open GRR01.RelativeOrientedTriples

private theorem det3_search_pivot {k : ℕ} (U : NonanchorId k → RQuat) (a b c : NonanchorId k) :
    det3 (U a) (U b) (U c) = (pivot (searchVectorFactor U) ![a,b,c]).det := by
  rw [Matrix.det_fin_three]
  simp [pivot,searchVectorFactor,imag,det3]
  ring

private theorem dot_mirror_both (p q : RQuat) : dot (mirror p) (mirror q) = dot p q := by
  unfold dot mirror
  ring

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

theorem observed_positive_vector_factor (R : S.BaseTranscript) :
    searchVectorFactor (searchPositiveGains R.normalizedCandidate) =
      R.representativeFactor R.pivotRepresentativeFlip := by
  rw [R.search_positive_gains_actual]
  cases h : R.pivotRepresentativeFlip
  · rfl
  · ext a i
    fin_cases a <;> rfl

/-- The printed same-orientation determinant ratio and all triple errors
    from the actual chosen pivot and readings, with no determinant input. -/
theorem physical_positive_chart_determinants (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) :
    |(R.truePositivePivot hg).det/maximumVolume R.normalizedImagFactor-1| ≤ 12*R.relativeError ∧
    ∀ u : Fin 3 → NonanchorId k,
      |(pivot (R.truePositiveFactor hg) u).det-
        (pivot (R.representativeFactor R.pivotRepresentativeFlip) u).det| ≤
        1024*maximumVolume R.normalizedImagFactor*R.relativeError ∧
      |(pivot (R.truePositiveFactor hg) u).det| ≤ 2*maximumVolume R.normalizedImagFactor := by
  let V := R.representativeFactor R.pivotRepresentativeFlip
  let W := R.truePositiveFactor hg
  let t := R.selectedPivotTuple hg.1
  have hmax : IsMaximumVolume V t := (R.pivot_representative_exact hg).1
  have hd : (pivot V t).det
      = maximumVolume R.normalizedImagFactor := (R.measured_positive_pivot_spec hg).1
  have hs : leastLeftSingularValue (pivot V t) = R.empiricalFallbackScale :=
    (R.measured_pivot_scale hg).symm
  have hG : ‖pivotGram (pivot W t)-pivotGram (pivot V t)‖ ≤ 3*gainBudget S := by
    change ‖pivotGram (R.truePositivePivot hg)-pivotGram (R.measuredPositivePivot hg.1)‖ ≤ _
    rw [R.true_positive_pivot_gram_exact hg]
    exact R.selected_pivot_gram_error hg
  have hgap : 0 < leastLeftSingularValue (pivot V t)^2-3*gainBudget S := by
    rw [hs]
    exact hRel.2.1
  have hgate : gainBudget S/(leastLeftSingularValue (pivot V t)^2-3*gainBudget S) ≤ 1/2048 := by
    rw [hs]
    exact hRel.2.2
  have hcoeff (i : NonanchorId k) : ‖coefficientVector W t i-coefficientVector V t i‖ ≤
      7*(gainBudget S/(leastLeftSingularValue (pivot V t)^2-3*gainBudget S)) := by
    rw [hs]
    exact (R.two_positive_chart_coefficients hg hRel i).le
  have hdp : 0 < (pivot V t).det := hd.symm ▸ hRel.1
  have hh := fixed_positive_pivot_triples V W t (gainBudget S) (observed_gainBudget_nonneg S)
    hmax hdp (R.true_positive_pivot_is_strict hg hRel) hG hgap hgate hcoeff
  have he : R.relativeError
      = gainBudget S/(leastLeftSingularValue (pivot V t)^2-3*gainBudget S) := by
    unfold relativeError pivotGap
    rw [hs]
  refine ⟨?_,?_⟩
  · change |(pivot W t).det/maximumVolume R.normalizedImagFactor-1| ≤ 12*R.relativeError
    rw [← hd,he]
    exact hh.1
  · intro u
    change |(pivot W u).det-(pivot V u).det|
        ≤ 1024*maximumVolume R.normalizedImagFactor*R.relativeError ∧
      |(pivot W u).det| ≤ 2*maximumVolume R.normalizedImagFactor
    rw [← hd,he]
    exact hh.2 u

/-- The exact positive same-pivot candidate and true anchored quaternion
    families, in the parity polynomial's determinant notation. -/
theorem physical_positive_chart_triple_certificate (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) (a b c : NonanchorId k) :
    let U := R.sourceChartGains hg
    let C := searchPositiveGains R.normalizedCandidate
    |det3 (U a) (U b) (U c)-det3 (C a) (C b) (C c)| ≤
      1024*maximumVolume R.normalizedImagFactor*R.relativeError ∧
    |det3 (U a) (U b) (U c)| ≤ 2*maximumVolume R.normalizedImagFactor := by
  dsimp only
  rw [det3_search_pivot,det3_search_pivot,R.observed_positive_vector_factor]
  exact (R.physical_positive_chart_determinants hg hRel).2 ![a,b,c]

theorem positive_chart_units (R : S.BaseTranscript) (hg : normalizationGate S) :
    (∀ a, normSq (R.sourceChartGains hg a) = 1) ∧
    ∀ a, normSq (searchPositiveGains R.normalizedCandidate a) = 1 := by
  constructor
  · intro a
    unfold sourceChartGains
    split_ifs <;> simpa only [normSq_mirror] using S.anchorCoordinates_unit a
  · intro a
    unfold searchPositiveGains
    split_ifs <;> simpa only [normSq_mirror] using (R.normalized_family_error hg).1 a

theorem positive_chart_primitive_budget (R : S.BaseTranscript) (hg : normalizationGate S) :
    (∀ a, |(R.sourceChartGains hg a).s-(searchPositiveGains R.normalizedCandidate a).s|
        ≤ gainBudget S) ∧
    ∀ a b, |AbphLean.GRR01.QuaternionMirror.dot (R.sourceChartGains hg a) (R.sourceChartGains hg b)-
      AbphLean.GRR01.QuaternionMirror.dot (searchPositiveGains R.normalizedCandidate a)
          (searchPositiveGains R.normalizedCandidate b)| ≤
        gainBudget S := by
  constructor
  · intro a
    have hs : (R.sourceChartGains hg a).s = (S.anchorCoordinates a).s := by
      unfold sourceChartGains
      split_ifs <;> rfl
    have hc : (searchPositiveGains R.normalizedCandidate a).s = (R.normalizedCandidate a).s := by
      unfold searchPositiveGains
      split_ifs <;> rfl
    rw [hs,hc]
    simpa only [abs_sub_comm] using (R.normalized_family_error hg).2.1 a
  · intro a b
    have he : |AbphLean.GRR01.QuaternionMirror.dot (S.anchorCoordinates a) (S.anchorCoordinates b) -
        AbphLean.GRR01.QuaternionMirror.dot (R.normalizedCandidate a) (R.normalizedCandidate b)|
            ≤ gainBudget S := by
      simpa only [AbphLean.GRR01.QuaternionMirror.dot_eq_dotProduct,abs_sub_comm] using
        (R.normalized_family_error hg).2.2 a b
    unfold sourceChartGains searchPositiveGains
    split_ifs <;> first | exact he | simpa only [dot_mirror_both] using he

end NativeMenu.BaseTranscript
end C110.SingleStrength


/-! Literal six-factor DRE14 Eq14.15 polynomial, in chronological order.
The 76 even terms have coefficient sensitivity 306. The 44 odd determinant
terms use source Eq14.7 and have coefficient sensitivity 108. -/
noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror

/-- Ordered product of six quaternion factors. -/
def sixProduct (p : Fin 6 → RQuat) : RQuat :=
  mulQ (mulQ (mulQ (mulQ (mulQ (p 0) (p 1)) (p 2)) (p 3)) (p 4)) (p 5)

/-- An indexed mirror-even summand in the six-factor expansion. -/
def evenTerm (p : Fin 6 → RQuat) : Fin 76 → ℝ :=
  ![([(p 0).s, (p 1).s, (p 2).s, (p 3).s, (p 4).s, (p 5).s] : List ℝ).prod,
    -(([(p 2).s, (p 3).s, (p 4).s, (p 5).s, dot (p 0) (p 1)] : List ℝ).prod),
    -(([(p 1).s, (p 3).s, (p 4).s, (p 5).s, dot (p 0) (p 2)] : List ℝ).prod),
    -(([(p 1).s, (p 2).s, (p 4).s, (p 5).s, dot (p 0) (p 3)] : List ℝ).prod),
    -(([(p 1).s, (p 2).s, (p 3).s, (p 5).s, dot (p 0) (p 4)] : List ℝ).prod),
    -(([(p 1).s, (p 2).s, (p 3).s, (p 4).s, dot (p 0) (p 5)] : List ℝ).prod),
    -(([(p 0).s, (p 3).s, (p 4).s, (p 5).s, dot (p 1) (p 2)] : List ℝ).prod),
    -(([(p 0).s, (p 2).s, (p 4).s, (p 5).s, dot (p 1) (p 3)] : List ℝ).prod),
    -(([(p 0).s, (p 2).s, (p 3).s, (p 5).s, dot (p 1) (p 4)] : List ℝ).prod),
    -(([(p 0).s, (p 2).s, (p 3).s, (p 4).s, dot (p 1) (p 5)] : List ℝ).prod),
    -(([(p 0).s, (p 1).s, (p 4).s, (p 5).s, dot (p 2) (p 3)] : List ℝ).prod),
    -(([(p 0).s, (p 1).s, (p 3).s, (p 5).s, dot (p 2) (p 4)] : List ℝ).prod),
    -(([(p 0).s, (p 1).s, (p 3).s, (p 4).s, dot (p 2) (p 5)] : List ℝ).prod),
    -(([(p 0).s, (p 1).s, (p 2).s, (p 5).s, dot (p 3) (p 4)] : List ℝ).prod),
    -(([(p 0).s, (p 1).s, (p 2).s, (p 4).s, dot (p 3) (p 5)] : List ℝ).prod),
    -(([(p 0).s, (p 1).s, (p 2).s, (p 3).s, dot (p 4) (p 5)] : List ℝ).prod),
    ([(p 4).s, (p 5).s, dot (p 0) (p 1), dot (p 2) (p 3)] : List ℝ).prod,
    -(([(p 4).s, (p 5).s, dot (p 0) (p 2), dot (p 1) (p 3)] : List ℝ).prod),
    ([(p 4).s, (p 5).s, dot (p 0) (p 3), dot (p 1) (p 2)] : List ℝ).prod,
    ([(p 3).s, (p 5).s, dot (p 0) (p 1), dot (p 2) (p 4)] : List ℝ).prod,
    -(([(p 3).s, (p 5).s, dot (p 0) (p 2), dot (p 1) (p 4)] : List ℝ).prod),
    ([(p 3).s, (p 5).s, dot (p 0) (p 4), dot (p 1) (p 2)] : List ℝ).prod,
    ([(p 3).s, (p 4).s, dot (p 0) (p 1), dot (p 2) (p 5)] : List ℝ).prod,
    -(([(p 3).s, (p 4).s, dot (p 0) (p 2), dot (p 1) (p 5)] : List ℝ).prod),
    ([(p 3).s, (p 4).s, dot (p 0) (p 5), dot (p 1) (p 2)] : List ℝ).prod,
    ([(p 2).s, (p 5).s, dot (p 0) (p 1), dot (p 3) (p 4)] : List ℝ).prod,
    -(([(p 2).s, (p 5).s, dot (p 0) (p 3), dot (p 1) (p 4)] : List ℝ).prod),
    ([(p 2).s, (p 5).s, dot (p 0) (p 4), dot (p 1) (p 3)] : List ℝ).prod,
    ([(p 2).s, (p 4).s, dot (p 0) (p 1), dot (p 3) (p 5)] : List ℝ).prod,
    -(([(p 2).s, (p 4).s, dot (p 0) (p 3), dot (p 1) (p 5)] : List ℝ).prod),
    ([(p 2).s, (p 4).s, dot (p 0) (p 5), dot (p 1) (p 3)] : List ℝ).prod,
    ([(p 2).s, (p 3).s, dot (p 0) (p 1), dot (p 4) (p 5)] : List ℝ).prod,
    -(([(p 2).s, (p 3).s, dot (p 0) (p 4), dot (p 1) (p 5)] : List ℝ).prod),
    ([(p 2).s, (p 3).s, dot (p 0) (p 5), dot (p 1) (p 4)] : List ℝ).prod,
    ([(p 1).s, (p 5).s, dot (p 0) (p 2), dot (p 3) (p 4)] : List ℝ).prod,
    -(([(p 1).s, (p 5).s, dot (p 0) (p 3), dot (p 2) (p 4)] : List ℝ).prod),
    ([(p 1).s, (p 5).s, dot (p 0) (p 4), dot (p 2) (p 3)] : List ℝ).prod,
    ([(p 1).s, (p 4).s, dot (p 0) (p 2), dot (p 3) (p 5)] : List ℝ).prod,
    -(([(p 1).s, (p 4).s, dot (p 0) (p 3), dot (p 2) (p 5)] : List ℝ).prod),
    ([(p 1).s, (p 4).s, dot (p 0) (p 5), dot (p 2) (p 3)] : List ℝ).prod,
    ([(p 1).s, (p 3).s, dot (p 0) (p 2), dot (p 4) (p 5)] : List ℝ).prod,
    -(([(p 1).s, (p 3).s, dot (p 0) (p 4), dot (p 2) (p 5)] : List ℝ).prod),
    ([(p 1).s, (p 3).s, dot (p 0) (p 5), dot (p 2) (p 4)] : List ℝ).prod,
    ([(p 1).s, (p 2).s, dot (p 0) (p 3), dot (p 4) (p 5)] : List ℝ).prod,
    -(([(p 1).s, (p 2).s, dot (p 0) (p 4), dot (p 3) (p 5)] : List ℝ).prod),
    ([(p 1).s, (p 2).s, dot (p 0) (p 5), dot (p 3) (p 4)] : List ℝ).prod,
    ([(p 0).s, (p 5).s, dot (p 1) (p 2), dot (p 3) (p 4)] : List ℝ).prod,
    -(([(p 0).s, (p 5).s, dot (p 1) (p 3), dot (p 2) (p 4)] : List ℝ).prod),
    ([(p 0).s, (p 5).s, dot (p 1) (p 4), dot (p 2) (p 3)] : List ℝ).prod,
    ([(p 0).s, (p 4).s, dot (p 1) (p 2), dot (p 3) (p 5)] : List ℝ).prod,
    -(([(p 0).s, (p 4).s, dot (p 1) (p 3), dot (p 2) (p 5)] : List ℝ).prod),
    ([(p 0).s, (p 4).s, dot (p 1) (p 5), dot (p 2) (p 3)] : List ℝ).prod,
    ([(p 0).s, (p 3).s, dot (p 1) (p 2), dot (p 4) (p 5)] : List ℝ).prod,
    -(([(p 0).s, (p 3).s, dot (p 1) (p 4), dot (p 2) (p 5)] : List ℝ).prod),
    ([(p 0).s, (p 3).s, dot (p 1) (p 5), dot (p 2) (p 4)] : List ℝ).prod,
    ([(p 0).s, (p 2).s, dot (p 1) (p 3), dot (p 4) (p 5)] : List ℝ).prod,
    -(([(p 0).s, (p 2).s, dot (p 1) (p 4), dot (p 3) (p 5)] : List ℝ).prod),
    ([(p 0).s, (p 2).s, dot (p 1) (p 5), dot (p 3) (p 4)] : List ℝ).prod,
    ([(p 0).s, (p 1).s, dot (p 2) (p 3), dot (p 4) (p 5)] : List ℝ).prod,
    -(([(p 0).s, (p 1).s, dot (p 2) (p 4), dot (p 3) (p 5)] : List ℝ).prod),
    ([(p 0).s, (p 1).s, dot (p 2) (p 5), dot (p 3) (p 4)] : List ℝ).prod,
    -(([dot (p 0) (p 1), dot (p 2) (p 3), dot (p 4) (p 5)] : List ℝ).prod),
    ([dot (p 0) (p 1), dot (p 2) (p 4), dot (p 3) (p 5)] : List ℝ).prod,
    -(([dot (p 0) (p 1), dot (p 2) (p 5), dot (p 3) (p 4)] : List ℝ).prod),
    ([dot (p 0) (p 2), dot (p 1) (p 3), dot (p 4) (p 5)] : List ℝ).prod,
    -(([dot (p 0) (p 2), dot (p 1) (p 4), dot (p 3) (p 5)] : List ℝ).prod),
    ([dot (p 0) (p 2), dot (p 1) (p 5), dot (p 3) (p 4)] : List ℝ).prod,
    -(([dot (p 0) (p 3), dot (p 1) (p 2), dot (p 4) (p 5)] : List ℝ).prod),
    ([dot (p 0) (p 3), dot (p 1) (p 4), dot (p 2) (p 5)] : List ℝ).prod,
    -(([dot (p 0) (p 3), dot (p 1) (p 5), dot (p 2) (p 4)] : List ℝ).prod),
    ([dot (p 0) (p 4), dot (p 1) (p 2), dot (p 3) (p 5)] : List ℝ).prod,
    -(([dot (p 0) (p 4), dot (p 1) (p 3), dot (p 2) (p 5)] : List ℝ).prod),
    ([dot (p 0) (p 4), dot (p 1) (p 5), dot (p 2) (p 3)] : List ℝ).prod,
    -(([dot (p 0) (p 5), dot (p 1) (p 2), dot (p 3) (p 4)] : List ℝ).prod),
    ([dot (p 0) (p 5), dot (p 1) (p 3), dot (p 2) (p 4)] : List ℝ).prod,
    -(([dot (p 0) (p 5), dot (p 1) (p 4), dot (p 2) (p 3)] : List ℝ).prod)]

/-- An indexed mirror-odd summand in the six-factor expansion. -/
def oddTerm (p : Fin 6 → RQuat) : Fin 44 → ℝ :=
  ![(det3 (p 0) (p 1) (p 2)) * ([(p 3).s, (p 4).s, (p 5).s] : List ℝ).prod,
    (det3 (p 0) (p 1) (p 3)) * ([(p 2).s, (p 4).s, (p 5).s] : List ℝ).prod,
    (det3 (p 0) (p 1) (p 4)) * ([(p 2).s, (p 3).s, (p 5).s] : List ℝ).prod,
    (det3 (p 0) (p 1) (p 5)) * ([(p 2).s, (p 3).s, (p 4).s] : List ℝ).prod,
    (det3 (p 0) (p 2) (p 3)) * ([(p 1).s, (p 4).s, (p 5).s] : List ℝ).prod,
    (det3 (p 0) (p 2) (p 4)) * ([(p 1).s, (p 3).s, (p 5).s] : List ℝ).prod,
    (det3 (p 0) (p 2) (p 5)) * ([(p 1).s, (p 3).s, (p 4).s] : List ℝ).prod,
    (det3 (p 0) (p 3) (p 4)) * ([(p 1).s, (p 2).s, (p 5).s] : List ℝ).prod,
    (det3 (p 0) (p 3) (p 5)) * ([(p 1).s, (p 2).s, (p 4).s] : List ℝ).prod,
    (det3 (p 0) (p 4) (p 5)) * ([(p 1).s, (p 2).s, (p 3).s] : List ℝ).prod,
    (det3 (p 1) (p 2) (p 3)) * ([(p 0).s, (p 4).s, (p 5).s] : List ℝ).prod,
    (det3 (p 1) (p 2) (p 4)) * ([(p 0).s, (p 3).s, (p 5).s] : List ℝ).prod,
    (det3 (p 1) (p 2) (p 5)) * ([(p 0).s, (p 3).s, (p 4).s] : List ℝ).prod,
    (det3 (p 1) (p 3) (p 4)) * ([(p 0).s, (p 2).s, (p 5).s] : List ℝ).prod,
    (det3 (p 1) (p 3) (p 5)) * ([(p 0).s, (p 2).s, (p 4).s] : List ℝ).prod,
    (det3 (p 1) (p 4) (p 5)) * ([(p 0).s, (p 2).s, (p 3).s] : List ℝ).prod,
    (det3 (p 2) (p 3) (p 4)) * ([(p 0).s, (p 1).s, (p 5).s] : List ℝ).prod,
    (det3 (p 2) (p 3) (p 5)) * ([(p 0).s, (p 1).s, (p 4).s] : List ℝ).prod,
    (det3 (p 2) (p 4) (p 5)) * ([(p 0).s, (p 1).s, (p 3).s] : List ℝ).prod,
    (det3 (p 3) (p 4) (p 5)) * ([(p 0).s, (p 1).s, (p 2).s] : List ℝ).prod,
    -((det3 (p 0) (p 1) (p 2)) * ([(p 5).s, dot (p 3) (p 4)] : List ℝ).prod),
    -((det3 (p 2) (p 3) (p 4)) * ([(p 5).s, dot (p 0) (p 1)] : List ℝ).prod),
    (det3 (p 1) (p 3) (p 4)) * ([(p 5).s, dot (p 0) (p 2)] : List ℝ).prod,
    -((det3 (p 0) (p 3) (p 4)) * ([(p 5).s, dot (p 1) (p 2)] : List ℝ).prod),
    -((det3 (p 0) (p 1) (p 2)) * ([(p 4).s, dot (p 3) (p 5)] : List ℝ).prod),
    -((det3 (p 2) (p 3) (p 5)) * ([(p 4).s, dot (p 0) (p 1)] : List ℝ).prod),
    (det3 (p 1) (p 3) (p 5)) * ([(p 4).s, dot (p 0) (p 2)] : List ℝ).prod,
    -((det3 (p 0) (p 3) (p 5)) * ([(p 4).s, dot (p 1) (p 2)] : List ℝ).prod),
    -((det3 (p 0) (p 1) (p 2)) * ([(p 3).s, dot (p 4) (p 5)] : List ℝ).prod),
    -((det3 (p 2) (p 4) (p 5)) * ([(p 3).s, dot (p 0) (p 1)] : List ℝ).prod),
    (det3 (p 1) (p 4) (p 5)) * ([(p 3).s, dot (p 0) (p 2)] : List ℝ).prod,
    -((det3 (p 0) (p 4) (p 5)) * ([(p 3).s, dot (p 1) (p 2)] : List ℝ).prod),
    -((det3 (p 0) (p 1) (p 3)) * ([(p 2).s, dot (p 4) (p 5)] : List ℝ).prod),
    -((det3 (p 3) (p 4) (p 5)) * ([(p 2).s, dot (p 0) (p 1)] : List ℝ).prod),
    (det3 (p 1) (p 4) (p 5)) * ([(p 2).s, dot (p 0) (p 3)] : List ℝ).prod,
    -((det3 (p 0) (p 4) (p 5)) * ([(p 2).s, dot (p 1) (p 3)] : List ℝ).prod),
    -((det3 (p 0) (p 2) (p 3)) * ([(p 1).s, dot (p 4) (p 5)] : List ℝ).prod),
    -((det3 (p 3) (p 4) (p 5)) * ([(p 1).s, dot (p 0) (p 2)] : List ℝ).prod),
    (det3 (p 2) (p 4) (p 5)) * ([(p 1).s, dot (p 0) (p 3)] : List ℝ).prod,
    -((det3 (p 0) (p 4) (p 5)) * ([(p 1).s, dot (p 2) (p 3)] : List ℝ).prod),
    -((det3 (p 1) (p 2) (p 3)) * ([(p 0).s, dot (p 4) (p 5)] : List ℝ).prod),
    -((det3 (p 3) (p 4) (p 5)) * ([(p 0).s, dot (p 1) (p 2)] : List ℝ).prod),
    (det3 (p 2) (p 4) (p 5)) * ([(p 0).s, dot (p 1) (p 3)] : List ℝ).prod,
    -((det3 (p 1) (p 4) (p 5)) * ([(p 0).s, dot (p 2) (p 3)] : List ℝ).prod)]

/-- Sum of the 76 mirror-even terms of the six-factor scalar expansion. -/
def even6 (p : Fin 6 → RQuat) : ℝ := ∑ i, evenTerm p i
/-- Sum of the 44 mirror-odd terms of the six-factor scalar expansion. -/
def odd6 (p : Fin 6 → RQuat) : ℝ := ∑ i, oddTerm p i

theorem six_scalar_polynomial (p : Fin 6 → RQuat) :
    (sixProduct p).s = even6 p + odd6 p := by
  simp only [sixProduct, even6, odd6, evenTerm, oddTerm, Fin.sum_univ_succ,
    Matrix.cons_val_zero, Matrix.cons_val_succ,
    List.prod_cons, List.prod_nil, mul_one, mulQ, dot, det3]
  ring

@[simp] theorem mirror_scalar (p : RQuat) : (mirror p).s = p.s := rfl
@[local simp] theorem dot_mirror_pair (p q : RQuat) : dot (mirror p) (mirror q) = dot p q := by
  simp [dot, mirror]
@[local simp] theorem det3_mirror_triple (p q r : RQuat) :
    det3 (mirror p) (mirror q) (mirror r) = -det3 p q r := by
  simp only [det3, mirror]
  ring

theorem evenTerm_mirror (p : Fin 6 → RQuat) (i : Fin 76) :
    evenTerm (fun j => mirror (p j)) i = evenTerm p i := by
  fin_cases i <;> simp [evenTerm, -dot_eq_dotProduct]

theorem oddTerm_mirror (p : Fin 6 → RQuat) (i : Fin 44) :
    oddTerm (fun j => mirror (p j)) i = -oddTerm p i := by
  fin_cases i <;> simp [oddTerm, -dot_eq_dotProduct]

theorem six_even_identity (p : Fin 6 → RQuat) :
    ((sixProduct p).s + (sixProduct (fun i => mirror (p i))).s) / 2 = even6 p := by
  rw [six_scalar_polynomial, six_scalar_polynomial]
  have he : even6 (fun i => mirror (p i)) = even6 p := by
    unfold even6
    apply Finset.sum_congr rfl
    intro i hi
    exact evenTerm_mirror p i
  have ho : odd6 (fun i => mirror (p i)) = -odd6 p := by
    unfold odd6
    simp only [oddTerm_mirror, Finset.sum_neg_distrib]
  rw [he, ho]
  ring

theorem six_odd_identity (p : Fin 6 → RQuat) :
    (sixProduct p).s - (sixProduct (fun i => mirror (p i))).s = 2*odd6 p := by
  rw [six_scalar_polynomial, six_scalar_polynomial]
  have he : even6 (fun i => mirror (p i)) = even6 p := by
    unfold even6
    apply Finset.sum_congr rfl
    intro i hi
    exact evenTerm_mirror p i
  have ho : odd6 (fun i => mirror (p i)) = -odd6 p := by
    unfold odd6
    simp only [oddTerm_mirror, Finset.sum_neg_distrib]
  rw [he, ho]
  ring

end AbphLean.GRR01.QuaternionMirror


noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror

/-- Elementary analytic bound for a product of bounded real factors. -/
lemma list_abs_prod_le_one (a : List ℝ) (ha : ∀ x ∈ a, |x| ≤ 1) : |a.prod| ≤ 1 := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, abs_mul]
    have hx := ha x (by simp)
    have hxs := ih (fun y hy => ha y (by simp [hy]))
    exact (mul_le_mul hx hxs (abs_nonneg _) (by norm_num)).trans (by norm_num)

lemma list_right_bounded (a ah : List ℝ) (b : ℝ)
    (h : List.Forall₂ (fun x y : ℝ => |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x-y| ≤ b) a ah) :
    ∀ z ∈ ah, |z| ≤ 1 := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy htail ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hxy.2.1
    · exact ih z hz

/-- No coordinate or quaternion distance is supplied here: only the primitive
scalar/dot perturbations appearing in the actual polynomial. -/
lemma list_product_error (a ah : List ℝ) (b : ℝ)
    (hb : 0 ≤ b)
    (h : List.Forall₂ (fun x y : ℝ => |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x-y| ≤ b) a ah) :
    |a.prod-ah.prod| ≤ (a.length : ℝ)*b := by
  induction h with
  | nil => simp
  | @cons x y xs ys hxy htail ih =>
    have hys : ∀ z ∈ ys, |z| ≤ 1 := list_right_bounded xs ys b htail
    have hprod := list_abs_prod_le_one ys hys
    simp only [List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc
      |x*xs.prod-y*ys.prod| = |x*(xs.prod-ys.prod)+(x-y)*ys.prod| := by congr 1; ring
      _ ≤ |x*(xs.prod-ys.prod)|+|(x-y)*ys.prod| := abs_add_le _ _
      _ = |x| *|xs.prod-ys.prod|+|x-y| *|ys.prod| := by rw [abs_mul, abs_mul]
      _ ≤ 1*((xs.length : ℝ)*b)+b*1 := by
        exact add_le_add
          (mul_le_mul hxy.1 ih (abs_nonneg _) (by norm_num))
          (mul_le_mul hxy.2.2 hprod (abs_nonneg _) hb)
      _ = ((xs.length : ℝ)+1)*b := by ring

lemma determinant_product_error (D Dh : ℝ) (a ah : List ℝ) (b R T : ℝ)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (h : List.Forall₂ (fun x y : ℝ => |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x-y| ≤ b) a ah)
    (hD : |D-Dh| ≤ R) (hmag : |D| ≤ T) :
    |D*a.prod-Dh*ah.prod| ≤ R+(a.length : ℝ)*b*T := by
  have hah : ∀ z ∈ ah, |z| ≤ 1 := list_right_bounded a ah b h
  have hprod := list_abs_prod_le_one ah hah
  have herr := list_product_error a ah b hb h
  calc
    |D*a.prod-Dh*ah.prod| = |D*(a.prod-ah.prod)+(D-Dh)*ah.prod| := by congr 1; ring
    _ ≤ |D*(a.prod-ah.prod)|+|(D-Dh)*ah.prod| := abs_add_le _ _
    _ = |D| *|a.prod-ah.prod|+|D-Dh| *|ah.prod| := by rw [abs_mul, abs_mul]
    _ ≤ T*((a.length : ℝ)*b)+R*1 := by
      exact add_le_add
        (mul_le_mul hmag herr (abs_nonneg _) hT)
        (mul_le_mul hD hprod (abs_nonneg _) hR)
    _ = R+(a.length : ℝ)*b*T := by ring


/-- Coefficient weight used for bounding an even term of the expansion. -/
def evenWeight : Fin 76 → ℝ :=
  ![6,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    5,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    4,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3]
/-- Coefficient weight used for bounding an odd term of the expansion. -/
def oddWeight : Fin 44 → ℝ :=
  ![3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    3,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2,
    2]

/-- Scalar and inner-product factors appearing in a mirror-even monomial. -/
private inductive EvenSensitivityFactor where
  | scalar : Fin 6 → EvenSensitivityFactor
  | inner : Fin 6 → Fin 6 → EvenSensitivityFactor

private def evenSensitivityValue (p : Fin 6 → RQuat) : EvenSensitivityFactor → ℝ
  | .scalar i => (p i).s
  | .inner i j => dot (p i) (p j)

/-- A monomial's sensitivity is bounded by its number of scalar and inner-product factors. -/
private lemma evenSensitivityFactors_bound (p ph : Fin 6 → RQuat) (b : ℝ)
    (hb : 0 ≤ b) (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hpd : ∀ i j, |dot (p i) (p j)| ≤ 1) (hhd : ∀ i j, |dot (ph i) (ph j)| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b)
    (fs : List EvenSensitivityFactor) :
    |(fs.map (evenSensitivityValue p)).prod - (fs.map (evenSensitivityValue ph)).prod| ≤
      (fs.length : ℝ) * b := by
  have hz :
      List.Forall₂ (fun x y : ℝ => |x| ≤ 1 ∧ |y| ≤ 1 ∧ |x - y| ≤ b)
        (fs.map (evenSensitivityValue p)) (fs.map (evenSensitivityValue ph)) := by
    induction fs with
    | nil => exact .nil
    | cons f fs ih =>
      apply List.Forall₂.cons _ ih
      cases f with
      | scalar i => exact ⟨hps i, hhs i, hs i⟩
      | inner i j => exact ⟨hpd i j, hhd i j, hd i j⟩
  simpa only [List.length_map] using
    list_product_error (fs.map (evenSensitivityValue p))
      (fs.map (evenSensitivityValue ph)) b hb hz

lemma evenTerm_error (p ph : Fin 6 → RQuat) (b : ℝ) (hb : 0 ≤ b)
    (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hpd : ∀ i j, |dot (p i) (p j)| ≤ 1) (hhd : ∀ i j, |dot (ph i) (ph j)| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b)
    (i : Fin 76) : |evenTerm p i-evenTerm ph i| ≤ evenWeight i*b := by
  have factors := evenSensitivityFactors_bound p ph b hb hps hhs hpd hhd hs hd
  have negFactors (fs : List EvenSensitivityFactor) :
      |-((fs.map (evenSensitivityValue p)).prod) -
        -((fs.map (evenSensitivityValue ph)).prod)| ≤ (fs.length : ℝ) * b := by
    rw [neg_sub_neg, abs_sub_comm]
    exact factors fs
  fin_cases i
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 1, .scalar 2, .scalar 3, .scalar 4, .scalar 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 2, .scalar 3, .scalar 4, .scalar 5, .inner 0 1]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 3, .scalar 4, .scalar 5, .inner 0 2]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 2, .scalar 4, .scalar 5, .inner 0 3]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 2, .scalar 3, .scalar 5, .inner 0 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 2, .scalar 3, .scalar 4, .inner 0 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 3, .scalar 4, .scalar 5, .inner 1 2]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 2, .scalar 4, .scalar 5, .inner 1 3]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 2, .scalar 3, .scalar 5, .inner 1 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 2, .scalar 3, .scalar 4, .inner 1 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 1, .scalar 4, .scalar 5, .inner 2 3]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 1, .scalar 3, .scalar 5, .inner 2 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 1, .scalar 3, .scalar 4, .inner 2 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 1, .scalar 2, .scalar 5, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 1, .scalar 2, .scalar 4, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 1, .scalar 2, .scalar 3, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 4, .scalar 5, .inner 0 1, .inner 2 3]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 4, .scalar 5, .inner 0 2, .inner 1 3]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 4, .scalar 5, .inner 0 3, .inner 1 2]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 3, .scalar 5, .inner 0 1, .inner 2 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 3, .scalar 5, .inner 0 2, .inner 1 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 3, .scalar 5, .inner 0 4, .inner 1 2]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 3, .scalar 4, .inner 0 1, .inner 2 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 3, .scalar 4, .inner 0 2, .inner 1 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 3, .scalar 4, .inner 0 5, .inner 1 2]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 2, .scalar 5, .inner 0 1, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 2, .scalar 5, .inner 0 3, .inner 1 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 2, .scalar 5, .inner 0 4, .inner 1 3]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 2, .scalar 4, .inner 0 1, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 2, .scalar 4, .inner 0 3, .inner 1 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 2, .scalar 4, .inner 0 5, .inner 1 3]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 2, .scalar 3, .inner 0 1, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 2, .scalar 3, .inner 0 4, .inner 1 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 2, .scalar 3, .inner 0 5, .inner 1 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 5, .inner 0 2, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 5, .inner 0 3, .inner 2 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 5, .inner 0 4, .inner 2 3]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 4, .inner 0 2, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 4, .inner 0 3, .inner 2 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 4, .inner 0 5, .inner 2 3]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 3, .inner 0 2, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 3, .inner 0 4, .inner 2 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 3, .inner 0 5, .inner 2 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 2, .inner 0 3, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 1, .scalar 2, .inner 0 4, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 1, .scalar 2, .inner 0 5, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 5, .inner 1 2, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 5, .inner 1 3, .inner 2 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 5, .inner 1 4, .inner 2 3]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 4, .inner 1 2, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 4, .inner 1 3, .inner 2 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 4, .inner 1 5, .inner 2 3]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 3, .inner 1 2, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 3, .inner 1 4, .inner 2 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 3, .inner 1 5, .inner 2 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 2, .inner 1 3, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 2, .inner 1 4, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 2, .inner 1 5, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 1, .inner 2 3, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.scalar 0, .scalar 1, .inner 2 4, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.scalar 0, .scalar 1, .inner 2 5, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.inner 0 1, .inner 2 3, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact factors [.inner 0 1, .inner 2 4, .inner 3 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.inner 0 1, .inner 2 5, .inner 3 4]
  · simp only [evenTerm, evenWeight]
    exact factors [.inner 0 2, .inner 1 3, .inner 4 5]
  · simp only [evenTerm, evenWeight]
    exact negFactors [.inner 0 2, .inner 1 4, .inner 3 5]
  · change |([dot (p 0) (p 2), dot (p 1) (p 5), dot (p 3) (p 4)] : List ℝ).prod-([dot (ph 0) (ph 2),
      dot (ph 1) (ph 5), dot (ph 3) (ph 4)] : List ℝ).prod| ≤ 3*b
    exact factors [.inner 0 2, .inner 1 5, .inner 3 4]
  · change |evenTerm p 67 - evenTerm ph 67| ≤ evenWeight 67 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact negFactors [.inner 0 3, .inner 1 2, .inner 4 5]
  · change |evenTerm p 68 - evenTerm ph 68| ≤ evenWeight 68 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact factors [.inner 0 3, .inner 1 4, .inner 2 5]
  · change |evenTerm p 69 - evenTerm ph 69| ≤ evenWeight 69 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact negFactors [.inner 0 3, .inner 1 5, .inner 2 4]
  · change |evenTerm p 70 - evenTerm ph 70| ≤ evenWeight 70 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact factors [.inner 0 4, .inner 1 2, .inner 3 5]
  · change |evenTerm p 71 - evenTerm ph 71| ≤ evenWeight 71 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact negFactors [.inner 0 4, .inner 1 3, .inner 2 5]
  · change |evenTerm p 72 - evenTerm ph 72| ≤ evenWeight 72 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact factors [.inner 0 4, .inner 1 5, .inner 2 3]
  · change |evenTerm p 73 - evenTerm ph 73| ≤ evenWeight 73 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact negFactors [.inner 0 5, .inner 1 2, .inner 3 4]
  · change |evenTerm p 74 - evenTerm ph 74| ≤ evenWeight 74 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact factors [.inner 0 5, .inner 1 3, .inner 2 4]
  · change |evenTerm p 75 - evenTerm ph 75| ≤ evenWeight 75 * b
    simp only [evenTerm, evenWeight, Matrix.cons_val]
    exact negFactors [.inner 0 5, .inner 1 4, .inner 2 3]

/-- Error of a determinant times three scalar entries, uniformly in their indices. -/
private lemma oddDetThreeScalarsError (p ph : Fin 6 → RQuat) (b R T : ℝ)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hdet : ∀ i j k, |det3 (p i) (p j) (p k) - det3 (ph i) (ph j) (ph k)| ≤ R)
    (hmag : ∀ i j k, |det3 (p i) (p j) (p k)| ≤ T)
    (i j k a c d : Fin 6) :
    |det3 (p i) (p j) (p k) * ([(p a).s, (p c).s, (p d).s] : List ℝ).prod -
      det3 (ph i) (ph j) (ph k) * ([(ph a).s, (ph c).s, (ph d).s] : List ℝ).prod| ≤
      R + 3 * b * T := by
  exact determinant_product_error _ _ [(p a).s, (p c).s, (p d).s]
    [(ph a).s, (ph c).s, (ph d).s] b R T hb hR hT
    (List.Forall₂.cons ⟨hps a, hhs a, hs a⟩
      (List.Forall₂.cons ⟨hps c, hhs c, hs c⟩
        (List.Forall₂.cons ⟨hps d, hhs d, hs d⟩ List.Forall₂.nil))) (hdet i j k) (hmag i j k)

/-- Error of a determinant times a scalar entry and a dot product. -/
private lemma oddDetScalarDotError (p ph : Fin 6 → RQuat) (b R T : ℝ)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hpd : ∀ i j, |dot (p i) (p j)| ≤ 1) (hhd : ∀ i j, |dot (ph i) (ph j)| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b)
    (hdet : ∀ i j k, |det3 (p i) (p j) (p k) - det3 (ph i) (ph j) (ph k)| ≤ R)
    (hmag : ∀ i j k, |det3 (p i) (p j) (p k)| ≤ T)
    (i j k a c d : Fin 6) :
    |det3 (p i) (p j) (p k) * ([(p a).s, dot (p c) (p d)] : List ℝ).prod -
      det3 (ph i) (ph j) (ph k) * ([(ph a).s, dot (ph c) (ph d)] : List ℝ).prod| ≤
      R + 2 * b * T := by
  exact determinant_product_error _ _ [(p a).s, dot (p c) (p d)]
    [(ph a).s, dot (ph c) (ph d)] b R T hb hR hT
    (List.Forall₂.cons ⟨hps a, hhs a, hs a⟩
      (List.Forall₂.cons ⟨hpd c d, hhd c d, hd c d⟩ List.Forall₂.nil)) (hdet i j k) (hmag i j k)

/-- The two negative determinant products have the same error bound as the positive ones. -/
private lemma oddNegPairError {x y z : ℝ} (h : |x - y| ≤ z) : |-x - -y| ≤ z := by
  rw [neg_sub_neg, abs_sub_comm]
  exact h

lemma oddTerm_error (p ph : Fin 6 → RQuat) (b R T : ℝ)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hpd : ∀ i j, |dot (p i) (p j)| ≤ 1) (hhd : ∀ i j, |dot (ph i) (ph j)| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b)
    (hdet : ∀ i j k, |det3 (p i) (p j) (p k) - det3 (ph i) (ph j) (ph k)| ≤ R)
    (hmag : ∀ i j k, |det3 (p i) (p j) (p k)| ≤ T)
    (i : Fin 44) : |oddTerm p i-oddTerm ph i| ≤ R+oddWeight i*b*T := by
  have hthree := oddDetThreeScalarsError p ph b R T hb hR hT hps hhs hs hdet hmag
  have hmixed := oddDetScalarDotError p ph b R T hb hR hT hps hhs hpd hhd hs hd hdet hmag
  fin_cases i
  · exact hthree 0 1 2 3 4 5
  · exact hthree 0 1 3 2 4 5
  · exact hthree 0 1 4 2 3 5
  · exact hthree 0 1 5 2 3 4
  · exact hthree 0 2 3 1 4 5
  · exact hthree 0 2 4 1 3 5
  · exact hthree 0 2 5 1 3 4
  · exact hthree 0 3 4 1 2 5
  · exact hthree 0 3 5 1 2 4
  · exact hthree 0 4 5 1 2 3
  · exact hthree 1 2 3 0 4 5
  · exact hthree 1 2 4 0 3 5
  · exact hthree 1 2 5 0 3 4
  · exact hthree 1 3 4 0 2 5
  · exact hthree 1 3 5 0 2 4
  · exact hthree 1 4 5 0 2 3
  · exact hthree 2 3 4 0 1 5
  · exact hthree 2 3 5 0 1 4
  · exact hthree 2 4 5 0 1 3
  · exact hthree 3 4 5 0 1 2
  · exact oddNegPairError (hmixed 0 1 2 5 3 4)
  · exact oddNegPairError (hmixed 2 3 4 5 0 1)
  · exact hmixed 1 3 4 5 0 2
  · exact oddNegPairError (hmixed 0 3 4 5 1 2)
  · exact oddNegPairError (hmixed 0 1 2 4 3 5)
  · exact oddNegPairError (hmixed 2 3 5 4 0 1)
  · exact hmixed 1 3 5 4 0 2
  · exact oddNegPairError (hmixed 0 3 5 4 1 2)
  · exact oddNegPairError (hmixed 0 1 2 3 4 5)
  · exact oddNegPairError (hmixed 2 4 5 3 0 1)
  · exact hmixed 1 4 5 3 0 2
  · exact oddNegPairError (hmixed 0 4 5 3 1 2)
  · exact oddNegPairError (hmixed 0 1 3 2 4 5)
  · exact oddNegPairError (hmixed 3 4 5 2 0 1)
  · exact hmixed 1 4 5 2 0 3
  · exact oddNegPairError (hmixed 0 4 5 2 1 3)
  · exact oddNegPairError (hmixed 0 2 3 1 4 5)
  · exact oddNegPairError (hmixed 3 4 5 1 0 2)
  · exact hmixed 2 4 5 1 0 3
  · exact oddNegPairError (hmixed 0 4 5 1 2 3)
  · exact oddNegPairError (hmixed 1 2 3 0 4 5)
  · exact oddNegPairError (hmixed 3 4 5 0 1 2)
  · exact hmixed 2 4 5 0 1 3
  · exact oddNegPairError (hmixed 1 4 5 0 2 3)

theorem six_even_sensitivity (p ph : Fin 6 → RQuat) (b : ℝ) (hb : 0 ≤ b)
    (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hpd : ∀ i j, |dot (p i) (p j)| ≤ 1) (hhd : ∀ i j, |dot (ph i) (ph j)| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b) :
    |even6 p-even6 ph| ≤ 306*b := by
  unfold even6
  rw [← Finset.sum_sub_distrib]
  calc
    |∑ i : Fin 76, (evenTerm p i-evenTerm ph i)| ≤
        ∑ i : Fin 76, |evenTerm p i-evenTerm ph i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 76, evenWeight i*b := by
      apply Finset.sum_le_sum
      intro i hi
      exact evenTerm_error p ph b hb hps hhs hpd hhd hs hd i
    _ = 306*b := by
      have hw : (∑ i : Fin 76, evenWeight i) = 306 := by
        norm_num [evenWeight, Fin.sum_univ_succ]
      rw [← Finset.sum_mul, hw]

theorem six_odd_sensitivity (p ph : Fin 6 → RQuat) (b R T : ℝ)
    (hb : 0 ≤ b) (hR : 0 ≤ R) (hT : 0 ≤ T)
    (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hpd : ∀ i j, |dot (p i) (p j)| ≤ 1) (hhd : ∀ i j, |dot (ph i) (ph j)| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b)
    (hdet : ∀ i j k, |det3 (p i) (p j) (p k) - det3 (ph i) (ph j) (ph k)| ≤ R)
    (hmag : ∀ i j k, |det3 (p i) (p j) (p k)| ≤ T) :
    |2*odd6 p-2*odd6 ph| ≤ 2*(44*R+108*b*T) := by
  have hh : |odd6 p-odd6 ph| ≤ 44*R+108*b*T := by
    unfold odd6
    rw [← Finset.sum_sub_distrib]
    calc
      |∑ i : Fin 44, (oddTerm p i-oddTerm ph i)| ≤
          ∑ i : Fin 44, |oddTerm p i-oddTerm ph i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin 44, (R+oddWeight i*b*T) := by
        apply Finset.sum_le_sum
        intro i hi
        exact oddTerm_error p ph b R T hb hR hT hps hhs hpd hhd hs hd hdet hmag i
      _ = 44*R+108*b*T := by
        have hw : (∑ i : Fin 44, oddWeight i) = 108 := by
          norm_num [oddWeight, Fin.sum_univ_succ]
        simp only [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hw]
        ring
  calc
    |2*odd6 p-2*odd6 ph| = 2*|odd6 p-odd6 ph| := by rw [← mul_sub, abs_mul]; norm_num
    _ ≤ 2*(44*R+108*b*T) := by gcongr

/-- Source constants, with b≤e explicit until derived from actual unit pivots. -/
theorem six_eq14_15 (p ph : Fin 6 → RQuat) (b d e : ℝ)
    (hb : 0 ≤ b) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hbe : b ≤ e)
    (hps : ∀ i, |(p i).s| ≤ 1) (hhs : ∀ i, |(ph i).s| ≤ 1)
    (hpd : ∀ i j, |dot (p i) (p j)| ≤ 1) (hhd : ∀ i j, |dot (ph i) (ph j)| ≤ 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b)
    (hdet : ∀ i j k, |det3 (p i) (p j) (p k) - det3 (ph i) (ph j) (ph k)| ≤ 1024 * d * e)
    (hmag : ∀ i j k, |det3 (p i) (p j) (p k)| ≤ 2 * d) :
    |((sixProduct p).s+(sixProduct (fun i => mirror (p i))).s)/2-
      ((sixProduct ph).s+(sixProduct (fun i => mirror (ph i))).s)/2| ≤ 306*b ∧
    |((sixProduct p).s-(sixProduct (fun i => mirror (p i))).s)-
      ((sixProduct ph).s-(sixProduct (fun i => mirror (ph i))).s)| ≤ 131072*d*e := by
  rw [six_even_identity, six_even_identity, six_odd_identity, six_odd_identity]
  constructor
  · exact six_even_sensitivity p ph b hb hps hhs hpd hhd hs hd
  · have h := six_odd_sensitivity p ph b (1024*d*e) (2*d) hb (by positivity)
      (by positivity) hps hhs hpd hhd hs hd hdet hmag
    have hbd : b*d ≤ e*d := mul_le_mul_of_nonneg_right hbe hd0
    have hbde : b*d*2 ≤ e*d*2 := by gcongr
    calc
      |2*odd6 p-2*odd6 ph| ≤ 2*(44*(1024*d*e)+108*b*(2*d)) := h
      _ ≤ 131072*d*e := by nlinarith [mul_nonneg hd0 he0]


/-- Scalar/dot primitive magnitudes follow from actual unit coordinates. -/
theorem dot_abs_le_one_unit (p q : RQuat) (hp : normSq p = 1) (hq : normSq q = 1) :
    |dot p q| ≤ 1 := by
  have hpn : 0 ≤ p.x^2+p.y^2+p.z^2 := by positivity
  have hqn : 0 ≤ q.x^2+q.y^2+q.z^2 := by positivity
  have hple : p.x^2+p.y^2+p.z^2 ≤ 1 := by
    simp only [normSq] at hp
    nlinarith [sq_nonneg p.s]
  have hqle : q.x^2+q.y^2+q.z^2 ≤ 1 := by
    simp only [normSq] at hq
    nlinarith [sq_nonneg q.s]
  have hcs : (dot p q)^2 ≤ (p.x^2+p.y^2+p.z^2)*(q.x^2+q.y^2+q.z^2) := by
    simp only [dot]
    nlinarith [sq_nonneg (p.x*q.y-p.y*q.x), sq_nonneg (p.x*q.z-p.z*q.x),
      sq_nonneg (p.y*q.z-p.z*q.y)]
  have hmul : (p.x^2+p.y^2+p.z^2)*(q.x^2+q.y^2+q.z^2) ≤ 1 :=
    (mul_le_mul hple hqle hqn (by norm_num)).trans (by norm_num)
  nlinarith [sq_abs (dot p q), abs_nonneg (dot p q)]

theorem six_unit_eq14_15 (p ph : Fin 6 → RQuat) (b d e : ℝ)
    (hb : 0 ≤ b) (hd0 : 0 ≤ d) (he0 : 0 ≤ e) (hbe : b ≤ e)
    (hp : ∀ i, normSq (p i) = 1) (hph : ∀ i, normSq (ph i) = 1)
    (hs : ∀ i, |(p i).s - (ph i).s| ≤ b)
    (hd : ∀ i j, |dot (p i) (p j) - dot (ph i) (ph j)| ≤ b)
    (hdet : ∀ i j k, |det3 (p i) (p j) (p k) - det3 (ph i) (ph j) (ph k)| ≤ 1024 * d * e)
    (hmag : ∀ i j k, |det3 (p i) (p j) (p k)| ≤ 2 * d) :
    |((sixProduct p).s+(sixProduct (fun i => mirror (p i))).s)/2-
      ((sixProduct ph).s+(sixProduct (fun i => mirror (ph i))).s)/2| ≤ 306*b ∧
    |((sixProduct p).s-(sixProduct (fun i => mirror (p i))).s)-
      ((sixProduct ph).s-(sixProduct (fun i => mirror (ph i))).s)| ≤ 131072*d*e :=
  six_eq14_15 p ph b d e hb hd0 he0 hbe
    (fun i => scalar_abs_le_one (p i) (hp i))
    (fun i => scalar_abs_le_one (ph i) (hph i))
    (fun i j => dot_abs_le_one_unit (p i) (p j) (hp i) (hp j))
    (fun i j => dot_abs_le_one_unit (ph i) (ph j) (hph i) (hph j)) hs hd hdet hmag


end AbphLean.GRR01.QuaternionMirror


noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror

/-- Matrix associated with the six ordered quaternion factors. -/
def sixMatrix (p : Fin 6 → RQuat) : Matrix (Fin 2) (Fin 2) ℂ :=
  toMatrix (p 0)*toMatrix (p 1)*toMatrix (p 2)*toMatrix (p 3)*toMatrix (p 4)*toMatrix (p 5)

theorem sixMatrix_eq (p : Fin 6 → RQuat) : sixMatrix p = toMatrix (sixProduct p) := by
  simp only [sixMatrix, sixProduct, toMatrix_mulQ]

@[simp] theorem six_halfTrace (p : Fin 6 → RQuat) :
    halfTrace (sixMatrix p) = (sixProduct p).s := by
  rw [sixMatrix_eq, halfTrace_toMatrix]

/-- Padding adds only trailing identities and retains chronological order. -/
def padSix (l : List RQuat) : Fin 6 → RQuat := fun i => l.getD i.val oneQ

theorem sixMatrix_pad (l : List RQuat) (hl : l.length ≤ 6) :
    sixMatrix (padSix l) = (l.map toMatrix).prod := by
  rcases l with _ | ⟨a,l⟩
  · simp [sixMatrix, padSix]
  rcases l with _ | ⟨b,l⟩
  · simp [sixMatrix, padSix]
  rcases l with _ | ⟨c,l⟩
  · simp [sixMatrix, padSix]
  rcases l with _ | ⟨d,l⟩
  · simp [sixMatrix, padSix, mul_assoc]
  rcases l with _ | ⟨e,l⟩
  · simp [sixMatrix, padSix, mul_assoc]
  rcases l with _ | ⟨f,l⟩
  · simp [sixMatrix, padSix, mul_assoc]
  rcases l with _ | ⟨g,l⟩
  · simp [sixMatrix, padSix, mul_assoc]
  · simp only [List.length_cons] at hl
    omega


end AbphLean.GRR01.QuaternionMirror


/-! Source-directed words contain identity anchor edges, forward upper edges,
and their quaternionic adjoints. Primitive scalar/dot/triple budgets lift to
these literal factors, including repeated labels; no word-error certificate
is supplied by this adapter. -/
noncomputable section
open Matrix
namespace AbphLean.GRR01.PhysicalWordAcquisition
open QuaternionMirror
variable {ι : Type*}

/-- One factor of a physical word: identity or a labelled quaternion with a direction. -/
inductive SignedGain (ι : Type*) where
  | identity
  | direct (i : ι)
  | reverse (i : ι)

/-- Evaluate an identity, forward, or reversed symbolic gain using the given quaternion family. -/
def SignedGain.eval (U : ι → RQuat) : SignedGain ι → RQuat
  | .identity => oneQ
  | .direct i => U i
  | .reverse i => mirror (U i)

@[local simp] lemma dot_mirror_left (p q : RQuat) : dot (mirror p) q = -dot p q := by
  simp [dot,mirror]; ring
@[local simp] lemma dot_mirror_right (p q : RQuat) : dot p (mirror q) = -dot p q := by
  simp [dot,mirror]; ring
@[simp] lemma det3_mirror_first (p q r : RQuat) : det3 (mirror p) q r = -det3 p q r := by
  simp [det3,mirror]; ring
@[simp] lemma det3_mirror_second (p q r : RQuat) : det3 p (mirror q) r = -det3 p q r := by
  simp [det3,mirror]; ring
@[simp] lemma det3_mirror_third (p q r : RQuat) : det3 p q (mirror r) = -det3 p q r := by
  simp [det3,mirror]; ring
@[simp] lemma det3_one_first (p q : RQuat) : det3 oneQ p q = 0 := by simp [det3,oneQ]
@[simp] lemma det3_one_second (p q : RQuat) : det3 p oneQ q = 0 := by simp [det3,oneQ]
@[simp] lemma det3_one_third (p q : RQuat) : det3 p q oneQ = 0 := by simp [det3,oneQ]
@[local simp] lemma dot_one_left (p : RQuat) : dot oneQ p = 0 := by simp [dot,oneQ]
@[local simp] lemma dot_one_right (p : RQuat) : dot p oneQ = 0 := by simp [dot,oneQ]

lemma SignedGain.unit (U : ι → RQuat) (hU : ∀ i, normSq (U i) = 1)
    (a : SignedGain ι) : normSq (a.eval U)=1 := by
  cases a with
  | identity => norm_num [eval,QuaternionMirror.normSq,oneQ]
  | direct i => exact hU i
  | reverse i => simpa only [eval,normSq_mirror] using hU i

lemma SignedGain.scalar_error (U C : ι → RQuat) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i, |(U i).s - (C i).s| ≤ b) (a : SignedGain ι) :
    |(a.eval U).s-(a.eval C).s| ≤ b := by
  cases a <;> simp only [eval,mirror]
  · simpa using hb
  · exact h _
  · exact h _

lemma SignedGain.dot_error (U C : ι → RQuat) (b : ℝ) (hb : 0 ≤ b)
    (h : ∀ i j, |dot (U i) (U j) - dot (C i) (C j)| ≤ b)
    (a d : SignedGain ι) : |dot (a.eval U) (d.eval U)-dot (a.eval C) (d.eval C)| ≤ b := by
  cases a <;> cases d <;> simp only [eval,dot_one_left,dot_one_right,
    dot_mirror_left,dot_mirror_right,neg_neg]
  all_goals first
    | simpa only [sub_self,abs_zero] using hb
    | exact h _ _
    | simpa only [neg_sub_neg,abs_sub_comm] using h _ _

lemma SignedGain.triple_error (U C : ι → RQuat) (R : ℝ) (hR : 0 ≤ R)
    (h : ∀ i j k, |det3 (U i) (U j) (U k) - det3 (C i) (C j) (C k)| ≤ R)
    (a d f : SignedGain ι) :
    |det3 (a.eval U) (d.eval U) (f.eval U)-det3 (a.eval C) (d.eval C) (f.eval C)| ≤ R := by
  cases a <;> cases d <;> cases f <;> simp only [eval,det3_one_first,
    det3_one_second,det3_one_third,det3_mirror_first,det3_mirror_second,
    det3_mirror_third,neg_neg]
  all_goals first
    | simpa only [sub_self,abs_zero] using hR
    | exact h _ _ _
    | simpa only [neg_sub_neg,abs_sub_comm] using h _ _ _

lemma SignedGain.triple_bound (U : ι → RQuat) (T : ℝ) (hT : 0 ≤ T)
    (h : ∀ i j k, |det3 (U i) (U j) (U k)| ≤ T)
    (a d f : SignedGain ι) : |det3 (a.eval U) (d.eval U) (f.eval U)| ≤ T := by
  cases a <;> cases d <;> cases f <;> simp only [eval,det3_one_first,
    det3_one_second,det3_one_third,det3_mirror_first,det3_mirror_second,
    det3_mirror_third,neg_neg,abs_neg]
  all_goals first
    | simpa only [abs_zero] using hT
    | exact h _ _ _


end AbphLean.GRR01.PhysicalWordAcquisition

noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexConjugate
namespace C110.SingleStrength
open AbphLean.GRR01.HolonomyReduction (QMat edgeProduct holonomy)
open AbphLean.GRR01.QuaternionMirror
open AbphLean.GRR01.PhysicalWordAcquisition (SignedGain)
open GRR01.MaximumVolumePivot

/-- Symbolic signed gain for the directed step between two physical labels. -/
def signedLabel {k : ℕ} (i j : Fin (k + 1)) : SignedGain (NonanchorId k) := by
  classical
  exact if hf : ∃ e : NonanchorId k, edgeL e=i ∧ edgeR e=j then .direct (Classical.choose hf)
    else if hr : ∃ e : NonanchorId k, edgeL e=j ∧ edgeR e=i then .reverse (Classical.choose hr)
    else .identity

theorem signedLabel_eval {k : ℕ} (U : NonanchorId k → RQuat) (i j : Fin (k + 1)) :
    (signedLabel i j).eval U = labelledGain U i j := by
  classical
  unfold signedLabel labelledGain
  split_ifs <;> rfl

private theorem SignedGain_eval_global_mirror {ι : Type*} (Sg : SignedGain ι) (U : ι → RQuat) :
    Sg.eval (fun e => mirror (U e)) = mirror (Sg.eval U) := by
  cases Sg with
  | identity => ext <;> simp [SignedGain.eval,oneQ,mirror]
  | direct _ => rfl
  | reverse _ => rfl

/-- Exact chronological finite list of directed factors at the actual slots. -/
def CandidateWord.signedFactors {k : ℕ} (w : CandidateWord k) : List (SignedGain (NonanchorId k)) :=
  List.ofFn (fun j : Fin (w.1.val+3) => signedLabel (w.2 (j.val : ZMod (w.1.val+3)))
    (w.2 ((j.val : ZMod (w.1.val+3))+1)))

/-- Signed factors padded to six positions by inserting identities. -/
def CandidateWord.paddedSignedFactors {k : ℕ} (w : CandidateWord k) (i : Fin 6) :
    SignedGain (NonanchorId k) := w.signedFactors.getD i.val .identity

private theorem candidate_edgeProduct_list (n : ℕ) (U : ZMod n → QMat) (j : ℕ) :
    edgeProduct n U j = (List.ofFn (fun i : Fin j => U (i.val : ZMod n))).prod := by
  induction j with
  | zero => simp [edgeProduct]
  | succ j ih =>
    rw [edgeProduct,ih,List.ofFn_succ_last,List.prod_append]
    simp

private theorem CandidateWord.paddedEval_exact {k : ℕ} (w : CandidateWord k)
    (U : NonanchorId k → RQuat) :
    (fun i => (w.paddedSignedFactors i).eval U) =
      padSix (w.signedFactors.map (fun a => a.eval U)) := by
  funext i
  simp only [CandidateWord.paddedSignedFactors,padSix,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases w.signedFactors[i.val]? <;> rfl

theorem CandidateWord.predicted_six_product {k : ℕ} (w : CandidateWord k)
    (U : NonanchorId k → RQuat) :
    w.predictedTrace U = (sixProduct (fun i => (w.paddedSignedFactors i).eval U)).s := by
  rw [w.paddedEval_exact U,← six_halfTrace,sixMatrix_pad]
  · unfold predictedTrace predictedTraceFromSlots wordTrace wordHolonomy holonomy
    have hList : (List.ofFn (fun i : Fin (w.1.val+3) =>
        toMatrix (labelledGain U (w.2 (i.val : ZMod (w.1.val+3)))
            (w.2 ((i.val : ZMod (w.1.val+3))+1))))) =
        (w.signedFactors.map (fun a => a.eval U)).map toMatrix := by
      unfold signedFactors
      rw [List.map_ofFn,List.map_ofFn]
      apply congrArg List.ofFn
      funext i
      simp only [Function.comp_apply,signedLabel_eval]
    simp only [candidate_edgeProduct_list,hList,halfTrace]
  · simp only [List.length_map,signedFactors,List.length_ofFn]
    have := w.1.isLt
    omega

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- The printed stability bounds hold for the actual source/candidate words,
    with no supplied parity or visibility premise. Every input primitive
    error comes from the same relative pivot of the actual physical data. -/
theorem physical_word_parity_certificate (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) (w : CandidateWord k) :
    |w.evenPart (R.sourceChartGains hg)-w.evenPart (searchPositiveGains R.normalizedCandidate)| ≤
      306*gainBudget S ∧
    |w.oddPart (R.sourceChartGains hg)-w.oddPart (searchPositiveGains R.normalizedCandidate)| ≤
      131072*maximumVolume R.normalizedImagFactor*R.relativeError := by
  let U := R.sourceChartGains hg
  let C := searchPositiveGains R.normalizedCandidate
  let b := gainBudget S
  let d := maximumVolume R.normalizedImagFactor
  let e := R.relativeError
  let P := fun i => (w.paddedSignedFactors i).eval U
  let H := fun i => (w.paddedSignedFactors i).eval C
  have hb : 0 ≤ b := observed_gainBudget_nonneg S
  have hd : 0 ≤ d := le_of_lt hRel.1
  have he : 0 ≤ e := div_nonneg hb (le_of_lt hRel.2.1)
  have hU := (R.positive_chart_units hg).1
  have hC := (R.positive_chart_units hg).2
  have hS := (R.positive_chart_primitive_budget hg).1
  have hD := (R.positive_chart_primitive_budget hg).2
  have hT (i j l : NonanchorId k) :=
    (R.physical_positive_chart_triple_certificate hg hRel i j l)
  have hcert := six_unit_eq14_15 P H b d e hb hd he (R.measured_budget_le_relative hg hRel)
    (fun i => SignedGain.unit U hU _) (fun i => SignedGain.unit C hC _)
    (fun i => SignedGain.scalar_error U C b hb hS _)
    (fun i j => SignedGain.dot_error U C b hb hD _ _)
    (fun i j l => SignedGain.triple_error U C (1024*d*e) (by positivity)
      (fun a z j => (hT a z j).1) _ _ _)
    (fun i j l => SignedGain.triple_bound U (2*d) (by positivity)
      (fun a z j => (hT a z j).2) _ _ _)
  change |w.evenPart U-w.evenPart C| ≤ 306*b ∧ |w.oddPart U-w.oddPart C| ≤ 131072*d*e
  simp only [CandidateWord.evenPart, CandidateWord.oddPart, predictedTraceMean,
    predictedTraceDifference, CandidateWord.predicted_six_product, SignedGain_eval_global_mirror]
  exact hcert

/-- No hypothesized parity certificate remains on the measured sign path.
    Visibility is a distinct claim about the maximum and fallback envelope. -/
theorem actual_certified_one_read_sign (R : S.BaseTranscript)
    (hg : normalizationGate S) (hRel : R.relativePivotGate)
    (w : CandidateWord k) (hw : w.admissible) (O : R.radii.WordRead w.2 hw)
    (hGate : selectorThreshold S.noiseBudget R.normalizedCandidate <
      |w.oddPart (searchPositiveGains R.normalizedCandidate)|) :
    orientationSign (w.evenPart (searchPositiveGains R.normalizedCandidate))
      (w.oddPart (searchPositiveGains R.normalizedCandidate)) O.estimate = R.sourcePivotFlip hg :=
  R.measured_orientation_sign_of_word_certificate hg w hw O
    (R.physical_word_parity_certificate hg hRel w).1
        (R.physical_word_parity_certificate hg hRel w).2 hGate


/-- The sign theorem applies to exactly the optional word returned by the
    raw decoder. This packages the passing branch without any extra reading. -/
theorem selected_raw_certified_one_read_sign (R : S.BaseTranscript)
    (hg : normalizationGate S) (hRel : R.relativePivotGate)
    (hSignal : selectorThreshold S.noiseBudget R.normalizedCandidate <
      (maximumCandidateWord (searchPositiveGains R.normalizedCandidate)).separation
        (searchPositiveGains R.normalizedCandidate)) :
    ∃ w : CandidateWord k, ∃ hw : w.admissible,
      rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation =
        some (w.toOrientation hw) ∧
      (∀ v : CandidateWord k, v.separation (searchPositiveGains R.normalizedCandidate) ≤
        w.separation (searchPositiveGains R.normalizedCandidate)) ∧
      ∀ O : R.radii.WordRead w.2 hw,
        orientationSign (w.evenPart (searchPositiveGains R.normalizedCandidate))
          (w.oddPart (searchPositiveGains R.normalizedCandidate)) O.estimate
              = R.sourcePivotFlip hg := by
  classical
  let C := searchPositiveGains R.normalizedCandidate
  let w := maximumCandidateWord C
  have hG := R.raw_selector_relative_gate_exact.mpr ⟨hg,hRel⟩
  have hw : w.admissible :=
    w.admissible_of_pos C ((selectorThreshold_nonneg _ S.noiseBudget_nonneg _ hG).trans_lt hSignal)
  refine ⟨w,hw,?_,maximum_candidate_word_spec C,?_⟩
  · rw [R.raw_selector_selects_candidate]
    exact candidate_selector_picks_maximum _ _ _ hG hSignal
  · intro O
    apply R.actual_certified_one_read_sign hg hRel w hw O
    change selectorThreshold S.noiseBudget R.normalizedCandidate < |w.oddPart C|
    change selectorThreshold S.noiseBudget R.normalizedCandidate < w.separation C at hSignal
    simpa only [CandidateWord.separation,ite_eq_left hw] using hSignal

end NativeMenu.BaseTranscript
end C110.SingleStrength


/-! Source DRE14 Eq14.22 / DRE15 Eq15.21: the actual observed full-Gram
minimum is used to certify positivity and the sharp positive-branch bound.
The general order argument derives its square-root estimate rather than taking
an operator Lipschitz constant as a hypothesis. -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace GRR01.PhysicalGramRepair

section SharpSqrt
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

omit [Nontrivial A] in
theorem sqrt_scalar_one (t : ℝ) (ht : 0 ≤ t) :
    CFC.sqrt (t • (1 : A)) = Real.sqrt t • (1 : A) := by
  apply CFC.sqrt_unique
  · simp only [mul_smul_comm, mul_one, smul_smul, Real.mul_self_sqrt ht]
  · exact smul_nonneg (Real.sqrt_nonneg t) zero_le_one

omit [Nontrivial A] in
theorem norm_error_order (a b : A) (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b)
    (D : ℝ) (herr : ‖a - b‖ ≤ D) :
    b - D • (1 : A) ≤ a ∧ a ≤ b + D • (1 : A) := by
  have hab : a - b ≤ D • (1 : A) := by
    have hn := IsSelfAdjoint.le_algebraMap_norm_self (a - b) (ha.sub hb)
    rw [Algebra.algebraMap_eq_smul_one] at hn
    exact hn.trans (smul_le_smul_of_nonneg_right herr zero_le_one)
  have hba : b - a ≤ D • (1 : A) := by
    have hn := IsSelfAdjoint.le_algebraMap_norm_self (b - a) (hb.sub ha)
    rw [Algebra.algebraMap_eq_smul_one] at hn
    exact hn.trans (smul_le_smul_of_nonneg_right (by simpa only [norm_sub_rev] using herr)
      zero_le_one)
  constructor
  · apply sub_le_iff_le_add.mpr
    have hh : b ≤ D • (1 : A) + a := sub_le_iff_le_add.mp hba
    simpa only [add_comm] using hh
  · exact sub_le_iff_le_add'.mp hab

theorem sqrt_sharp_of_positive_floor (a b : A)
    (ha : IsSelfAdjoint a) (hb : IsSelfAdjoint b) (ell D : ℝ)
    (hfloor : ell • (1 : A) ≤ b) (hgate : D < ell) (herr : ‖a - b‖ ≤ D) :
    ‖CFC.sqrt a - CFC.sqrt b‖ ≤ D / (Real.sqrt (ell - D) + Real.sqrt ell) := by
  have hD : 0 ≤ D := (norm_nonneg _).trans herr
  have hell : 0 ≤ ell := hD.trans hgate.le
  have hgap : 0 ≤ ell - D := sub_nonneg.mpr hgate.le
  let s := Real.sqrt ell
  let t := Real.sqrt (ell - D)
  let r := s - t
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hts : t ≤ s := Real.sqrt_le_sqrt (sub_le_self _ hD)
  have hr : 0 ≤ r := sub_nonneg.mpr hts
  have hrs : r ≤ s := sub_le_self _ ht
  have hsq : s ^ 2 = ell := Real.sq_sqrt hell
  have htq : t ^ 2 = ell - D := Real.sq_sqrt hgap
  have hrelation : 2 * r * s - r ^ 2 = D := by dsimp [r]; nlinarith
  have hden : 0 < t + s := by
    have : 0 < s := Real.sqrt_pos.mpr (hD.trans_lt hgate)
    linarith
  have hrformula : r = D / (t + s) := by
    apply (eq_div_iff (ne_of_gt hden)).mpr
    dsimp [r]
    nlinarith
  obtain ⟨hlo, hhi⟩ := norm_error_order a b ha hb D herr
  have hgapfloor : (ell - D) • (1 : A) ≤ b - D • (1 : A) := by
    simpa only [sub_smul] using sub_le_sub_right hfloor (D • (1 : A))
  have hbn : 0 ≤ b := (smul_nonneg hell zero_le_one).trans hfloor
  have hshift : 0 ≤ b - D • (1 : A) :=
    (smul_nonneg hgap zero_le_one).trans hgapfloor
  have han : 0 ≤ a := hshift.trans hlo
  have hrootfloor : s • (1 : A) ≤ CFC.sqrt b := by
    have h := CFC.monotone_sqrt hfloor
    rwa [sqrt_scalar_one ell hell] at h
  have hleft : 0 ≤ CFC.sqrt b - r • (1 : A) := by
    exact sub_nonneg.mpr ((smul_le_smul_of_nonneg_right hrs zero_le_one).trans hrootfloor)
  have hright : 0 ≤ CFC.sqrt b + r • (1 : A) :=
    add_nonneg (CFC.sqrt_nonneg b) (smul_nonneg hr zero_le_one)
  have hlexp : (CFC.sqrt b - r • (1 : A)) ^ 2 =
      b - (2 * r) • CFC.sqrt b + (r ^ 2) • (1 : A) := by
    rw [pow_two, sub_mul, mul_sub, mul_sub]
    simp only [CFC.sqrt_mul_sqrt_self b hbn, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, smul_smul, pow_two]
    module
  have hrex : (CFC.sqrt b + r • (1 : A)) ^ 2 =
      b + (2 * r) • CFC.sqrt b + (r ^ 2) • (1 : A) := by
    rw [pow_two, add_mul, mul_add, mul_add]
    simp only [CFC.sqrt_mul_sqrt_self b hbn, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, smul_smul, pow_two]
    module
  have hlowerSquare : (CFC.sqrt b - r • (1 : A)) ^ 2 ≤ b - D • (1 : A) := by
    rw [hlexp]
    calc
      b - (2 * r) • CFC.sqrt b + r ^ 2 • (1 : A) ≤
          b - (2 * r) • (s • (1 : A)) + r ^ 2 • (1 : A) :=
        add_le_add (sub_le_sub_left (smul_le_smul_of_nonneg_left hrootfloor
          (show (0 : ℝ) ≤ 2 * r by positivity)) b) le_rfl
      _ = b - D • (1 : A) := by rw [← hrelation]; module
  have hupperSquare : b + D • (1 : A) ≤ (CFC.sqrt b + r • (1 : A)) ^ 2 := by
    rw [hrex]
    calc
      b + D • (1 : A) ≤ b + (2 * r * s + r ^ 2) • (1 : A) :=
        add_le_add le_rfl (smul_le_smul_of_nonneg_right
          (show D ≤ 2 * r * s + r ^ 2 by nlinarith [sq_nonneg r]) zero_le_one)
      _ = b + (2 * r) • (s • (1 : A)) + r ^ 2 • (1 : A) := by module
      _ ≤ b + (2 * r) • CFC.sqrt b + r ^ 2 • (1 : A) :=
        add_le_add (add_le_add le_rfl (smul_le_smul_of_nonneg_left hrootfloor
          (show (0 : ℝ) ≤ 2 * r by positivity))) le_rfl
  have hrootlo : CFC.sqrt b - r • (1 : A) ≤ CFC.sqrt a := by
    have h := CFC.monotone_sqrt (hlowerSquare.trans hlo)
    rwa [CFC.sqrt_sq _ hleft] at h
  have hroothi : CFC.sqrt a ≤ CFC.sqrt b + r • (1 : A) := by
    have h := CFC.monotone_sqrt (hhi.trans hupperSquare)
    rwa [CFC.sqrt_sq _ hright] at h
  have hl : -(r • (1 : A)) ≤ CFC.sqrt a - CFC.sqrt b := by
    exact le_sub_iff_add_le.mpr (by simpa only [add_comm, sub_eq_add_neg] using hrootlo)
  have hu : CFC.sqrt a - CFC.sqrt b ≤ r • (1 : A) :=
    sub_le_iff_le_add'.mpr hroothi
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu
    ((CFC.sqrt_nonneg a).isSelfAdjoint.sub (CFC.sqrt_nonneg b).isSelfAdjoint)
  have : ‖CFC.sqrt a - CFC.sqrt b‖ ≤ r := by
    simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
      max_self, mul_one, norm_one] using hn
  simpa only [hrformula, s, t] using this
end SharpSqrt
end GRR01.PhysicalGramRepair


/-! Source DRE14 §5's sharp pivot square-root term uses the previously
verified complex sharp estimate, transferred to actual real matrices. -/
noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
namespace GRR01.RealGramSqrtHolder
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] in
lemma complexify_smul_one (t : ℝ) :
    complexify (t • (1 : Matrix n n ℝ))=t • (1 : Matrix n n ℂ) := by
  ext i j
  by_cases hij : i=j <;> simp [complexify,hij]

omit [Fintype n] in
lemma complexify_floor [Finite n] (A : Matrix n n ℝ) (ell : ℝ)
    (hfloor : ell • (1 : Matrix n n ℝ) ≤ A) :
    ell • (1 : Matrix n n ℂ) ≤ complexify A := by
  let := Fintype.ofFinite n
  have h := complexify_nonneg (A-ell • (1 : Matrix n n ℝ)) (sub_nonneg.mpr hfloor)
  rw [complexify_sub,complexify_smul_one] at h
  exact sub_nonneg.mp h

/-- Actual real positive-floor sqrt stability, with no sqrt-error premise.
Nonempty is solely the norm-one condition on the complex matrix algebra. -/
theorem real_sqrt_sharp_of_positive_floor [Nonempty n] (A B : Matrix n n ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ell D : ℝ)
    (hfloor : ell • (1 : Matrix n n ℝ) ≤ B) (hgate : D < ell)
    (herr : ‖A - B‖ ≤ D) :
    ‖CFC.sqrt A-CFC.sqrt B‖ ≤ D/(Real.sqrt (ell-D)+Real.sqrt ell) := by
  have h := GRR01.PhysicalGramRepair.sqrt_sharp_of_positive_floor
    (complexify A) (complexify B) (complexify_nonneg A hA).isSelfAdjoint
    (complexify_nonneg B hB).isSelfAdjoint ell D (complexify_floor B ell hfloor)
    hgate (by simpa only [← complexify_sub,complexify_norm] using herr)
  rw [← complexify_sqrt A hA,← complexify_sqrt B hB,← complexify_sub,
    complexify_norm] at h
  exact h

end GRR01.RealGramSqrtHolder


/-! DRE14 §5 Eq14.17's vector component in the selected positive-gap chart.
Same selected-pivot orientation is an explicit upstream outcome, not a supplied
alignment or numerical error certificate. No rank/gap floor is imposed globally. -/
noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace GRR01.ProperPolarPivotBound
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback
open GRR01.RelativePivotCoefficients GRR01.RealFactorPolar

/-- Two actual polar factors give a proper rotation whenever their input
pivots have the same nonzero determinant orientation. -/
lemma proper_polar_alignment (P Q : M3) (horient : 0 < P.det * Q.det) :
    let R := polarOrthogonal Q * (polarOrthogonal P)ᵀ
    Rᵀ * R = 1 ∧ R.det = 1 ∧ R * P = polarOrthogonal Q * polarMagnitude P := by
  dsimp only
  let OP := polarOrthogonal P
  let OQ := polarOrthogonal Q
  let HP := polarMagnitude P
  let HQ := polarMagnitude Q
  have hP : OPᵀ * OP = 1 := polarOrthogonal_orthogonal P
  have hQ : OQᵀ * OQ = 1 := polarOrthogonal_orthogonal Q
  have hPr : OP * OPᵀ = 1 := (mul_eq_one_comm).mp hP
  have hR : (OQ * OPᵀ)ᵀ * (OQ * OPᵀ) = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      OP * OQᵀ * (OQ * OPᵀ) = OP * (OQᵀ * OQ) * OPᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ, Matrix.mul_one, hPr]
  have hHP : 0 ≤ HP.det := (CFC.sqrt_nonneg (Pᵀ * P)).posSemidef.det_nonneg
  have hHQ : 0 ≤ HQ.det := (CFC.sqrt_nonneg (Qᵀ * Q)).posSemidef.det_nonneg
  have hdP : OP.det * HP.det = P.det := by
    simpa only [Matrix.det_mul] using congrArg Matrix.det (polarOrthogonal_factor P)
  have hdQ : OQ.det * HQ.det = Q.det := by
    simpa only [Matrix.det_mul] using congrArg Matrix.det (polarOrthogonal_factor Q)
  have hprod : 0 < (OQ * OPᵀ).det * (HP.det * HQ.det) := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    calc
      0 < P.det * Q.det := horient
      _ = OQ.det * OP.det * (HP.det * HQ.det) := by rw [← hdP, ← hdQ]; ring
  have hdRpos : 0 < (OQ * OPᵀ).det :=
    pos_of_mul_pos_left hprod (mul_nonneg hHP hHQ)
  have hdR : (OQ * OPᵀ).det = 1 := by
    rcases orthogonal_det_cases (OQ * OPᵀ) hR with h | h
    · exact h
    · linarith
  refine ⟨hR, hdR, ?_⟩
  change (OQ * OPᵀ) * P = OQ * HP
  calc
    _ = (OQ * OPᵀ) * (OP * HP) := congrArg (fun X => (OQ * OPᵀ) * X) (polarOrthogonal_factor P).symm
    _ = OQ * (OPᵀ * OP) * HP := by simp only [Matrix.mul_assoc]
    _ = OQ * HP := by rw [hP, Matrix.mul_one]

/-- Gram-residual coercivity controls the true square-root energy. This
avoids assuming an inverse-square-root or vector-error certificate. -/
lemma sqrt_energy_bound (Q : M3) (g K : ℝ) (hg : 0 < g) (hK : 0 ≤ K)
    (hco : ∀ x : R3, g*‖x‖^2 ≤ inner ℝ ((pivotGram Q).toEuclideanLin x) x)
    (x : R3) (hr : ‖(pivotGram Q).toEuclideanLin x‖ ≤ K) :
    ‖(polarMagnitude Q).toEuclideanLin x‖ ≤ K / Real.sqrt g := by
  have hlow := (coercivity_norm_lower (pivotGram Q) g hco x).trans hr
  have hx : ‖x‖ ≤ K/g := (le_div_iff₀ hg).mpr (by simpa [mul_comm] using hlow)
  have hi := real_inner_le_norm ((pivotGram Q).toEuclideanLin x) x
  have hs : ‖(polarMagnitude Q).toEuclideanLin x‖^2 ≤ K*(K/g) := by
    rw [equalGram_norm (polarMagnitude Q) Q (polarMagnitude_gram Q) x,
      ← gram_quadratic Q]
    exact hi.trans ((mul_le_mul_of_nonneg_right hr (norm_nonneg x)).trans
      (mul_le_mul_of_nonneg_left hx hK))
  have hsg : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have he : (K/Real.sqrt g)^2 = K*(K/g) := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hg)]
    ring
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ K/Real.sqrt g)).mp
  rwa [he]

variable {n : Type*} [Fintype n] [DecidableEq n]

omit [Fintype n] [DecidableEq n] in
/-- Exact vector estimate at the same already-selected maximum-volume
    tuple. Same orientation is an upstream condition; it is not obtained
    by re-choosing among tied maximum-volume tuples. -/
theorem fixed_tuple_proper_polar_pivot_bound
    (V W : Matrix (Fin 3) n ℝ) (t : Fin 3 → n) (b : ℝ) (hb : 0 ≤ b)
    (hmax : IsMaximumVolume V t)
    (hentry : ∀ i j, |(Wᵀ * W - Vᵀ * V) i j| ≤ b)
    (hgap : 0 < leastLeftSingularValue (pivot V t) ^ 2 - 3 * b)
    (horient : 0 < (pivot V t).det * (pivot W t).det) :
    let g := leastLeftSingularValue (pivot V t)^2 - 3*b
    ∃ R : M3, Rᵀ*R=1 ∧ R.det=1 ∧
      ∀ e, ‖R.toEuclideanLin (column V e)-column W e‖ ≤ 10*b/Real.sqrt g := by
  dsimp only
  let P := pivot V t
  let Q := pivot W t
  let g := leastLeftSingularValue P^2-3*b
  let s := leastLeftSingularValue P
  let OP := polarOrthogonal P
  let OQ := polarOrthogonal Q
  let HP := polarMagnitude P
  let HQ := polarMagnitude Q
  let R := OQ * OPᵀ
  have hg : 0 < g := hgap
  have hsg : 0 < Real.sqrt g := Real.sqrt_pos.mpr hg
  have hproper := proper_polar_alignment P Q horient
  change Rᵀ*R=1 ∧ R.det=1 ∧ R*P=OQ*HP at hproper
  have hdP : P.det ≠ 0 := by
    intro hd
    have hf := horient
    rw [hd,zero_mul] at hf
    exact (lt_irrefl _) hf
  have hdQ : Q.det ≠ 0 := by
    intro hd
    have hf := horient
    rw [hd,mul_zero] at hf
    exact (lt_irrefl _) hf
  have hbudget : ‖pivotGram Q-pivotGram P‖ ≤ 3*b :=
    pivot_gram_operator_error V W t b hb hentry
  have hco : ∀ x : R3, g*‖x‖^2 ≤ inner ℝ ((pivotGram Q).toEuclideanLin x) x :=
    true_gram_coercive P Q b hbudget
  have hposP : 0 ≤ pivotGram P := by
    exact (Matrix.posSemidef_conjTranspose_mul_self P).nonneg
  have hposQ : 0 ≤ pivotGram Q := by
    exact (Matrix.posSemidef_conjTranspose_mul_self Q).nonneg
  have hs : Real.sqrt g ≤ s := by
    have hsn : 0 ≤ s := leastLeftSingularValue_nonneg P
    have hsquare := Real.sq_sqrt (le_of_lt hg)
    dsimp [g, s] at *
    nlinarith
  have hsharp : ‖HQ-HP‖ ≤ (3*b)/(2*Real.sqrt g) := by
    have h := GRR01.RealGramSqrtHolder.real_sqrt_sharp_of_positive_floor
      (pivotGram Q) (pivotGram P) hposQ hposP (s^2) (3*b)
      (candidate_gram_floor P) (by dsimp [g, s] at hg ⊢; linarith) hbudget
    have hss : Real.sqrt (s^2)=s := Real.sqrt_sq (leastLeftSingularValue_nonneg P)
    change ‖HQ-HP‖ ≤ 3*b/(Real.sqrt (s^2-3*b)+Real.sqrt (s^2)) at h
    rw [hss] at h
    exact h.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (by change 2*Real.sqrt g ≤ Real.sqrt g+s; linarith))
  refine ⟨R, hproper.1, hproper.2.1, ?_⟩
  intro e
  let c := coefficientVector W t e
  let ch := coefficientVector V t e
  have hc : Q.toEuclideanLin c=column W e := coefficient_reconstruction W t hdQ e
  have hch : P.toEuclideanLin ch=column V e := coefficient_reconstruction V t hdP e
  have hchn : ‖ch‖≤Real.sqrt 3 := coefficients_euclidean_norm_le_sqrt_three V t hmax hdP e
  have hGc : (pivotGram Q).toEuclideanLin c=Qᵀ.toEuclideanLin (column W e) := by
    rw [pivotGram, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hc]
  have hCch : (pivotGram P).toEuclideanLin ch=Pᵀ.toEuclideanLin (column V e) := by
    rw [pivotGram, Matrix.toLpLin_mul_same, LinearMap.comp_apply, hch]
  have hres : (pivotGram Q).toEuclideanLin (c-ch)=
      crossError V W t e-(pivotGram Q-pivotGram P).toEuclideanLin ch := by
    rw [map_sub, hGc, cross_error_action, map_sub, LinearMap.sub_apply, hCch]
    change Qᵀ.toEuclideanLin (column W e)-(pivotGram Q).toEuclideanLin ch=
      Qᵀ.toEuclideanLin (column W e)-Pᵀ.toEuclideanLin (column V e)-
        ((pivotGram Q).toEuclideanLin ch-Pᵀ.toEuclideanLin (column V e))
    abel
  have hr : ‖(pivotGram Q).toEuclideanLin (c-ch)‖≤4*Real.sqrt 3*b := by
    rw [hres]
    calc
      _ ≤ ‖crossError V W t e‖+‖(pivotGram Q-pivotGram P).toEuclideanLin ch‖ := norm_sub_le _ _
      _ ≤ Real.sqrt 3*b+(3*b)*Real.sqrt 3 := add_le_add (cross_error_norm V W t e b hb hentry)
        ((matrix_action_norm _ ch).trans (mul_le_mul hbudget hchn (norm_nonneg _) (by positivity)))
      _ = 4*Real.sqrt 3*b := by ring
  have henergy : ‖HQ.toEuclideanLin (c-ch)‖≤4*Real.sqrt 3*b/Real.sqrt g :=
    sqrt_energy_bound Q g (4*Real.sqrt 3*b) hg (by positivity) hco (c-ch) hr
  have hterm : ‖(HP-HQ).toEuclideanLin ch‖≤(3*b/(2*Real.sqrt g))*Real.sqrt 3 := by
    have hs' : ‖HP-HQ‖≤3*b/(2*Real.sqrt g) := by simpa only [norm_sub_rev] using hsharp
    exact (matrix_action_norm _ ch).trans (mul_le_mul hs' hchn (norm_nonneg _) (by positivity))
  have hRv : R.toEuclideanLin (column V e)=OQ.toEuclideanLin (HP.toEuclideanLin ch) := by
    rw [← hch, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hproper.2.2,
      Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  have hW : column W e=OQ.toEuclideanLin (HQ.toEuclideanLin c) := by
    rw [← hc, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same,
      polarOrthogonal_factor Q]
  rw [hRv, hW, ← map_sub, orthogonal_norm OQ (polarOrthogonal_orthogonal Q)]
  have he : HP.toEuclideanLin ch-HQ.toEuclideanLin c=
      (HP-HQ).toEuclideanLin ch-HQ.toEuclideanLin (c-ch) := by
    rw [map_sub, LinearMap.sub_apply, map_sub]
    abel
  rw [he]
  have hconst : (11/2 : ℝ)*Real.sqrt 3 ≤ 10 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ)≤3), Real.sqrt_nonneg 3]
  calc
    _ ≤ ‖(HP-HQ).toEuclideanLin ch‖+‖HQ.toEuclideanLin (c-ch)‖ := norm_sub_le _ _
    _ ≤ (3*b/(2*Real.sqrt g))*Real.sqrt 3+4*Real.sqrt 3*b/Real.sqrt g := add_le_add hterm henergy
    _ = ((11/2 : ℝ)*Real.sqrt 3)*(b/Real.sqrt g) := by ring
    _ ≤ 10*(b/Real.sqrt g) := mul_le_mul_of_nonneg_right hconst (by positivity)
    _ = 10*b/Real.sqrt g := by ring

end GRR01.ProperPolarPivotBound

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength
open AbphLean.GRR01.HolonomyReduction (QMat)
open AbphLean.GRR01.QuaternionMirror (RQuat mirror mirror_mirror imag ofScalarVector
  ofScalarVector_s imag_ofScalarVector toMatrix toMatrix_mirror
      proper_alignment_has_common_SU2_gauge)
open GRR01.QuaternionGainDistance (gain_error_from_coordinates)
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback GRR01.RelativePivotCoefficients
open GRR01.ProperPolarPivotBound

private theorem common_gauge_mirror_norm (H : QMat) (p q : RQuat) :
    ‖H*toMatrix (mirror p)*Hᴴ-toMatrix (mirror q)‖ =
      ‖H*toMatrix p*Hᴴ-toMatrix q‖ := by
  have h :
      H*toMatrix (mirror p)*Hᴴ-toMatrix (mirror q) =
        (H*toMatrix p*Hᴴ-toMatrix q)ᴴ := by
    simp only [toMatrix_mirror,Matrix.conjTranspose_sub,Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]
  rw [h,← Matrix.star_eq_conjTranspose,norm_star]

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- Certified error budget for the polar alignment of the chosen gains. -/
def certifiedPolarBudget (R : S.BaseTranscript) : ℝ :=
  gainBudget S+10*gainBudget S/Real.sqrt R.pivotGap

private theorem positive_chart_vector_gram_entry (R : S.BaseTranscript) (hg : normalizationGate S)
    (i j : NonanchorId k) :
    |((R.truePositiveFactor hg)ᵀ*(R.truePositiveFactor hg)-
      (R.representativeFactor R.pivotRepresentativeFlip)ᵀ*
        (R.representativeFactor R.pivotRepresentativeFlip)) i j| ≤ gainBudget S := by
  rw [← R.observed_positive_vector_factor]
  simpa only [truePositiveFactor,searchVectorFactor,Matrix.sub_apply,
      Matrix.mul_apply,Matrix.transpose_apply,
    AbphLean.GRR01.QuaternionMirror.dot_eq_dotProduct,dotProduct] using
    (R.positive_chart_primitive_budget hg).2 i j

/-- Same *observed* maximum tuple on the positive candidate and the positive
    true representative gives the literal proper 10b/√g error. This lemma's
    truth-side convention is proof-only and is discharged by measured sign
    selection below. -/
theorem actual_positive_polar_factor (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) :
    ∃ O : M3, Oᵀ*O=1 ∧ O.det=1 ∧
      ∀ i, ‖O.toEuclideanLin (column (R.representativeFactor R.pivotRepresentativeFlip) i)-
          column (R.truePositiveFactor hg) i‖ ≤ 10*gainBudget S/Real.sqrt R.pivotGap := by
  let V := R.representativeFactor R.pivotRepresentativeFlip
  let W := R.truePositiveFactor hg
  let t := R.selectedPivotTuple hg.1
  have hmax : IsMaximumVolume V t := (R.pivot_representative_exact hg).1
  have hs : leastLeftSingularValue (pivot V t) = R.empiricalFallbackScale :=
    (R.measured_pivot_scale hg).symm
  have hP : 0 < (pivot V t).det := by
    change 0 < (R.measuredPositivePivot hg.1).det
    rw [(R.measured_positive_pivot_spec hg).1]
    exact hRel.1
  have hQ : 0 < (pivot W t).det := R.true_positive_pivot_is_strict hg hRel
  have hgap : 0 < leastLeftSingularValue (pivot V t)^2-3*gainBudget S := by
    rw [hs]
    exact hRel.2.1
  have he := fixed_tuple_proper_polar_pivot_bound V W t (gainBudget S)
    (observed_gainBudget_nonneg S) hmax (R.positive_chart_vector_gram_entry hg) hgap (mul_pos hP hQ)
  simpa only [pivotGap,hs] using he

theorem actual_positive_polar_gauge (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) :
    ∃ H : QMat, H ∈ unitary QMat ∧ H.det=1 ∧
      ∀ i, ‖H*toMatrix (searchPositiveGains R.normalizedCandidate i)*Hᴴ-
          toMatrix (R.sourceChartGains hg i)‖ ≤ R.certifiedPolarBudget := by
  obtain ⟨O,hO,hd,hcol⟩ := R.actual_positive_polar_factor hg hRel
  obtain ⟨H,hH,hdet,_,hconj⟩ := proper_alignment_has_common_SU2_gauge O hO hd
  refine ⟨H,hH,hdet,fun i => ?_⟩
  rw [hconj]
  apply (gain_error_from_coordinates _ _).trans
  unfold certifiedPolarBudget
  apply add_le_add
  · rw [ofScalarVector_s,abs_sub_comm]
    exact (R.positive_chart_primitive_budget hg).1 i
  · rw [imag_ofScalarVector]
    have hv := hcol i
    rw [physical_aligned_column_eq,← R.observed_positive_vector_factor] at hv
    simpa only [Matrix.mulVec,dotProduct,Matrix.mul_apply,Matrix.sub_apply,searchVectorFactor,
      truePositiveFactor] using hv

/-- The candidate handed to the physical output is built only from its
    observed base data, the selected word and the one acquired estimate. -/
def measuredCertifiedGain (R : S.BaseTranscript) (w : CandidateWord k) (reading : ℝ)
    (i : NonanchorId k) : RQuat :=
  let C := searchPositiveGains R.normalizedCandidate
  orientReconstructionGains C (w.evenPart C) (w.oddPart C) reading i

/-- The actual single-reading certified branch reaches the printed proper
    SU(2) budget, with no postulated sign, alignment, or true rank. -/
theorem actual_certified_one_read_polar_gain (R : S.BaseTranscript)
    (hg : normalizationGate S) (hRel : R.relativePivotGate)
    (w : CandidateWord k) (hw : w.admissible) (O : R.radii.WordRead w.2 hw)
    (hGate : selectorThreshold S.noiseBudget R.normalizedCandidate <
      |w.oddPart (searchPositiveGains R.normalizedCandidate)|) :
    ∃ H : QMat, H ∈ unitary QMat ∧ H.det=1 ∧
      ∀ i, ‖H*toMatrix (R.measuredCertifiedGain w O.estimate i)*Hᴴ-
          S.anchorGain (edgeL i) (edgeR i)‖ ≤ R.certifiedPolarBudget := by
  have hs := R.actual_certified_one_read_sign hg hRel w hw O hGate
  obtain ⟨H,hH,hd,herr⟩ := R.actual_positive_polar_gauge hg hRel
  refine ⟨H,hH,hd,fun i => ?_⟩
  rw [← S.anchorCoordinates_readback]
  unfold measuredCertifiedGain orientReconstructionGains
  dsimp only
  rw [hs]
  have hh := herr i
  by_cases hf : R.sourcePivotFlip hg = true
  · simp only [sourceChartGains,hf,ite_true] at hh ⊢
    have hm := common_gauge_mirror_norm H (searchPositiveGains R.normalizedCandidate i)
      (mirror (S.anchorCoordinates i))
    rw [mirror_mirror] at hm
    rwa [hm]
  · have he : R.sourcePivotFlip hg = false := by cases h : R.sourcePivotFlip hg <;> simp_all
    simpa only [sourceChartGains,he,Bool.false_eq_true,ite_false] using hh

/-- This is the exact raw finite maximizer branch, not an oracle-selected
    word. The same reading certifies sign and q_c; there is no second query. -/
theorem selected_raw_certified_polar_gain (R : S.BaseTranscript)
    (hg : normalizationGate S) (hRel : R.relativePivotGate)
    (hSignal : selectorThreshold S.noiseBudget R.normalizedCandidate <
      (maximumCandidateWord (searchPositiveGains R.normalizedCandidate)).separation
        (searchPositiveGains R.normalizedCandidate)) :
    ∃ w : CandidateWord k, ∃ hw : w.admissible,
      rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation =
        some (w.toOrientation hw) ∧
      (∀ v : CandidateWord k, v.separation (searchPositiveGains R.normalizedCandidate) ≤
        w.separation (searchPositiveGains R.normalizedCandidate)) ∧
      ∀ O : R.radii.WordRead w.2 hw,
        ∃ H : QMat, H ∈ unitary QMat ∧ H.det=1 ∧
          ∀ i, ‖H*toMatrix (R.measuredCertifiedGain w O.estimate i)*Hᴴ-
              S.anchorGain (edgeL i) (edgeR i)‖ ≤ R.certifiedPolarBudget := by
  classical
  let C := searchPositiveGains R.normalizedCandidate
  let w := maximumCandidateWord C
  have hG := R.raw_selector_relative_gate_exact.mpr ⟨hg,hRel⟩
  have hw : w.admissible :=
    w.admissible_of_pos C ((selectorThreshold_nonneg _ S.noiseBudget_nonneg _ hG).trans_lt hSignal)
  refine ⟨w,hw,?_,maximum_candidate_word_spec C,?_⟩
  · rw [R.raw_selector_selects_candidate]
    exact candidate_selector_picks_maximum _ _ _ hG hSignal
  · intro O
    apply R.actual_certified_one_read_polar_gain hg hRel w hw O
    change selectorThreshold S.noiseBudget R.normalizedCandidate < |w.oddPart C|
    change selectorThreshold S.noiseBudget R.normalizedCandidate < w.separation C at hSignal
    simpa only [CandidateWord.separation,ite_eq_left hw] using hSignal

/-- On refusal of the optional word, the selector consumes no extra slot and
    retains the previous observed-pivot proper fallback, not the sharper q_c. -/
theorem no_optional_read_proper_fallback (R : S.BaseTranscript) (hg : normalizationGate S)
    (hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
        = none) :
    R.tailFlag (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg) = 0 ∧
    ∃ H : QMat, H ∈ unitary QMat ∧ H.det=1 ∧
      ∀ i, ‖H*toMatrix (searchPositiveGains R.normalizedCandidate i)*Hᴴ-
          S.anchorGain (edgeL i) (edgeR i)‖ ≤ R.properFallbackBudget := by
  refine ⟨?_,?_⟩
  · unfold tailFlag
    rw [hnone]
  · rw [R.search_positive_gains_actual]
    exact R.actual_gain_fallback_for_representative hg R.pivotRepresentativeFlip

/-- The certified budget is already below the rank-uniform q₀, using the
    printed e≤1/2048 gate and N_g≥1. -/
theorem certified_polar_budget_le_orthogonal (R : S.BaseTranscript)
    (hg : normalizationGate S) (hRel : R.relativePivotGate) :
    R.certifiedPolarBudget ≤ orthogonalBudget S := by
  have hb := observed_gainBudget_nonneg S
  have hNg : (1 : ℝ) ≤ (EdgeCount k : ℝ) := by exact_mod_cast hg.1
  have hgap := hRel.2.1
  have hsGate :
      gainBudget S ≤ (1/2048 : ℝ)*R.pivotGap := (div_le_iff₀ hgap).mp hRel.2.2
  have hmul : gainBudget S^2 ≤ (1/2048 : ℝ)*R.pivotGap*gainBudget S := by
    simpa only [pow_two] using mul_le_mul_of_nonneg_right hsGate hb
  have hBg := mul_nonneg (le_of_lt hgap) hb
  have hnB := mul_le_mul_of_nonneg_right hNg hBg
  unfold certifiedPolarBudget orthogonalBudget
  apply add_le_add le_rfl
  have hbq : 0 ≤ 10*gainBudget S/Real.sqrt R.pivotGap := by positivity
  have hN : 0 ≤ 6*(EdgeCount k : ℝ)*gainBudget S := by positivity
  apply (sq_le_sq₀ hbq (Real.sqrt_nonneg _)).mp
  rw [div_pow,Real.sq_sqrt (le_of_lt hgap),Real.sq_sqrt hN]
  apply (div_le_iff₀ hgap).mpr
  nlinarith


/-- If the relative chart refuses to orient, the actual measured fallback
    scale satisfies the paper's short failed-gate bound. No true-gap premise. -/
theorem failed_relative_gate_scale_sq (R : S.BaseTranscript) (hn : ¬R.relativePivotGate) :
    R.empiricalFallbackScale^2 ≤ 2051*gainBudget S := by
  have hb := observed_gainBudget_nonneg S
  by_cases hVol : 0 < maximumVolume R.normalizedImagFactor
  · by_cases hgap : 0 < R.pivotGap
    · have he : 1/2048 < R.relativeError :=
        lt_of_not_ge (fun h => hn ⟨hVol,hgap,h⟩)
      unfold relativeError at he
      have h := (lt_div_iff₀ hgap).mp he
      unfold pivotGap at h
      linarith
    · have h := le_of_not_gt hgap
      unfold pivotGap at h
      linarith
  · have hz : maximumVolume R.normalizedImagFactor = 0 :=
      le_antisymm (le_of_not_gt hVol) (maximumVolume_nonneg _)
    rw [R.empiricalFallbackScale_zero_of_rank_le_two (rank_le_two_of_maximumVolume_zero _ hz)]
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0)] using mul_nonneg (by norm_num : (0 : ℝ)
        ≤ 2051) hb


/-- Failure of normalization also suppresses the optional query, even when
    the nonanchor catalogue is empty. No numerical gain bound is claimed on
    that branch. -/
theorem normalization_failure_no_orientation_read (R : S.BaseTranscript)
    (hn : ¬normalizationGate S) :
    rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation = none ∧
    R.tailFlag (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg) = 0 := by
  have hr : ¬selectorRelativeGate S.noiseBudget R.normalizedCandidate :=
    fun h => hn (R.raw_selector_relative_gate_exact.mp h).1
  have hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
      = none := by
    rw [R.raw_selector_selects_candidate]
    exact candidate_selector_none_of_relative_failure _ _ _ hr
  refine ⟨hnone,?_⟩
  unfold tailFlag
  rw [hnone]

end NativeMenu.BaseTranscript
end C110.SingleStrength



noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror
theorem triple_scalar (p q r : RQuat) :
    (mulQ (mulQ p q) r).s =
      p.s*q.s*r.s-r.s*dot p q-q.s*dot p r-p.s*dot q r+det3 p q r := by
  simp only [mulQ, dot, det3]
  ring

theorem triple_mirror_scalar (p q r : RQuat) :
    (mulQ (mulQ p q) r).s - (mulQ (mulQ (mirror p) (mirror q)) (mirror r)).s =
      2*det3 p q r := by
  simp only [mulQ, mirror, det3]
  ring

/-- Literal actual complex matrix half-trace mirror difference, no supplied
trace or determinant identity and no unit assumptions needed. -/
theorem triple_mirror_halfTrace (p q r : RQuat) :
    halfTrace (toMatrix p * toMatrix q * toMatrix r) -
      halfTrace (toMatrix (mirror p) * toMatrix (mirror q) * toMatrix (mirror r)) =
      2*det3 p q r := by
  simp only [← toMatrix_mulQ, halfTrace_toMatrix]
  exact triple_mirror_scalar p q r

/-- The four-factor odd part contains exactly the four source determinant
terms, each multiplied by the scalar of the omitted factor. -/
theorem four_mirror_scalar (p q r t : RQuat) :
    (mulQ (mulQ (mulQ p q) r) t).s -
      (mulQ (mulQ (mulQ (mirror p) (mirror q)) (mirror r)) (mirror t)).s =
    2*(p.s*det3 q r t+q.s*det3 p r t+r.s*det3 p q t+t.s*det3 p q r) := by
  simp only [mulQ, mirror, det3]
  ring

theorem four_mirror_halfTrace (p q r t : RQuat) :
    halfTrace (toMatrix p * toMatrix q * toMatrix r * toMatrix t) -
      halfTrace (toMatrix (mirror p) * toMatrix (mirror q) *
        toMatrix (mirror r) * toMatrix (mirror t)) =
    2*(p.s*det3 q r t+q.s*det3 p r t+r.s*det3 p q t+t.s*det3 p q r) := by
  simp only [← toMatrix_mulQ, halfTrace_toMatrix]
  exact four_mirror_scalar p q r t

theorem five_pure_scalar (p q r t u : RQuat)
    (hp : p.s = 0) (hq : q.s = 0) (hr : r.s = 0) (ht : t.s = 0) (hu : u.s = 0) :
    (mulQ (mulQ (mulQ (mulQ p q) r) t) u).s =
      -det3 p q r*dot t u-dot p q*det3 r t u+
      dot p r*det3 q t u-dot q r*det3 p t u := by
  simp only [mulQ, dot, det3, hp, hq, hr, ht, hu]
  ring


/-- The chirality polynomial is the determinant of the actual 3-vector rows. -/
theorem det3_eq_matrix_det (p q r : RQuat) :
    det3 p q r = Matrix.det (Matrix.of ![imag p, imag q, imag r]) := by
  rw [Matrix.det_fin_three (Matrix.of ![imag p, imag q, imag r])]
  simp [imag, det3, Matrix.of_apply]
  ring

/-- Matrix half-trace orientation identity in the source's Fin 3 input format. -/
theorem triple_mirror_scalar_vector (a b c : ℝ) (v w u : Fin 3 → ℝ) :
    halfTrace (toMatrix (ofScalarVector a v)*toMatrix (ofScalarVector b w)*
      toMatrix (ofScalarVector c u)) -
    halfTrace (toMatrix (mirror (ofScalarVector a v))*
      toMatrix (mirror (ofScalarVector b w))*toMatrix (mirror (ofScalarVector c u))) =
      2*Matrix.det (Matrix.of ![v,w,u]) := by
  rw [triple_mirror_halfTrace, det3_eq_matrix_det]
  simp


end AbphLean.GRR01.QuaternionMirror



/-! DRE14 §2 and §3.2: actual labelled closed-word products, pair/scalar
acquisition identities, and triangle/path orientation visibility. A word is
allowed precisely when its length is 3–6 and all cyclic neighbours differ;
labels can repeat at nonadjacent positions. -/
noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror

@[simp] theorem mirror_oneQ : mirror oneQ = oneQ := by
  ext <;> simp [mirror, oneQ]

/-- Ordered matrix product along an open label list. -/
def chainMatrix {ι : Type*} (U : ι → ι → RQuat) : List ι → Matrix (Fin 2) (Fin 2) ℂ
  | [] => 1
  | [_] => 1
  | a::b::rest => toMatrix (U a b)*chainMatrix U (b::rest)

/-- Close by the final-to-initial edge, retaining literal multiplication order. -/
def closedWordMatrix {ι : Type*} (U : ι → ι → RQuat) (w : List ι) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  match w with
  | [] => 1
  | a::_ => chainMatrix U (w++[a])

/-- Directed gain family obtained by applying the common mirror to every edge. -/
def mirrorGain {ι : Type*} (U : ι → ι → RQuat) : ι → ι → RQuat :=
  fun a b => mirror (U a b)

/-- Change in the word statistic under the common mirror of the gains. -/
def mirrorDifference {ι : Type*} (U : ι → ι → RQuat) (w : List ι) : ℝ :=
  halfTrace (closedWordMatrix U w)-halfTrace (closedWordMatrix (mirrorGain U) w)

/-- Predicate specifying which label lists are legal cycles in the comparison. -/
def AllowedCycle {ι : Type*} (w : List ι) : Prop :=
  3 ≤ w.length ∧ w.length ≤ 6 ∧
    match w with
    | [] => True
    | a::_ => (w++[a]).IsChain (fun i j => i ≠ j)

/-- A finite-word mirror bound, rather than an assumed determinant bound. -/
def MirrorBound {ι : Type*} (U : ι → ι → RQuat) (H : ℝ) : Prop :=
  ∀ w, AllowedCycle w → |mirrorDifference U w| ≤ H

/-- The triangle has its actual directed edge order, including the closing edge. -/
theorem triangle_mirrorDifference {ι : Type*} (U : ι → ι → RQuat) (a b c : ι) :
    mirrorDifference U [a,b,c] = 2*det3 (U a b) (U b c) (U c a) := by
  change halfTrace (closedWordMatrix U [a,b,c])-
    halfTrace (closedWordMatrix (mirrorGain U) [a,b,c]) = _
  have heval (V : ι → ι → RQuat) :
      closedWordMatrix V [a,b,c] = toMatrix (V a b)*toMatrix (V b c)*toMatrix (V c a) := by
    simp [closedWordMatrix, chainMatrix, mul_assoc]
  rw [heval, heval]
  exact triple_mirror_halfTrace _ _ _

/-- The anchored triangle directly reads the source's scalar part. -/
theorem anchor_triangle_halfTrace {ι : Type*} (U : ι → ι → RQuat) (o a b : ι)
    (hoa : U o a = oneQ) (hbo : U b o = oneQ) :
    halfTrace (closedWordMatrix U [o,a,b]) = (U a b).s := by
  simp [closedWordMatrix, chainMatrix, hoa, hbo]

/-- The exact six-label word used for raw off-diagonal vector Gram acquisition. -/
theorem anchor_pair_halfTrace {ι : Type*} (U : ι → ι → RQuat) (o a b c d : ι)
    (hoa : U o a = oneQ) (hbo : U b o = oneQ)
    (hoc : U o c = oneQ) (hdo : U d o = oneQ) :
    halfTrace (closedWordMatrix U [o,a,b,o,c,d]) =
      (U a b).s*(U c d).s-dotProduct (imag (U a b)) (imag (U c d)) := by
  simp only [closedWordMatrix, List.cons_append, List.nil_append, chainMatrix,
    hoa, hbo, hoc, hdo, toMatrix_one, one_mul, mul_one]
  rw [halfTrace_mul_two, dot_eq_dotProduct]

/-- A three-edge path closes through two identity-anchor edges. -/
theorem anchor_path_mirrorDifference {ι : Type*} (U : ι → ι → RQuat) (o a b c d : ι)
    (hoa : U o a = oneQ) (hdo : U d o = oneQ) :
    mirrorDifference U [o,a,b,c,d] = 2*det3 (U a b) (U b c) (U c d) := by
  have heval (V : ι → ι → RQuat) (h1 : V o a = oneQ) (h2 : V d o = oneQ) :
      closedWordMatrix V [o,a,b,c,d] =
        toMatrix (V a b)*toMatrix (V b c)*toMatrix (V c d) := by
    simp [closedWordMatrix, chainMatrix, h1, h2, mul_assoc]
  unfold mirrorDifference
  rw [heval U hoa hdo, heval (mirrorGain U)]
  · exact triple_mirror_halfTrace _ _ _
  · simp [mirrorGain, hoa]
  · simp [mirrorGain, hdo]

theorem allowed_triangle {ι : Type*} (a b c : ι)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) : AllowedCycle [a,b,c] := by
  simp [AllowedCycle, List.isChain_cons_cons, hab, hbc, hca]

theorem allowed_anchor_path {ι : Type*} (o a b c d : ι)
    (hoa : o ≠ a) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hdo : d ≠ o) :
    AllowedCycle [o,a,b,c,d] := by
  simp [AllowedCycle, List.isChain_cons_cons, hoa, hab, hbc, hcd, hdo]

/-- Triangle determinant visibility, derived from an allowed word bound. -/
theorem triangle_visibility {ι : Type*} (U : ι → ι → RQuat) (H : ℝ)
    (hH : MirrorBound U H) (a b c : ι) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    |det3 (U a b) (U b c) (U c a)| ≤ H/2 := by
  have h := hH [a,b,c] (allowed_triangle a b c hab hbc hca)
  rw [triangle_mirrorDifference, abs_mul] at h
  norm_num at h
  linarith

/-- Path determinant visibility, derived from its allowed five-label word. -/
theorem path_visibility {ι : Type*} (U : ι → ι → RQuat) (H : ℝ)
    (hH : MirrorBound U H) (o a b c d : ι)
    (huoa : U o a = oneQ) (hudo : U d o = oneQ)
    (hoa : o ≠ a) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hdo : d ≠ o) :
    |det3 (U a b) (U b c) (U c d)| ≤ H/2 := by
  have h := hH [o,a,b,c,d] (allowed_anchor_path o a b c d hoa hab hbc hcd hdo)
  rw [anchor_path_mirrorDifference U o a b c d huoa hudo, abs_mul] at h
  norm_num at h
  linarith

end AbphLean.GRR01.QuaternionMirror


noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror
theorem padSix_mirror (l : List RQuat) :
    padSix (l.map mirror) = fun i => mirror (padSix l i) := by
  funext i
  simp only [padSix,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases l[i.val]? with
  | none => exact mirror_oneQ.symm
  | some a => rfl

/-- Exact chronological factors for the labelled source word. -/
def chainFactors {ι : Type*} (U : ι → ι → RQuat) : List ι → List RQuat
  | [] => []
  | [_] => []
  | a::b::rest => U a b :: chainFactors U (b::rest)

/-- Quaternion factors of the closed word, including its return step. -/
def closedFactors {ι : Type*} (U : ι → ι → RQuat) (w : List ι) : List RQuat :=
  match w with
  | [] => []
  | a::_ => chainFactors U (w++[a])

theorem chainFactors_matrix {ι : Type*} (U : ι → ι → RQuat) (w : List ι) :
    ((chainFactors U w).map toMatrix).prod = chainMatrix U w := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest ihrest ih =>
    simp only [chainFactors, List.map_cons, List.prod_cons, chainMatrix]
    rw [ih b]

theorem closedFactors_matrix {ι : Type*} (U : ι → ι → RQuat) (w : List ι) :
    ((closedFactors U w).map toMatrix).prod = closedWordMatrix U w := by
  cases w with
  | nil => rfl
  | cons a rest => exact chainFactors_matrix U ((a::rest)++[a])

theorem chainFactors_length {ι : Type*} (U : ι → ι → RQuat) (w : List ι) :
    (chainFactors U w).length = w.length-1 := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest ihrest ih => simp [chainFactors, ih b]

theorem closedFactors_length {ι : Type*} (U : ι → ι → RQuat) (w : List ι) :
    (closedFactors U w).length = w.length := by
  cases w with
  | nil => rfl
  | cons a rest => simp [closedFactors, chainFactors_length]

theorem chainFactors_mirror {ι : Type*} (U : ι → ι → RQuat) (w : List ι) :
    chainFactors (mirrorGain U) w = (chainFactors U w).map mirror := by
  induction w using List.twoStepInduction with
  | nil => rfl
  | singleton a => rfl
  | cons_cons a b rest ihrest ih => simp [chainFactors, mirrorGain, ih b]

theorem closedFactors_mirror {ι : Type*} (U : ι → ι → RQuat) (w : List ι) :
    closedFactors (mirrorGain U) w = (closedFactors U w).map mirror := by
  cases w with
  | nil => rfl
  | cons a rest => exact chainFactors_mirror U ((a::rest)++[a])

/-- Explicit bridge from the finite polynomial to the source's literal closed-word
matrix. Repeated labels are allowed; no word or trace error is assumed. -/
theorem closedWord_halfTrace_six {ι : Type*} (U : ι → ι → RQuat) (w : List ι)
    (hl : w.length ≤ 6) :
    halfTrace (closedWordMatrix U w) = (sixProduct (padSix (closedFactors U w))).s := by
  rw [← closedFactors_matrix, ← sixMatrix_pad _ (by simpa only [closedFactors_length] using hl),
      six_halfTrace]


end AbphLean.GRR01.QuaternionMirror


noncomputable section
open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate ComplexOrder MatrixOrder
namespace AbphLean.GRR01.PhysicalWordAcquisition
open HolonomyReduction QuaternionMirror

lemma chainMatrix_append_singleton {κ : Type*} (U : κ → κ → RQuat)
    (l : List κ) (hl : l ≠ []) (b : κ) :
    chainMatrix U (l ++ [b]) = chainMatrix U l * toMatrix (U (l.getLast hl) b) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    cases l with
    | nil => simp [chainMatrix]
    | cons c l =>
      simp only [List.cons_append, chainMatrix, List.getLast_cons_cons]
      simpa only [List.cons_append, mul_assoc] using
        congrArg (fun M => toMatrix (U a c)*M) (ih (by simp))

lemma chainMatrix_ofFn {κ : Type*} (U : κ → κ → RQuat) (f : ℕ → κ)
    (k : ℕ) : chainMatrix U (List.ofFn (fun i : Fin (k+1) => f i.val)) =
      ((List.range k).map (fun i => toMatrix (U (f i) (f (i+1))))).prod := by
  induction k with
  | zero => simp [List.ofFn_succ, chainMatrix]
  | succ k ih =>
    rw [List.ofFn_succ_last]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [chainMatrix_append_singleton U _ (by simp)]
    rw [List.getLast_ofFn]
    simp only [Nat.add_sub_cancel]
    rw [ih, List.range_succ, List.map_append, List.prod_append]
    simp

lemma edgeProduct_eq_list_prod (n : ℕ) (U : ZMod n → QMat) (k : ℕ) :
    edgeProduct n U k = ((List.range k).map (fun i : ℕ => U (i : ZMod n))).prod := by
  induction k with
  | zero => simp [edgeProduct]
  | succ k ih => simp [edgeProduct, ih, List.range_succ]

/-- Literal chronological label list, with all repeats retained. -/
def wordList {κ : Type*} {n : ℕ} (w : ZMod n → κ) : List κ :=
  List.ofFn (fun i : Fin n => w (i.val : ZMod n))

lemma wordList_closed {κ : Type*} (n : ℕ) (w : ZMod n → κ) :
    wordList w ++ [w 0] = List.ofFn (fun i : Fin (n+1) => w (i.val : ZMod n)) := by
  rw [List.ofFn_succ_last]
  simp [wordList]

lemma closedWordMatrix_eq_chain {κ : Type*} (U : κ → κ → RQuat)
    (l : List κ) (hl : l ≠ []) :
    closedWordMatrix U l = chainMatrix U (l ++ [l.head hl]) := by
  cases l with
  | nil => contradiction
  | cons a l => rfl

/-- No equality of traces is assumed: the actual ordered matrices are equal. -/
theorem closedWordMatrix_eq_holonomy {κ : Type*} (n : ℕ) [NeZero n]
    (U : κ → κ → RQuat) (w : ZMod n → κ) :
    closedWordMatrix U (wordList w) =
      holonomy n (fun i => toMatrix (U (w i) (w (i+1)))) := by
  have hne : wordList w ≠ [] := by simp [wordList, NeZero.ne n]
  rw [closedWordMatrix_eq_chain U _ hne]
  have hhead : (wordList w).head hne = w 0 := by
    simp only [wordList, List.head_ofFn, Nat.cast_zero]
  rw [hhead, wordList_closed, chainMatrix_ofFn U (fun k : ℕ => w (k : ZMod n)) n,
    holonomy, edgeProduct_eq_list_prod]
  simp only [Nat.cast_add, Nat.cast_one]

lemma allowedCycle_iff {κ : Type*} (l : List κ) (hl : l ≠ []) :
    AllowedCycle l ↔ 3 ≤ l.length ∧ l.length ≤ 6 ∧
      (l ++ [l.head hl]).IsChain (fun i j => i ≠ j) := by
  cases l with
  | nil => contradiction
  | cons a l => rfl

/-- The source's cyclic inequalities, without any all-label distinctness condition. -/
theorem allowed_wordList {κ : Type*} (n : ℕ) [NeZero n]
    (hn : 3 ≤ n) (hnmax : n ≤ 6) (w : ZMod n → κ)
    (hw : ∀ i, w i ≠ w (i + 1)) : AllowedCycle (wordList w) := by
  have hne : wordList w ≠ [] := by simp [wordList, NeZero.ne n]
  rw [allowedCycle_iff _ hne]
  refine ⟨by simpa [wordList] using hn, by simpa [wordList] using hnmax, ?_⟩
  have hhead : (wordList w).head hne = w 0 := by
    simp only [wordList, List.head_ofFn, Nat.cast_zero]
  rw [hhead, wordList_closed, List.isChain_iff_getElem]
  intro i hi
  simpa only [List.getElem_ofFn, Fin.val_mk, Nat.cast_add, Nat.cast_one] using hw (i : ZMod n)


end AbphLean.GRR01.PhysicalWordAcquisition


noncomputable section
namespace AbphLean.GRR01.PhysicalWordAcquisition
open QuaternionMirror
lemma allowed_wordList_neighbours {m n : ℕ} [NeZero n]
    (w : ZMod n → Fin m) (ha : AllowedCycle (wordList w)) :
    ∀ i, w i ≠ w (i+1) := by
  have hne : wordList w ≠ [] := by simp [wordList,NeZero.ne n]
  have hhead : (wordList w).head hne=w 0 := by
    simp only [wordList,List.head_ofFn,Nat.cast_zero]
  have hc := ((allowedCycle_iff _ hne).mp ha).2.2
  change (wordList w++[(wordList w).head hne]).IsChain (fun i j => i ≠ j) at hc
  rw [hhead,wordList_closed n w,List.isChain_iff_getElem] at hc
  intro i
  have hi : i.val+1<n+1 := Nat.succ_lt_succ (ZMod.val_lt i)
  have h := hc i.val (by simpa only [List.length_ofFn] using hi)
  simpa only [List.getElem_ofFn,Nat.cast_add,Nat.cast_one,ZMod.natCast_zmod_val] using h

/-- Every literal allowed list is represented by an actual native ZMod word. -/
lemma allowed_list_native_encoding {m : ℕ} (l : List (Fin m)) (ha : AllowedCycle l) :
    ∃ k : Fin 4, ∃ w : ZMod (k.val+3) → Fin m,
      (∀ i, w i ≠ w (i+1)) ∧ wordList w=l := by
  have hn : 3 ≤ l.length := ha.1
  have hnmax : l.length ≤ 6 := ha.2.1
  let k : Fin 4 := ⟨l.length-3,by omega⟩
  have hk : k.val+3=l.length := by dsimp only [k];omega
  let w : ZMod (k.val+3) → Fin m := fun i => l.get ⟨i.val,by rw [← hk];exact ZMod.val_lt i⟩
  have hl : wordList w=l := by
    apply List.ext_getElem
    · simp only [wordList,List.length_ofFn,hk]
    · intro i hi hj
      simp only [wordList,List.getElem_ofFn,w,List.get_eq_getElem,
        ZMod.val_natCast_of_lt (show i<k.val+3 by omega)]
  exact ⟨k,w,allowed_wordList_neighbours w (by rw [hl];exact ha),hl⟩


end AbphLean.GRR01.PhysicalWordAcquisition


/-! DRE14 §3.3. The connector is reconstructed in the actual star basis,
with Cramer's-rule coefficient bounds, and the literal six-state word is
used to prove visibility. The final theorem assumes no determinant bound. -/
noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror
open GRR01.QuaternionGainDistance

lemma det3_swap12 (x y z : RQuat) : det3 y x z = -det3 x y z := by
  simp only [det3]; ring
lemma det3_swap23 (x y z : RQuat) : det3 x z y = -det3 x y z := by
  simp only [det3]; ring
lemma det3_cycle (x y z : RQuat) : det3 y z x = det3 x y z := by
  simp only [det3]; ring
@[local simp] lemma det3_mirror1 (x y z : RQuat) : det3 (mirror x) y z = -det3 x y z := by
  simp only [det3, mirror]; ring
@[local simp] lemma det3_mirror2 (x y z : RQuat) : det3 x (mirror y) z = -det3 x y z := by
  simp only [det3, mirror]; ring
@[local simp] lemma det3_mirror3 (x y z : RQuat) : det3 x y (mirror z) = -det3 x y z := by
  simp only [det3, mirror]; ring

lemma unit_imag_euclidean_norm_le_one (q : RQuat) (hq : normSq q = 1) :
    ‖WithLp.toLp 2 (imag q)‖ ≤ 1 := by
  have hsq : q.s^2 + ‖WithLp.toLp 2 (imag q)‖^2 = 1 := by
    rw [← vector_dot_eq_norm_sq, ← dot_eq_dotProduct]
    simpa [normSq, dot, pow_two, add_assoc] using hq
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mp
  nlinarith [sq_nonneg q.s]

/-- Actual column matrix of the three star vectors. -/
def starBasis (x y z : RQuat) : Matrix (Fin 3) (Fin 3) ℝ :=
  (Matrix.of ![imag x, imag y, imag z])ᵀ

/-- Coordinates of an additional imaginary gain in the three-vector star basis. -/
def starCoefficients (x y z h : RQuat) : Fin 3 → ℝ :=
  (starBasis x y z)⁻¹ *ᵥ imag h

lemma starBasis_det (x y z : RQuat) : (starBasis x y z).det = det3 x y z := by
  rw [starBasis, Matrix.det_transpose, ← det3_eq_matrix_det]

lemma starBasis_update0 (x y z h : RQuat) :
    ((starBasis x y z).updateCol 0 (imag h)).det = det3 h y z := by
  rw [Matrix.det_fin_three]
  simp [starBasis, imag, det3, Matrix.updateCol, Function.update]
  ring
lemma starBasis_update1 (x y z h : RQuat) :
    ((starBasis x y z).updateCol 1 (imag h)).det = det3 x h z := by
  rw [Matrix.det_fin_three]
  simp [starBasis, imag, det3, Matrix.updateCol, Function.update]
  ring
lemma starBasis_update2 (x y z h : RQuat) :
    ((starBasis x y z).updateCol 2 (imag h)).det = det3 x y h := by
  rw [Matrix.det_fin_three]
  simp [starBasis, imag, det3, Matrix.updateCol, Function.update]
  ring

/-- Exact Cramer identity for every actual inverse-basis coordinate. -/
lemma star_cramer_identity (x y z h : RQuat) (hd : det3 x y z ≠ 0) (k : Fin 3) :
    det3 x y z * starCoefficients x y z h k =
      ((starBasis x y z).updateCol k (imag h)).det := by
  have hdet : (starBasis x y z).det ≠ 0 := by rwa [starBasis_det]
  have hcr := congrFun (Matrix.det_smul_inv_mulVec_eq_cramer
    (starBasis x y z) (imag h) (isUnit_iff_ne_zero.mpr hdet)) k
  simpa only [starCoefficients, starBasis_det, Matrix.smul_mulVec,
    Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] using hcr

/-- Cramer coefficients are derived, not supplied, for the actual connector. -/
lemma star_cramer_entry_bound (x y z h : RQuat) (A : ℝ)
    (hd : det3 x y z ≠ 0)
    (h0 : |det3 h y z| ≤ A) (h1 : |det3 x h z| ≤ A)
    (h2 : |det3 x y h| ≤ A) (k : Fin 3) :
    |starCoefficients x y z h k| ≤ A / |det3 x y z| := by
  have hb : |((starBasis x y z).updateCol k (imag h)).det| ≤ A := by
    fin_cases k
    · change |((starBasis x y z).updateCol (0 : Fin 3) (imag h)).det| ≤ A
      rw [starBasis_update0]; exact h0
    · change |((starBasis x y z).updateCol (1 : Fin 3) (imag h)).det| ≤ A
      rw [starBasis_update1]; exact h1
    · change |((starBasis x y z).updateCol (2 : Fin 3) (imag h)).det| ≤ A
      rw [starBasis_update2]; exact h2
  rw [← star_cramer_identity x y z h hd k, abs_mul] at hb
  exact (le_div_iff₀ (abs_pos.mpr hd)).mpr (by nlinarith)

lemma star_reconstruction (x y z h : RQuat) (hd : det3 x y z ≠ 0) :
    imag h = starCoefficients x y z h 0 • imag x +
      starCoefficients x y z h 1 • imag y + starCoefficients x y z h 2 • imag z := by
  have hdet : (starBasis x y z).det ≠ 0 := by rwa [starBasis_det]
  have hr : starBasis x y z *ᵥ starCoefficients x y z h = imag h := by
    rw [starCoefficients, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  ext i
  have hi := congrFun hr i
  simpa [starBasis, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_assoc, mul_comm] using hi.symm

/-- Reusable actual-basis norm bound, retaining uneven coordinate budgets. -/
lemma star_reconstruction_norm_le_sum (x y z h : RQuat)
    (hx : normSq x = 1) (hy : normSq y = 1) (hz : normSq z = 1)
    (hd : det3 x y z ≠ 0) :
    ‖WithLp.toLp 2 (imag h)‖ ≤ |starCoefficients x y z h 0| +
      |starCoefficients x y z h 1| + |starCoefficients x y z h 2| := by
  have hterm (k : Fin 3) (q : RQuat) (hq : normSq q = 1) :
      ‖starCoefficients x y z h k • (WithLp.toLp 2 (imag q) : EuclideanSpace ℝ (Fin 3))‖
        ≤ |starCoefficients x y z h k| := by
    rw [norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |starCoefficients x y z h k| * 1 :=
        mul_le_mul_of_nonneg_left (unit_imag_euclidean_norm_le_one q hq) (abs_nonneg _)
      _ = _ := mul_one _
  rw [star_reconstruction x y z h hd, WithLp.toLp_add, WithLp.toLp_add,
    WithLp.toLp_smul, WithLp.toLp_smul, WithLp.toLp_smul]
  calc
    _ ≤ ‖starCoefficients x y z h 0 • WithLp.toLp 2 (imag x) +
          starCoefficients x y z h 1 • WithLp.toLp 2 (imag y)‖ +
        ‖starCoefficients x y z h 2 • WithLp.toLp 2 (imag z)‖ := norm_add_le _ _
    _ ≤ (‖starCoefficients x y z h 0 • WithLp.toLp 2 (imag x)‖ +
          ‖starCoefficients x y z h 1 • WithLp.toLp 2 (imag y)‖) +
        ‖starCoefficients x y z h 2 • WithLp.toLp 2 (imag z)‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := add_le_add (add_le_add (hterm 0 x hx) (hterm 1 y hy)) (hterm 2 z hz)

/-- Euclidean connector norm from the genuine inverse basis and Cramer bounds. -/
lemma star_connector_norm (x y z h : RQuat) (A : ℝ)
    (hx : normSq x = 1) (hy : normSq y = 1) (hz : normSq z = 1)
    (hd : det3 x y z ≠ 0)
    (h0 : |det3 h y z| ≤ A) (h1 : |det3 x h z| ≤ A)
    (h2 : |det3 x y h| ≤ A) :
    ‖WithLp.toLp 2 (imag h)‖ ≤ 3*A/|det3 x y z| := by
  have hc := star_cramer_entry_bound x y z h A hd h0 h1 h2
  calc
    _ ≤ |starCoefficients x y z h 0| + |starCoefficients x y z h 1| +
        |starCoefficients x y z h 2| := star_reconstruction_norm_le_sum x y z h hx hy hz hd
    _ ≤ (A/|det3 x y z| + A/|det3 x y z|) + A/|det3 x y z| :=
      add_le_add (add_le_add (hc 0) (hc 1)) (hc 2)
    _ = 3*A/|det3 x y z| := by ring

lemma unit_scalar_abs_ge_three_quarters (h : RQuat) (hu : normSq h = 1)
    (hv : ‖WithLp.toLp 2 (imag h)‖ ≤ 1 / 4) : 3/4 ≤ |h.s| := by
  have hsq : h.s^2 + ‖WithLp.toLp 2 (imag h)‖^2 = 1 := by
    rw [← vector_dot_eq_norm_sq, ← dot_eq_dotProduct]
    simpa [normSq, dot, pow_two, add_assoc] using hu
  have hn := norm_nonneg (WithLp.toLp 2 (imag h))
  nlinarith [sq_abs h.s, abs_nonneg h.s]

lemma fourterm_main_le (a b c d : ℝ) : |b| ≤ |a+b+c+d|+|a|+|c|+|d| := by
  have hsub (x y : ℝ) : |x-y| ≤ |x|+|y| := by
    simpa only [sub_eq_add_neg, abs_neg] using (abs_add_le x (-y))
  calc
    |b| = |((a+b+c+d)-a)-c-d| := by congr 1; ring
    _ ≤ |(a+b+c+d)-a-c|+|d| := hsub _ _
    _ ≤ (|(a+b+c+d)-a|+|c|)+|d| := add_le_add (hsub _ _) le_rfl
    _ ≤ ((|a+b+c+d|+|a|)+|c|)+|d| :=
      add_le_add (add_le_add (hsub _ _) le_rfl) le_rfl
    _ = _ := by ring

lemma allowed_star_word {ι : Type*} (o a b c d : ι)
    (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (had : a ≠ d)
    (hdo : d ≠ o) (hoa : o ≠ a) : AllowedCycle [a,b,c,a,d,o] := by
  simp [AllowedCycle, List.isChain_cons_cons, hab, hbc, hca, had, hdo, hoa]

lemma anchor_star_mirrorDifference {ι : Type*} (U : ι → ι → RQuat) (o a b c d : ι)
    (hdo : U d o = oneQ) (hoa : U o a = oneQ) :
    mirrorDifference U [a,b,c,a,d,o] =
      2*((U a b).s*det3 (U b c) (U c a) (U a d) +
        (U b c).s*det3 (U a b) (U c a) (U a d) +
        (U c a).s*det3 (U a b) (U b c) (U a d) +
        (U a d).s*det3 (U a b) (U b c) (U c a)) := by
  have heval (V : ι → ι → RQuat) (h1 : V d o = oneQ) (h2 : V o a = oneQ) :
      closedWordMatrix V [a,b,c,a,d,o] =
        toMatrix (V a b)*toMatrix (V b c)*toMatrix (V c a)*toMatrix (V a d) := by
    simp [closedWordMatrix, chainMatrix, h1, h2, mul_assoc]
  unfold mirrorDifference
  rw [heval U hdo hoa, heval (mirrorGain U)]
  · exact four_mirror_halfTrace _ _ _ _
  · simp [mirrorGain, hdo]
  · simp [mirrorGain, hoa]

/-- Source §3.3, for the actual complete unit gain array. The only measured
input is MirrorBound on allowed closed words of length 3–6. -/
theorem star_visibility {ι : Type*} (U : ι → ι → RQuat) (H : ℝ) (o a b c d : ι)
    (hu : ∀ i j, normSq (U i j) = 1)
    (hrev : ∀ i j, U j i = mirror (U i j))
    (hanchor : ∀ i, U o i = oneQ ∧ U i o = oneQ)
    (hao : a ≠ o) (hbo : b ≠ o) (hco : c ≠ o) (hdo : d ≠ o)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (_hbd : b ≠ d) (_hcd : c ≠ d)
    (hH : MirrorBound U H) : |det3 (U a b) (U a c) (U a d)| ≤ 6*H := by
  let x := U a b
  let y := U a c
  let z := U a d
  let h := U b c
  have hxy : |det3 x y h| ≤ H/2 := by
    have ht := triangle_visibility U H hH a b c hab hbc hac.symm
    rw [hrev a c, det3_mirror3, abs_neg, det3_swap23, abs_neg] at ht
    exact ht
  have hxhz : |det3 x h z| ≤ H/2 := by
    have hp := path_visibility U H hH o c b a d
      (hanchor c).1 (hanchor d).2 hco.symm hbc.symm hab.symm had hdo
    rw [hrev b c, hrev a b, det3_mirror1, det3_mirror2, neg_neg,
      det3_swap12, abs_neg] at hp
    exact hp
  have hhyz : |det3 h y z| ≤ H/2 := by
    have hp := path_visibility U H hH o b c a d
      (hanchor b).1 (hanchor d).2 hbo.symm hbc hac.symm had hdo
    rw [hrev a c, det3_mirror2, abs_neg] at hp
    exact hp
  have hH0 : 0 ≤ H := by
    have ha := abs_nonneg (det3 x y h)
    linarith
  by_cases hsmall : |det3 x y z| ≤ 6*H
  · exact hsmall
  have hlarge : 6*H < |det3 x y z| := lt_of_not_ge hsmall
  have hdpos : 0 < |det3 x y z| := by linarith
  have hd : det3 x y z ≠ 0 := abs_pos.mp hdpos
  have hhnorm := star_connector_norm x y z h (H/2) (hu a b) (hu a c) (hu a d)
    hd hhyz hxhz hxy
  have hratio : 3*(H/2)/|det3 x y z| ≤ 1/4 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith
  have hhscalar := unit_scalar_abs_ge_three_quarters h (hu b c) (hhnorm.trans hratio)
  have hword := hH [a,b,c,a,d,o]
    (allowed_star_word o a b c d hab hbc hac.symm had hdo hao.symm)
  rw [anchor_star_mirrorDifference U o a b c d (hanchor d).2 (hanchor a).1,
    hrev a c] at hword
  change |2*(x.s*det3 h (mirror y) z + h.s*det3 x (mirror y) z +
    (mirror y).s*det3 x h z + z.s*det3 x h (mirror y))| ≤ H at hword
  have hsum : |x.s*det3 h (mirror y) z + h.s*det3 x (mirror y) z +
      (mirror y).s*det3 x h z + z.s*det3 x h (mirror y)| ≤ H/2 := by
    have htwo : |(2 : ℝ)| = 2 := by norm_num
    rw [abs_mul, htwo] at hword
    linarith
  have ht1 : |x.s*det3 h (mirror y) z| ≤ H/2 := by
    rw [abs_mul, det3_mirror2, abs_neg]
    calc
      _ ≤ 1 * |det3 h y z| := mul_le_mul_of_nonneg_right (scalar_abs_le_one x (hu a b))
          (abs_nonneg _)
      _ ≤ H/2 := by simpa using hhyz
  have ht3 : |(mirror y).s*det3 x h z| ≤ H/2 := by
    rw [abs_mul]
    calc
      _ ≤ 1 * |det3 x h z| := mul_le_mul_of_nonneg_right (scalar_abs_le_one (mirror y)
          (by simpa using hu a c)) (abs_nonneg _)
      _ ≤ H/2 := by simpa using hxhz
  have ht4 : |z.s*det3 x h (mirror y)| ≤ H/2 := by
    rw [abs_mul, det3_mirror3, abs_neg, det3_swap23, abs_neg]
    calc
      _ ≤ 1 * |det3 x y h| := mul_le_mul_of_nonneg_right (scalar_abs_le_one z (hu a d))
          (abs_nonneg _)
      _ ≤ H/2 := by simpa using hxy
  have hm := fourterm_main_le (x.s*det3 h (mirror y) z)
    (h.s*det3 x (mirror y) z) ((mirror y).s*det3 x h z)
    (z.s*det3 x h (mirror y))
  have hmabs : |h.s*det3 x (mirror y) z| = |h.s| * |det3 x y z| := by
    rw [abs_mul, det3_mirror2, abs_neg]
  rw [hmabs] at hm
  have hmain : (3/4) * |det3 x y z| ≤ |h.s| * |det3 x y z| :=
    mul_le_mul_of_nonneg_right hhscalar (abs_nonneg _)
  nlinarith

end AbphLean.GRR01.QuaternionMirror


/-! DRE14 §3.4 wedge plus disjoint-edge visibility. All basis coordinates
are the actual inverse-basis coordinates; measured inputs are literal words. -/
noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror
open GRR01.QuaternionGainDistance

lemma det3_two_connectors_identity (x y z h k : RQuat) :
    det3 x y z * det3 h k z =
      det3 h y z * det3 x k z - det3 x h z * det3 k y z := by
  simp only [det3]; ring

/-- Determinant of two actual connectors expressed in the true basis. -/
lemma star_two_connectors_identity (x y z h k : RQuat) (hd : det3 x y z ≠ 0) :
    det3 h k z = det3 x y z *
      (starCoefficients x y z h 0 * starCoefficients x y z k 1 -
        starCoefficients x y z h 1 * starCoefficients x y z k 0) := by
  apply mul_left_cancel₀ hd
  rw [det3_two_connectors_identity]
  have hh0 := star_cramer_identity x y z h hd 0
  have hh1 := star_cramer_identity x y z h hd 1
  have hk0 := star_cramer_identity x y z k hd 0
  have hk1 := star_cramer_identity x y z k hd 1
  rw [starBasis_update0] at hh0 hk0
  rw [starBasis_update1] at hh1 hk1
  rw [← hh0, ← hh1, ← hk0, ← hk1]
  ring

lemma cramer_entry_bound (x y z h : RQuat) (A : ℝ) (hd : det3 x y z ≠ 0)
    (i : Fin 3) (hb : |((starBasis x y z).updateCol i (imag h)).det| ≤ A) :
    |starCoefficients x y z h i| ≤ A / |det3 x y z| := by
  rw [← star_cramer_identity x y z h hd i, abs_mul] at hb
  exact (le_div_iff₀ (abs_pos.mpr hd)).mpr (by nlinarith)

lemma small_connector_minor_sum (x y z h : RQuat) (hd : det3 x y z ≠ 0) :
    |det3 h y z| + |det3 x h z| + |det3 x y h| =
      |det3 x y z| * (|starCoefficients x y z h 0| +
        |starCoefficients x y z h 1| + |starCoefficients x y z h 2|) := by
  have h0 := star_cramer_identity x y z h hd 0
  have h1 := star_cramer_identity x y z h hd 1
  have h2 := star_cramer_identity x y z h hd 2
  rw [starBasis_update0] at h0
  rw [starBasis_update1] at h1
  rw [starBasis_update2] at h2
  rw [← h0, ← h1, ← h2, abs_mul, abs_mul, abs_mul]
  ring

lemma two_coefficients_one_small (alpha beta u v kappa : ℝ)
    (hk0 : 0 ≤ kappa) (hk1 : kappa ≤ 1 / 64)
    (hu : |u| ≤ kappa) (hv : |v| ≤ kappa)
    (hab : |alpha * beta - u * v| ≤ kappa) :
    |alpha| ≤ 9/64 ∨ |beta| ≤ 9/64 := by
  have huv : |u*v| ≤ kappa^2 := by
    rw [abs_mul]
    simpa [pow_two] using mul_le_mul hu hv (abs_nonneg v) hk0
  have hp : |alpha| * |beta| ≤ kappa+kappa^2 := by
    have ht := abs_add_le (alpha*beta-u*v) (u*v)
    have he : (alpha*beta-u*v)+(u*v) = alpha*beta := by ring
    rw [he, abs_mul] at ht
    linarith
  by_contra hn
  push Not at hn
  have hpos : 0 < (|alpha|-9/64)*(|beta|-9/64) := mul_pos (by linarith) (by linarith)
  nlinarith [sq_nonneg (kappa-1/64), abs_nonneg alpha, abs_nonneg beta]

lemma fourterm_last_le (a b c d : ℝ) : |d| ≤ |a+b+c+d|+|a|+|b|+|c| := by
  have h := fourterm_main_le a d b c
  have he : a+d+b+c = a+b+c+d := by ring
  rw [he] at h
  exact h

lemma scalar_det_term_bound (q x y z : RQuat) (hq : normSq q = 1) :
    |q.s*det3 x y z| ≤ |det3 x y z| := by
  rw [abs_mul]
  simpa using mul_le_mul_of_nonneg_right (scalar_abs_le_one q hq) (abs_nonneg (det3 x y z))

lemma allowed_wedge_word_h {ι : Type*} (o a b c d e : ι)
    (hab : a ≠ b) (hbc : b ≠ c) (hco : c ≠ o) (hoe : o ≠ e)
    (hed : e ≠ d) (hda : d ≠ a) : AllowedCycle [a,b,c,o,e,d] := by
  simp [AllowedCycle, List.isChain_cons_cons, hab, hbc, hco, hoe, hed, hda]
lemma allowed_wedge_word_k {ι : Type*} (o a b c d e : ι)
    (hoa : o ≠ a) (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d)
    (hde : d ≠ e) (heo : e ≠ o) : AllowedCycle [o,a,b,c,d,e] := by
  simp [AllowedCycle, List.isChain_cons_cons, hoa, hab, hbc, hcd, hde, heo]

lemma anchor_wedge_h_mirrorDifference {ι : Type*} (U : ι → ι → RQuat)
    (o a b c d e : ι) (hco : U c o = oneQ) (hoe : U o e = oneQ) :
    mirrorDifference U [a,b,c,o,e,d] =
      2*((U a b).s*det3 (U b c) (U e d) (U d a) +
        (U b c).s*det3 (U a b) (U e d) (U d a) +
        (U e d).s*det3 (U a b) (U b c) (U d a) +
        (U d a).s*det3 (U a b) (U b c) (U e d)) := by
  have heval (V : ι → ι → RQuat) (h1 : V c o = oneQ) (h2 : V o e = oneQ) :
      closedWordMatrix V [a,b,c,o,e,d] =
        toMatrix (V a b)*toMatrix (V b c)*toMatrix (V e d)*toMatrix (V d a) := by
    simp [closedWordMatrix, chainMatrix, h1, h2, mul_assoc]
  unfold mirrorDifference
  rw [heval U hco hoe, heval (mirrorGain U)]
  · exact four_mirror_halfTrace _ _ _ _
  · simp [mirrorGain, hco]
  · simp [mirrorGain, hoe]

lemma anchor_wedge_k_mirrorDifference {ι : Type*} (U : ι → ι → RQuat)
    (o a b c d e : ι) (hoa : U o a = oneQ) (heo : U e o = oneQ) :
    mirrorDifference U [o,a,b,c,d,e] =
      2*((U a b).s*det3 (U b c) (U c d) (U d e) +
        (U b c).s*det3 (U a b) (U c d) (U d e) +
        (U c d).s*det3 (U a b) (U b c) (U d e) +
        (U d e).s*det3 (U a b) (U b c) (U c d)) := by
  have heval (V : ι → ι → RQuat) (h1 : V o a = oneQ) (h2 : V e o = oneQ) :
      closedWordMatrix V [o,a,b,c,d,e] =
        toMatrix (V a b)*toMatrix (V b c)*toMatrix (V c d)*toMatrix (V d e) := by
    simp [closedWordMatrix, chainMatrix, h1, h2, mul_assoc]
  unfold mirrorDifference
  rw [heval U hoa heo, heval (mirrorGain U)]
  · exact four_mirror_halfTrace _ _ _ _
  · simp [mirrorGain, hoa]
  · simp [mirrorGain, heo]

lemma actual_connector_small (x y z h : RQuat)
    (hx : normSq x = 1) (hy : normSq y = 1) (hz : normSq z = 1)
    (hh : normSq h = 1) (hd : det3 x y z ≠ 0)
    (hs : |starCoefficients x y z h 0| + |starCoefficients x y z h 1| +
      |starCoefficients x y z h 2| ≤ 11 / 64) :
    3/4 ≤ |h.s| ∧ |det3 h y z| + |det3 x h z| + |det3 x y h| ≤
      11/64 * |det3 x y z| := by
  constructor
  · apply unit_scalar_abs_ge_three_quarters h hh
    have hn := star_reconstruction_norm_le_sum x y z h hx hy hz hd
    linarith
  · rw [small_connector_minor_sum x y z h hd]
    nlinarith [mul_le_mul_of_nonneg_left hs (abs_nonneg (det3 x y z))]

/-- Source DRE14 §3.4, with its constant 384 unchanged. No determinant,
coordinate, connector norm or successful word outcome is assumed. -/
theorem wedge_visibility {ι : Type*} (U : ι → ι → RQuat) (H : ℝ) (o a b c d e : ι)
    (hu : ∀ i j, normSq (U i j) = 1)
    (hrev : ∀ i j, U j i = mirror (U i j))
    (hanchor : ∀ i, U o i = oneQ ∧ U i o = oneQ)
    (hao : a ≠ o) (hbo : b ≠ o) (hco : c ≠ o) (hdo : d ≠ o) (heo : e ≠ o)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e)
    (hbc : b ≠ c) (_hbd : b ≠ d) (_hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e)
    (hH : MirrorBound U H) : |det3 (U a b) (U b c) (U d e)| ≤ 384*H := by
  let x := U a b
  let y := U b c
  let z := U d e
  let h := U a d
  let k := U c d
  have hh1 : |det3 x h z| ≤ H/2 := by
    have hp := path_visibility U H hH o b a d e
      (hanchor b).1 (hanchor e).2 hbo.symm hab.symm had hde heo
    rw [hrev a b, det3_mirror1, abs_neg] at hp
    exact hp
  have hh2 : |det3 x y h| ≤ H/2 := by
    have hp := path_visibility U H hH o c b a d
      (hanchor c).1 (hanchor d).2 hco.symm hbc.symm hab.symm had hdo
    rw [hrev b c, hrev a b, det3_mirror1, det3_mirror2, neg_neg,
      det3_swap12, abs_neg] at hp
    exact hp
  have hk0 : |det3 k y z| ≤ H/2 := by
    have hp := path_visibility U H hH o b c d e
      (hanchor b).1 (hanchor e).2 hbo.symm hbc hcd hde heo
    rw [det3_swap12, abs_neg] at hp
    exact hp
  have hk2 : |det3 x y k| ≤ H/2 :=
    path_visibility U H hH o a b c d
      (hanchor a).1 (hanchor d).2 hao.symm hab hbc hcd hdo
  have hstar : |det3 h k z| ≤ 6*H := by
    have hs := star_visibility U H o d a c e hu hrev hanchor hdo hao hco heo
      had.symm hcd.symm hde hac hae hce hH
    rw [hrev a d, hrev c d, det3_mirror1, det3_mirror2, neg_neg] at hs
    exact hs
  have hH0 : 0 ≤ H := by linarith [abs_nonneg (det3 x h z)]
  by_cases hsmall : |det3 x y z| ≤ 384*H
  · exact hsmall
  have hlarge : 384*H < |det3 x y z| := lt_of_not_ge hsmall
  have hdpos : 0 < |det3 x y z| := by linarith
  have hd : det3 x y z ≠ 0 := abs_pos.mp hdpos
  let kappa := 6*H/|det3 x y z|
  have hkappa0 : 0 ≤ kappa := div_nonneg (by linarith) (abs_nonneg _)
  have hkappa1 : kappa ≤ 1/64 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith
  have hratio : (H/2)/|det3 x y z| ≤ kappa := by
    apply (div_le_div_iff_of_pos_right hdpos).mpr
    linarith
  have hc1 : |starCoefficients x y z h 1| ≤ kappa := by
    apply le_trans (cramer_entry_bound x y z h (H/2) hd 1 _ ) hratio
    rwa [starBasis_update1]
  have hc2 : |starCoefficients x y z h 2| ≤ kappa := by
    apply le_trans (cramer_entry_bound x y z h (H/2) hd 2 _ ) hratio
    rwa [starBasis_update2]
  have kc0 : |starCoefficients x y z k 0| ≤ kappa := by
    apply le_trans (cramer_entry_bound x y z k (H/2) hd 0 _ ) hratio
    rwa [starBasis_update0]
  have kc2 : |starCoefficients x y z k 2| ≤ kappa := by
    apply le_trans (cramer_entry_bound x y z k (H/2) hd 2 _ ) hratio
    rwa [starBasis_update2]
  have hprod : |starCoefficients x y z h 0 * starCoefficients x y z k 1 -
      starCoefficients x y z h 1 * starCoefficients x y z k 0| ≤ kappa := by
    rw [star_two_connectors_identity x y z h k hd, abs_mul] at hstar
    exact (le_div_iff₀ hdpos).mpr (by nlinarith)
  have hor := two_coefficients_one_small
    (starCoefficients x y z h 0) (starCoefficients x y z k 1)
    (starCoefficients x y z h 1) (starCoefficients x y z k 0)
    kappa hkappa0 hkappa1 hc1 kc0 hprod
  rcases hor with hsmallh | hsmallk
  · have hsumcoef : |starCoefficients x y z h 0| + |starCoefficients x y z h 1| +
        |starCoefficients x y z h 2| ≤ 11/64 := by linarith
    obtain ⟨hhscalar, hminors⟩ := actual_connector_small x y z h (hu a b) (hu b c)
      (hu d e) (hu a d) hd hsumcoef
    have hw := hH [a,b,c,o,e,d]
      (allowed_wedge_word_h o a b c d e hab hbc hco heo.symm hde.symm had.symm)
    rw [anchor_wedge_h_mirrorDifference U o a b c d e (hanchor c).2 (hanchor e).1,
      hrev d e, hrev a d] at hw
    change |2*(x.s*det3 y (mirror z) (mirror h) +
      y.s*det3 x (mirror z) (mirror h) + (mirror z).s*det3 x y (mirror h) +
      (mirror h).s*det3 x y (mirror z))| ≤ H at hw
    have hsum : |x.s*det3 y (mirror z) (mirror h) +
        y.s*det3 x (mirror z) (mirror h) + (mirror z).s*det3 x y (mirror h) +
        (mirror h).s*det3 x y (mirror z)| ≤ H/2 := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hw
      linarith
    have ht1 : |x.s*det3 y (mirror z) (mirror h)| ≤ |det3 h y z| := by
      rw [det3_mirror2, det3_mirror3, neg_neg, det3_cycle h y z]
      exact scalar_det_term_bound x h y z (hu a b)
    have ht2 : |y.s*det3 x (mirror z) (mirror h)| ≤ |det3 x h z| := by
      rw [det3_mirror2, det3_mirror3, neg_neg, det3_swap23, mul_neg, abs_neg]
      exact scalar_det_term_bound y x h z (hu b c)
    have ht3 : |(mirror z).s*det3 x y (mirror h)| ≤ |det3 x y h| := by
      rw [det3_mirror3, mul_neg, abs_neg]
      exact scalar_det_term_bound (mirror z) x y h (by simpa using hu d e)
    have hm := fourterm_last_le (x.s*det3 y (mirror z) (mirror h))
      (y.s*det3 x (mirror z) (mirror h)) ((mirror z).s*det3 x y (mirror h))
      ((mirror h).s*det3 x y (mirror z))
    have hmabs : |(mirror h).s*det3 x y (mirror z)| = |h.s| * |det3 x y z| := by
      rw [abs_mul, det3_mirror3, abs_neg]
      rfl
    rw [hmabs] at hm
    have hmain := mul_le_mul_of_nonneg_right hhscalar (abs_nonneg (det3 x y z))
    nlinarith
  · have hsumcoef : |starCoefficients x y z k 0| + |starCoefficients x y z k 1| +
        |starCoefficients x y z k 2| ≤ 11/64 := by linarith
    obtain ⟨hkscalar, hminors⟩ := actual_connector_small x y z k (hu a b) (hu b c)
      (hu d e) (hu c d) hd hsumcoef
    have hw := hH [o,a,b,c,d,e]
      (allowed_wedge_word_k o a b c d e hao.symm hab hbc hcd hde heo)
    rw [anchor_wedge_k_mirrorDifference U o a b c d e (hanchor a).1 (hanchor e).2] at hw
    change |2*(x.s*det3 y k z + y.s*det3 x k z +
      k.s*det3 x y z + z.s*det3 x y k)| ≤ H at hw
    have hsum : |x.s*det3 y k z + y.s*det3 x k z +
        k.s*det3 x y z + z.s*det3 x y k| ≤ H/2 := by
      rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num] at hw
      linarith
    have ht1 : |x.s*det3 y k z| ≤ |det3 k y z| := by
      rw [det3_swap12, mul_neg, abs_neg]
      exact scalar_det_term_bound x k y z (hu a b)
    have ht2 : |y.s*det3 x k z| ≤ |det3 x k z| :=
      scalar_det_term_bound y x k z (hu b c)
    have ht4 : |z.s*det3 x y k| ≤ |det3 x y k| :=
      scalar_det_term_bound z x y k (hu d e)
    have hm := fourterm_main_le (x.s*det3 y k z) (k.s*det3 x y z)
      (y.s*det3 x k z) (z.s*det3 x y k)
    have he : x.s*det3 y k z + k.s*det3 x y z + y.s*det3 x k z + z.s*det3 x y k =
        x.s*det3 y k z + y.s*det3 x k z + k.s*det3 x y z + z.s*det3 x y k := by ring
    rw [he, abs_mul] at hm
    have hmain := mul_le_mul_of_nonneg_right hkscalar (abs_nonneg (det3 x y z))
    nlinarith

end AbphLean.GRR01.QuaternionMirror


/-! DRE14 §3.1 finite incidence adapter.  The graph argument is direct
endpoint case splitting, with exact reversal and permutation identities.
The final matching estimate is an explicit local premise, pending its
separate analytic proof; this module alone does not prove full visibility. -/
noncomputable section
namespace AbphLean.GRR01.QuaternionMirror

@[simp] lemma det3_repeat12 (x z : RQuat) : det3 x x z = 0 := by
  simp only [det3]; ring
@[simp] lemma det3_repeat13 (x y : RQuat) : det3 x y x = 0 := by
  simp only [det3]; ring
@[simp] lemma det3_repeat23 (x y : RQuat) : det3 x y y = 0 := by
  simp only [det3]; ring
@[local simp] lemma det3_one1 (x y : RQuat) : det3 oneQ x y = 0 := by simp [det3, oneQ]
@[local simp] lemma det3_one2 (x y : RQuat) : det3 x oneQ y = 0 := by simp [det3, oneQ]
@[local simp] lemma det3_one3 (x y : RQuat) : det3 x y oneQ = 0 := by simp [det3, oneQ]

lemma det3_fixed_mirror1 (x y z : RQuat) (hx : x = mirror x) : det3 x y z = 0 := by
  have he := congrArg (fun t => det3 t y z) hx
  rw [det3_mirror1] at he
  linarith
lemma det3_fixed_mirror2 (x y z : RQuat) (hy : y = mirror y) : det3 x y z = 0 := by
  have he := congrArg (fun t => det3 x t z) hy
  rw [det3_mirror2] at he
  linarith
lemma det3_fixed_mirror3 (x y z : RQuat) (hz : z = mirror z) : det3 x y z = 0 := by
  have he := congrArg (fun t => det3 x y t) hz
  rw [det3_mirror3] at he
  linarith

lemma abs_det3_swap12 (x y z : RQuat) : |det3 y x z| = |det3 x y z| := by
  rw [det3_swap12, abs_neg]
lemma abs_det3_swap23 (x y z : RQuat) : |det3 x z y| = |det3 x y z| := by
  rw [det3_swap23, abs_neg]
lemma abs_det3_cycle (x y z : RQuat) : |det3 y z x| = |det3 x y z| := by
  rw [det3_cycle]

lemma abs_det3_edge_rev1 {ι : Type*} (U : ι → ι → RQuat)
    (hrev : ∀ i j, U j i = mirror (U i j)) (a b c d e f : ι) :
    |det3 (U b a) (U c d) (U e f)| = |det3 (U a b) (U c d) (U e f)| := by
  rw [hrev a b, det3_mirror1, abs_neg]
lemma abs_det3_edge_rev2 {ι : Type*} (U : ι → ι → RQuat)
    (hrev : ∀ i j, U j i = mirror (U i j)) (a b c d e f : ι) :
    |det3 (U a b) (U d c) (U e f)| = |det3 (U a b) (U c d) (U e f)| := by
  rw [hrev c d, det3_mirror2, abs_neg]
lemma abs_det3_edge_rev3 {ι : Type*} (U : ι → ι → RQuat)
    (hrev : ∀ i j, U j i = mirror (U i j)) (a b c d e f : ι) :
    |det3 (U a b) (U c d) (U f e)| = |det3 (U a b) (U c d) (U e f)| := by
  rw [hrev e f, det3_mirror3, abs_neg]

section Patterns
variable {ι : Type*} (U : ι → ι → RQuat) (o : ι) (B : ℝ)
variable (hB : 0 ≤ B) (hrev : ∀ i j, U j i = mirror (U i j))
variable (ht : ∀ a b c, a ≠ b → b ≠ c → c ≠ a →
  |det3 (U a b) (U b c) (U c a)| ≤ B)
variable (hp : ∀ a b c d, a ≠ o → b ≠ o → c ≠ o → d ≠ o →
  a ≠ b → b ≠ c → c ≠ d → |det3 (U a b) (U b c) (U c d)| ≤ B)
variable (hs : ∀ a b c d, a ≠ o → b ≠ o → c ≠ o → d ≠ o →
  a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
  |det3 (U a b) (U a c) (U a d)| ≤ B)
variable (hw : ∀ a b c d e, a ≠ o → b ≠ o → c ≠ o → d ≠ o → e ≠ o →
  a ≠ b → a ≠ c → a ≠ d → a ≠ e → b ≠ c → b ≠ d → b ≠ e →
  c ≠ d → c ≠ e → d ≠ e → |det3 (U a b) (U b c) (U d e)| ≤ B)

include hB hrev ht hp hs hw in
/-- Any third edge alongside a directed two-edge wedge: repeated edges,
triangle, path, star, or a disjoint third edge.  Reversals keep absolute value. -/
lemma shared_edge_triple_bound (a b c d e : ι)
    (hao : a ≠ o) (hbo : b ≠ o) (hco : c ≠ o) (hdo : d ≠ o) (heo : e ≠ o)
    (hab : a ≠ b) (hbc : b ≠ c) (hde : d ≠ e) :
    |det3 (U a b) (U b c) (U d e)| ≤ B := by
  classical
  by_cases hac : a = c
  · subst c
    rw [hrev a b, det3_mirror2, det3_repeat12, neg_zero, abs_zero]
    exact hB
  have hstart (f : ι) (hfo : f ≠ o) :
      ∀ v, v = a ∨ v = b ∨ v = c → v ≠ f →
      |det3 (U a b) (U b c) (U v f)| ≤ B := by
    intro v hv hvf
    rcases hv with hv | hv | hv <;> subst v
    · by_cases hfb : f = b
      · subst f; simp only [det3_repeat13, abs_zero]; exact hB
      by_cases hfc : f = c
      · subst f
        have hb := ht a b c hab hbc (Ne.symm hac)
        rw [abs_det3_edge_rev3 U hrev a b b c a c] at hb
        exact hb
      have hb := hp f a b c hfo hao hbo hco (Ne.symm hvf) hab hbc
      rw [abs_det3_edge_rev1 U hrev a f a b b c,
        ← abs_det3_cycle (U a f) (U a b) (U b c)] at hb
      exact hb
    · by_cases hfa : f = a
      · subst f
        rw [hrev a b, det3_mirror3, det3_repeat13, neg_zero, abs_zero]
        exact hB
      by_cases hfc : f = c
      · subst f; simp only [det3_repeat23, abs_zero]; exact hB
      have hb := hs b a c f hbo hao hco hfo (Ne.symm hab) hbc hvf hac (Ne.symm hfa) (Ne.symm hfc)
      rw [abs_det3_edge_rev1 U hrev a b b c b f] at hb
      exact hb
    · by_cases hfa : f = a
      · subst f; exact ht a b c hab hbc (Ne.symm hac)
      by_cases hfb : f = b
      · subst f
        rw [hrev b c, det3_mirror3, det3_repeat23, neg_zero, abs_zero]
        exact hB
      exact hp a b c f hao hbo hco hfo hab hbc hvf
  by_cases hda : d = a
  · exact hstart e heo d (Or.inl hda) hde
  by_cases hdb : d = b
  · exact hstart e heo d (Or.inr (Or.inl hdb)) hde
  by_cases hdc : d = c
  · exact hstart e heo d (Or.inr (Or.inr hdc)) hde
  by_cases hea : e = a
  · have hb := hstart d hdo e (Or.inl hea) (Ne.symm hde)
    rw [abs_det3_edge_rev3 U hrev a b b c d e] at hb
    exact hb
  by_cases heb : e = b
  · have hb := hstart d hdo e (Or.inr (Or.inl heb)) (Ne.symm hde)
    rw [abs_det3_edge_rev3 U hrev a b b c d e] at hb
    exact hb
  by_cases hec : e = c
  · have hb := hstart d hdo e (Or.inr (Or.inr hec)) (Ne.symm hde)
    rw [abs_det3_edge_rev3 U hrev a b b c d e] at hb
    exact hb
  exact hw a b c d e hao hbo hco hdo heo hab hac (Ne.symm hda) (Ne.symm hea) hbc
    (Ne.symm hdb) (Ne.symm heb) (Ne.symm hdc) (Ne.symm hec) hde

include hB hrev ht hp hs hw in
/-- Normalize an intersecting pair by reversing one or both directed edges. -/
lemma intersecting_edge_triple_bound (a b c d e f : ι)
    (hao : a ≠ o) (hbo : b ≠ o) (hco : c ≠ o) (hdo : d ≠ o)
    (heo : e ≠ o) (hfo : f ≠ o)
    (hab : a ≠ b) (hcd : c ≠ d) (hef : e ≠ f)
    (hi : a = c ∨ a = d ∨ b = c ∨ b = d) :
    |det3 (U a b) (U c d) (U e f)| ≤ B := by
  rcases hi with hi | hi | hi | hi
  · subst c
    have hb := shared_edge_triple_bound U o B hB hrev ht hp hs hw
      b a d e f hbo hao hdo heo hfo (Ne.symm hab) hcd hef
    rw [abs_det3_edge_rev1 U hrev a b a d e f] at hb
    exact hb
  · subst d
    have hb := shared_edge_triple_bound U o B hB hrev ht hp hs hw
      b a c e f hbo hao hco heo hfo (Ne.symm hab) (Ne.symm hcd) hef
    rw [abs_det3_edge_rev1 U hrev a b a c e f,
      abs_det3_edge_rev2 U hrev a b c a e f] at hb
    exact hb
  · subst c
    exact shared_edge_triple_bound U o B hB hrev ht hp hs hw
      a b d e f hao hbo hdo heo hfo hab hcd hef
  · subst d
    have hb := shared_edge_triple_bound U o B hB hrev ht hp hs hw
      a b c e f hao hbo hco heo hfo hab (Ne.symm hcd) hef
    rw [abs_det3_edge_rev2 U hrev a b c b e f] at hb
    exact hb

variable (hm : ∀ a b c d e f, a ≠ o → b ≠ o → c ≠ o → d ≠ o → e ≠ o → f ≠ o →
  a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
  b ≠ c → b ≠ d → b ≠ e → b ≠ f → c ≠ d → c ≠ e → c ≠ f →
  d ≠ e → d ≠ f → e ≠ f → |det3 (U a b) (U c d) (U e f)| ≤ B)
variable (hanchor : ∀ i, U o i = oneQ ∧ U i o = oneQ)

include hB hrev ht hp hs hw hm hanchor in
/-- Exhaustive adapter for every directed triple, including anchors, loops,
and repeated unoriented edges.  The only nondegenerate incidence types are
exactly triangle, path, star, wedge plus disjoint edge, and matching. -/
theorem all_edge_triples_of_five_patterns (a b c d e f : ι) :
    |det3 (U a b) (U c d) (U e f)| ≤ B := by
  classical
  by_cases hao : a = o
  · subst a; rw [(hanchor b).1, det3_one1, abs_zero]; exact hB
  by_cases hbo : b = o
  · subst b; rw [(hanchor a).2, det3_one1, abs_zero]; exact hB
  by_cases hco : c = o
  · subst c; rw [(hanchor d).1, det3_one2, abs_zero]; exact hB
  by_cases hdo : d = o
  · subst d; rw [(hanchor c).2, det3_one2, abs_zero]; exact hB
  by_cases heo : e = o
  · subst e; rw [(hanchor f).1, det3_one3, abs_zero]; exact hB
  by_cases hfo : f = o
  · subst f; rw [(hanchor e).2, det3_one3, abs_zero]; exact hB
  by_cases hab : a = b
  · subst b
    rw [det3_fixed_mirror1 (U a a) (U c d) (U e f) (hrev a a), abs_zero]
    exact hB
  by_cases hcd : c = d
  · subst d
    rw [det3_fixed_mirror2 (U a b) (U c c) (U e f) (hrev c c), abs_zero]
    exact hB
  by_cases hef : e = f
  · subst f
    rw [det3_fixed_mirror3 (U a b) (U c d) (U e e) (hrev e e), abs_zero]
    exact hB
  by_cases hi12 : a = c ∨ a = d ∨ b = c ∨ b = d
  · exact intersecting_edge_triple_bound U o B hB hrev ht hp hs hw
      a b c d e f hao hbo hco hdo heo hfo hab hcd hef hi12
  by_cases hi13 : a = e ∨ a = f ∨ b = e ∨ b = f
  · have hb := intersecting_edge_triple_bound U o B hB hrev ht hp hs hw
      a b e f c d hao hbo heo hfo hco hdo hab hef hcd hi13
    rw [abs_det3_swap23] at hb
    exact hb
  by_cases hi23 : c = e ∨ c = f ∨ d = e ∨ d = f
  · have hb := intersecting_edge_triple_bound U o B hB hrev ht hp hs hw
      c d e f a b hco hdo heo hfo hao hbo hcd hef hab hi23
    rw [abs_det3_cycle] at hb
    exact hb
  have hac : a ≠ c := fun h => hi12 (Or.inl h)
  have had : a ≠ d := fun h => hi12 (Or.inr (Or.inl h))
  have hbc : b ≠ c := fun h => hi12 (Or.inr (Or.inr (Or.inl h)))
  have hbd : b ≠ d := fun h => hi12 (Or.inr (Or.inr (Or.inr h)))
  have hae : a ≠ e := fun h => hi13 (Or.inl h)
  have haf : a ≠ f := fun h => hi13 (Or.inr (Or.inl h))
  have hbe : b ≠ e := fun h => hi13 (Or.inr (Or.inr (Or.inl h)))
  have hbf : b ≠ f := fun h => hi13 (Or.inr (Or.inr (Or.inr h)))
  have hce : c ≠ e := fun h => hi23 (Or.inl h)
  have hcf : c ≠ f := fun h => hi23 (Or.inr (Or.inl h))
  have hde : d ≠ e := fun h => hi23 (Or.inr (Or.inr (Or.inl h)))
  have hdf : d ≠ f := fun h => hi23 (Or.inr (Or.inr (Or.inr h)))
  exact hm a b c d e f hao hbo hco hdo heo hfo
    hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef

end Patterns
/-- Exact DRE14 §3.1 adapter, conditional only on the separately proved
§3.5 matching estimate.  The triangle/path/star/wedge estimates are derived
from the literal word hypothesis and all their original constants are used.
No diagonal identity is added: reversal consistency forces loop vectors zero. -/
theorem visibility_of_matching_bound {ι : Type*} (U : ι → ι → RQuat)
    (H : ℝ) (o : ι) (hH0 : 0 ≤ H)
    (hu : ∀ i j, normSq (U i j) = 1)
    (hrev : ∀ i j, U j i = mirror (U i j))
    (hanchor : ∀ i, U o i = oneQ ∧ U i o = oneQ)
    (hH : MirrorBound U H)
    (hmatching : ∀ a b c d e f, a ≠ o → b ≠ o → c ≠ o → d ≠ o → e ≠ o → f ≠ o →
      a ≠ b → a ≠ c → a ≠ d → a ≠ e → a ≠ f →
      b ≠ c → b ≠ d → b ≠ e → b ≠ f → c ≠ d → c ≠ e → c ≠ f →
      d ≠ e → d ≠ f → e ≠ f →
      |det3 (U a b) (U c d) (U e f)| ≤ 49152 * H)
    (a b c d e f : ι) : |det3 (U a b) (U c d) (U e f)| ≤ 49152*H := by
  apply all_edge_triples_of_five_patterns U o (49152*H) (by positivity) hrev
    ?_ ?_ ?_ ?_ hmatching hanchor a b c d e f
  · intro a b c hab hbc hca
    have hb := triangle_visibility U H hH a b c hab hbc hca
    linarith
  · intro a b c d hao _hbo _hco hdo hab hbc hcd
    have hb := path_visibility U H hH o a b c d
      (hanchor a).1 (hanchor d).2 (Ne.symm hao) hab hbc hcd hdo
    linarith
  · intro a b c d hao hbo hco hdo hab hac had hbc hbd hcd
    have hb := star_visibility U H o a b c d hu hrev hanchor
      hao hbo hco hdo hab hac had hbc hbd hcd hH
    linarith
  · intro a b c d e hao hbo hco hdo heo hab hac had hae hbc hbd hbe hcd hce hde
    have hb := wedge_visibility U H o a b c d e hu hrev hanchor
      hao hbo hco hdo heo hab hac had hae hbc hbd hbe hcd hce hde hH
    linarith

end AbphLean.GRR01.QuaternionMirror


noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror
open GRR01.QuaternionGainDistance

/-- Coordinate determinant in the genuine primary-vector basis. -/
def coordinateDet (u v w : Fin 3 → ℝ) : ℝ :=
  u 0*v 1*w 2+u 1*v 2*w 0+u 2*v 0*w 1-
  u 0*v 2*w 1-u 1*v 0*w 2-u 2*v 1*w 0

lemma det3_of_reconstruction (x y z h k l : RQuat) (u v w : Fin 3 → ℝ)
    (hh : imag h = u 0 • imag x + u 1 • imag y + u 2 • imag z)
    (hk : imag k = v 0 • imag x + v 1 • imag y + v 2 • imag z)
    (hl : imag l = w 0 • imag x + w 1 • imag y + w 2 • imag z) :
    det3 h k l = det3 x y z * coordinateDet u v w := by
  have hh0 := congrFun hh 0; have hh1 := congrFun hh 1; have hh2 := congrFun hh 2
  have hk0 := congrFun hk 0; have hk1 := congrFun hk 1; have hk2 := congrFun hk 2
  have hl0 := congrFun hl 0; have hl1 := congrFun hl 1; have hl2 := congrFun hl 2
  simp only [imag, Fin.isValue, cons_val_zero, smul_cons, smul_eq_mul, smul_empty,
      add_cons, head_cons, tail_cons, empty_add_empty, Pi.add_apply, cons_val_one,
      cons_val] at hh0 hh1 hh2 hk0 hk1 hk2 hl0 hl1 hl2
  simp only [det3, coordinateDet]
  rw [hh0, hh1, hh2, hk0, hk1, hk2, hl0, hl1, hl2]
  ring

lemma unit_scalar_abs_ge_one_sub_normsq (h : RQuat) (hu : normSq h = 1) :
    1-‖WithLp.toLp 2 (imag h)‖^2 ≤ |h.s| := by
  have hsq : h.s^2+‖WithLp.toLp 2 (imag h)‖^2=1 := by
    rw [← vector_dot_eq_norm_sq, ← dot_eq_dotProduct]
    simpa [normSq, dot, pow_two, add_assoc] using hu
  nlinarith [sq_abs h.s, scalar_abs_le_one h hu, abs_nonneg h.s]

lemma matching_scalar_product (h k l : RQuat) (κ : ℝ)
    (hu : normSq h = 1) (ku : normSq k = 1) (lu : normSq l = 1)
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 128)
    (hn : ‖WithLp.toLp 2 (imag h)‖ ≤ 3 * κ)
    (kn : ‖WithLp.toLp 2 (imag k)‖ ≤ 3 * κ)
    (ln : ‖WithLp.toLp 2 (imag l)‖ ≤ 3 * κ) :
    1-27*κ^2 ≤ |h.s*k.s*l.s| := by
  have sh := unit_scalar_abs_ge_one_sub_normsq h hu
  have sk := unit_scalar_abs_ge_one_sub_normsq k ku
  have sl := unit_scalar_abs_ge_one_sub_normsq l lu
  have bh : 1-9*κ^2 ≤ |h.s| := by nlinarith [norm_nonneg (WithLp.toLp 2 (imag h))]
  have bk : 1-9*κ^2 ≤ |k.s| := by nlinarith [norm_nonneg (WithLp.toLp 2 (imag k))]
  have bl : 1-9*κ^2 ≤ |l.s| := by nlinarith [norm_nonneg (WithLp.toLp 2 (imag l))]
  have s0 : 0 ≤ 1-9*κ^2 := by nlinarith [sq_nonneg (κ-1/128)]
  have s1 : 1-9*κ^2 ≤ 1 := by nlinarith [sq_nonneg κ]
  have hh := scalar_abs_le_one h hu; have hk := scalar_abs_le_one k ku
  have hl := scalar_abs_le_one l lu
  have hh0 := abs_nonneg h.s; have hk0 := abs_nonneg k.s; have hl0 := abs_nonneg l.s
  rw [abs_mul, abs_mul]
  have hprod : |h.s| * |k.s| ≤ 1 := (mul_le_mul hh hk hk0 (by norm_num)).trans (by norm_num)
  have hremain : (1-|h.s|)*(1-|k.s|) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  have hremain2 : (1-|h.s| * |k.s|)*(1-|l.s|) ≥ 0 := mul_nonneg (by linarith) (by linarith)
  nlinarith

/-- Six ordered matching factors, interleaving three reference and three remaining gains. -/
def matchingFactors (x h y k z l : RQuat) : Fin 6 → RQuat := ![x,h,y,k,z,l]
/-- Coordinates of the six matching factors relative to the three reference gains. -/
def matchingCoordinates (x y z h k l : RQuat) : Fin 6 → (Fin 3 → ℝ) :=
  ![![1,0,0],starCoefficients x y z h,![0,1,0],starCoefficients x y z k,
    ![0,0,1],starCoefficients x y z l]

lemma matching_reconstruction (x y z h k l : RQuat) (hd : det3 x y z ≠ 0) (i : Fin 6) :
    imag (matchingFactors x h y k z l i) =
      matchingCoordinates x y z h k l i 0 • imag x+
      matchingCoordinates x y z h k l i 1 • imag y+
      matchingCoordinates x y z h k l i 2 • imag z := by
  fin_cases i <;>
    simp only [matchingFactors, Fin.zero_eta, Fin.isValue, cons_val_zero,
        matchingCoordinates, cons_val', cons_val_fin_one, one_smul, cons_val_one,
        zero_smul, add_zero, cons_val, Fin.mk_one, Fin.reduceFinMk, zero_add]
  all_goals exact star_reconstruction x y z _ hd

lemma matching_abs_sub_le (a b : ℝ) : |a-b|≤|a|+|b| := by
  simpa only [sub_eq_add_neg,abs_neg] using abs_add_le a (-b)

lemma small_coordinate_minor (κ a b c d : ℝ) (κ0 : 0 ≤ κ)
    (ha : |a| ≤ κ) (hb : |b| ≤ κ) (hc : |c| ≤ κ) (hd : |d| ≤ κ) :
    |a*b-c*d|≤2*κ^2 := by
  calc
    _ ≤ |a*b|+|c*d| := matching_abs_sub_le _ _
    _ ≤ κ*κ+κ*κ := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul ha hb (abs_nonneg b) κ0)
        (mul_le_mul hc hd (abs_nonneg d) κ0)
    _ = _ := by ring

lemma small_coordinate_det (κ : ℝ) (u v w : Fin 3 → ℝ) (κ0 : 0 ≤ κ)
    (hu : ∀ i, |u i| ≤ κ) (hv : ∀ i, |v i| ≤ κ) (hw : ∀ i, |w i| ≤ κ) :
    |coordinateDet u v w|≤6*κ^3 := by
  have hb (i j : Fin 3) : |v i*w j-v j*w i|≤2*κ^2 :=
    small_coordinate_minor κ (v i) (w j) (v j) (w i) κ0 (hv i) (hw j) (hv j) (hw i)
  have ht (a : ℝ) (i j t : Fin 3) (ha : |a|≤κ) :
      |a*(v i*w j-v j*w i)|≤2*κ^3 := by
    rw [abs_mul]
    calc
      _ ≤ κ*(2*κ^2) := mul_le_mul ha (hb i j) (abs_nonneg _) κ0
      _ = _ := by ring
  have he : coordinateDet u v w = u 0*(v 1*w 2-v 2*w 1)-
      u 1*(v 0*w 2-v 2*w 0)+u 2*(v 0*w 1-v 1*w 0) := by
    unfold coordinateDet; ring
  rw [he]
  calc
    _ ≤ |u 0*(v 1*w 2-v 2*w 1)-u 1*(v 0*w 2-v 2*w 0)|+
        |u 2*(v 0*w 1-v 1*w 0)| := abs_add_le _ _
    _ ≤ (|u 0*(v 1*w 2-v 2*w 1)|+|u 1*(v 0*w 2-v 2*w 0)|)+
        |u 2*(v 0*w 1-v 1*w 0)| := add_le_add (matching_abs_sub_le _ _) le_rfl
    _ ≤ (2*κ^3+2*κ^3)+2*κ^3 := by
      exact add_le_add (add_le_add (ht (u 0) 1 2 0 (hu 0))
        (ht (u 1) 0 2 0 (hu 1))) (ht (u 2) 0 1 0 (hu 2))
    _ = _ := by ring

/-- One of the twenty oriented triples formed from six imaginary matching factors. -/
def matchingTriple (p : Fin 6 → RQuat) : Fin 20 → ℝ :=
  ![det3 (p 0) (p 1) (p 2),
    det3 (p 0) (p 1) (p 3),
    det3 (p 0) (p 1) (p 4),
    det3 (p 0) (p 1) (p 5),
    det3 (p 0) (p 2) (p 3),
    det3 (p 0) (p 2) (p 4),
    det3 (p 0) (p 2) (p 5),
    det3 (p 0) (p 3) (p 4),
    det3 (p 0) (p 3) (p 5),
    det3 (p 0) (p 4) (p 5),
    det3 (p 1) (p 2) (p 3),
    det3 (p 1) (p 2) (p 4),
    det3 (p 1) (p 2) (p 5),
    det3 (p 1) (p 3) (p 4),
    det3 (p 1) (p 3) (p 5),
    det3 (p 1) (p 4) (p 5),
    det3 (p 2) (p 3) (p 4),
    det3 (p 2) (p 3) (p 5),
    det3 (p 2) (p 4) (p 5),
    det3 (p 3) (p 4) (p 5)]

/-- Table mapping each of the twenty matching triples to three distinct factor positions. -/
def matchingTripleIndices : Fin 20 → Fin 6 × Fin 6 × Fin 6 :=
  ![(0,1,2),(0,1,3),(0,1,4),(0,1,5),(0,2,3),(0,2,4),(0,2,5),(0,3,4),(0,3,5),(0,4,5),
      (1,2,3),(1,2,4),(1,2,5),(1,3,4),(1,3,5),(1,4,5),(2,3,4),(2,3,5),(2,4,5),(3,4,5)]

/-- Six coordinate vectors obtained from the three basis columns and the three free
matching vectors. -/
def abstractMatchingCoordinates (h k l : Fin 3 → ℝ) : Fin 6 → (Fin 3 → ℝ) :=
  ![![1,0,0],h,![0,1,0],k,![0,0,1],l]

theorem abstract_matching_nonprincipal (h k l : Fin 3 → ℝ) (κ : ℝ)
    (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 128)
    (hh : ∀ a, |h a| ≤ κ) (hk : ∀ a, |k a| ≤ κ) (hl : ∀ a, |l a| ≤ κ)
    (i : Fin 20) (hi : i ≠ 5) :
    |coordinateDet (abstractMatchingCoordinates h k l (matchingTripleIndices i).1)
      (abstractMatchingCoordinates h k l (matchingTripleIndices i).2.1)
      (abstractMatchingCoordinates h k l (matchingTripleIndices i).2.2)| ≤ κ := by
  have htwo : 2*κ^2≤κ := by nlinarith [sq_nonneg (κ-1/128)]
  have hthree : 6*κ^3≤κ := by
    have hsq : κ^2≤(1/128)^2 := by nlinarith [sq_nonneg (κ-1/128)]
    nlinarith [mul_le_mul_of_nonneg_left hsq κ0]
  fin_cases i
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.zero_eta, cons_val_zero, cons_val', cons_val_fin_one,
      cons_val_one, one_mul, cons_val, mul_zero, zero_mul, add_zero, mul_one, zero_sub,
      sub_zero, abs_neg, ge_iff_le]
    simpa only [sub_self, abs_neg] using hh 2
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.mk_one, cons_val_one, cons_val_zero, cons_val', cons_val_fin_one,
      one_mul, cons_val, zero_mul, add_zero, sub_zero, ge_iff_le]
    exact (small_coordinate_minor κ _ _ _ _ κ0 (hh 1) (hk 2) (hh 2) (hk 1)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, one_mul, mul_one, zero_mul, mul_zero, add_zero,
      sub_zero, ge_iff_le]
    simpa only [sub_self, abs_neg] using hh 1
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, one_mul, zero_mul, add_zero, sub_zero, ge_iff_le]
    exact (small_coordinate_minor κ _ _ _ _ κ0 (hh 1) (hl 2) (hh 2) (hl 1)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_one, one_mul, mul_zero, zero_mul, add_zero,
      sub_zero, ge_iff_le]
    simpa only [sub_self, abs_neg] using hk 2
  · exact False.elim (hi rfl)
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_one, one_mul, mul_zero, zero_mul, add_zero,
      sub_zero, ge_iff_le]
    simpa only [sub_self, abs_neg] using hl 2
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, one_mul, mul_one, zero_mul, mul_zero, add_zero,
      sub_zero, ge_iff_le]
    simpa only [sub_self, abs_neg] using hk 1
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, one_mul, zero_mul, add_zero, sub_zero, ge_iff_le]
    exact (small_coordinate_minor κ _ _ _ _ κ0 (hk 1) (hl 2) (hk 2) (hl 1)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_zero, zero_mul, mul_one, add_zero, one_mul,
      zero_sub, sub_zero, abs_neg, ge_iff_le]
    simpa only [sub_self, abs_neg] using hl 1
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_one, mul_zero, zero_mul, add_zero, sub_zero,
      ge_iff_le]
    exact (small_coordinate_minor κ _ _ _ _ κ0 (hh 0) (hk 2) (hh 2) (hk 0)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_one, mul_zero, add_zero, sub_zero, ge_iff_le]
    simpa only [sub_self, abs_neg] using hh 0
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_one, mul_zero, zero_mul, add_zero, sub_zero,
      ge_iff_le]
    exact (small_coordinate_minor κ _ _ _ _ κ0 (hh 0) (hl 2) (hh 2) (hl 0)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_one, mul_zero, add_zero, sub_zero, ge_iff_le]
    exact (small_coordinate_minor κ _ _ _ _ κ0 (hh 0) (hk 1) (hh 1) (hk 0)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, ge_iff_le]
    change |coordinateDet (h) (k)
      (l)|≤κ
    exact (small_coordinate_det κ _ _ _ κ0 hh hk hl).trans hthree
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_zero, zero_mul, mul_one, zero_add, add_zero,
      sub_zero, ge_iff_le]
    first
      | simpa only [abs_neg, sub_eq_add_neg, neg_add_rev, neg_sub] using
          (small_coordinate_minor κ _ _ _ _ κ0 (hh 0) (hl 1) (hh 1) (hl 0)).trans htwo
      | simpa only [abs_neg, sub_eq_add_neg, neg_add_rev, neg_sub] using
          (small_coordinate_minor κ _ _ _ _ κ0 (hh 1) (hl 0) (hh 0) (hl 1)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, zero_mul, mul_one, one_mul, mul_zero, add_zero,
      sub_self, zero_sub, sub_zero, abs_neg, ge_iff_le]
    simpa only [sub_self, abs_neg] using hk 0
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, zero_mul, one_mul, zero_add, add_zero, sub_zero,
      ge_iff_le]
    first
      | simpa only [abs_neg, sub_eq_add_neg, neg_add_rev, neg_sub] using
          (small_coordinate_minor κ _ _ _ _ κ0 (hk 0) (hl 2) (hk 2) (hl 0)).trans htwo
      | simpa only [abs_neg, sub_eq_add_neg, neg_add_rev, neg_sub] using
          (small_coordinate_minor κ _ _ _ _ κ0 (hk 2) (hl 0) (hk 0) (hl 2)).trans htwo
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_zero, zero_mul, mul_one, one_mul, zero_add,
      add_zero, sub_zero, ge_iff_le]
    simpa only [sub_self, abs_neg] using hl 0
  · simp only [coordinateDet, abstractMatchingCoordinates, matchingTripleIndices,
      Fin.isValue, Fin.reduceFinMk, cons_val, cons_val', cons_val_zero,
      cons_val_fin_one, cons_val_one, mul_zero, zero_mul, mul_one, zero_add, add_zero,
      sub_zero, ge_iff_le]
    first
      | simpa only [abs_neg, sub_eq_add_neg, neg_add_rev, neg_sub] using
          (small_coordinate_minor κ _ _ _ _ κ0 (hk 0) (hl 1) (hk 1) (hl 0)).trans htwo
      | simpa only [abs_neg, sub_eq_add_neg, neg_add_rev, neg_sub] using
          (small_coordinate_minor κ _ _ _ _ κ0 (hk 1) (hl 0) (hk 0) (hl 1)).trans htwo



private lemma matchingTripleIndices_spec (p : Fin 6 → RQuat) (i : Fin 20) :
    matchingTriple p i = det3 (p (matchingTripleIndices i).1)
      (p (matchingTripleIndices i).2.1) (p (matchingTripleIndices i).2.2) := by
  fin_cases i <;> rfl

theorem matching_nonprincipal_triples (x y z h k l : RQuat) (κ : ℝ)
    (hd : det3 x y z ≠ 0) (κ0 : 0 ≤ κ) (κ1 : κ ≤ 1 / 128)
    (hh : ∀ i, |starCoefficients x y z h i| ≤ κ)
    (hk : ∀ i, |starCoefficients x y z k i| ≤ κ)
    (hl : ∀ i, |starCoefficients x y z l i| ≤ κ) :
    ∀ i : Fin 20, i≠5 → |matchingTriple (matchingFactors x h y k z l) i|≤κ*|det3 x y z| := by
  have hid (i j n : Fin 6) :
      det3 (matchingFactors x h y k z l i) (matchingFactors x h y k z l j)
        (matchingFactors x h y k z l n) = det3 x y z *
        coordinateDet (matchingCoordinates x y z h k l i)
          (matchingCoordinates x y z h k l j) (matchingCoordinates x y z h k l n) :=
    det3_of_reconstruction x y z _ _ _ _ _ _
      (matching_reconstruction x y z h k l hd i)
      (matching_reconstruction x y z h k l hd j)
      (matching_reconstruction x y z h k l hd n)
  intro i hi
  rw [matchingTripleIndices_spec,hid,abs_mul,mul_comm |det3 x y z|]
  exact mul_le_mul_of_nonneg_right
    (abstract_matching_nonprincipal _ _ _ κ κ0 κ1 hh hk hl i hi)
    (abs_nonneg _)

lemma matching_det_prod_le (B D : ℝ) (a : List ℝ) (hD : |D| ≤ B)
    (ha : ∀ t ∈ a, |t| ≤ 1) : |D*a.prod|≤B := by
  rw [abs_mul]
  calc
    _ ≤ |D| * 1 := mul_le_mul_of_nonneg_left (list_abs_prod_le_one a ha) (abs_nonneg D)
    _ ≤ B := by simpa using hD

/-- A determinant keeps its bound after multiplication by three unit-bounded factors. -/
private lemma matching_det_prod_three_le {B D a b c : ℝ}
    (hD : |D| ≤ B) (ha : |a| ≤ 1) (hb : |b| ≤ 1) (hc : |c| ≤ 1) :
    |D * ([a, b, c] : List ℝ).prod| ≤ B := by
  refine matching_det_prod_le B D [a, b, c] hD ?_
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc

/-- A determinant keeps its bound after multiplication by two unit-bounded factors. -/
private lemma matching_det_prod_two_le {B D a b : ℝ}
    (hD : |D| ≤ B) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |D * ([a, b] : List ℝ).prod| ≤ B := by
  refine matching_det_prod_le B D [a, b] hD ?_
  intro t ht
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at ht
  rcases ht with rfl | rfl
  · exact ha
  · exact hb

/-- Exact Fin44 extraction: only term 5 uses the primary determinant. -/
lemma matching_odd_nonprincipal (p : Fin 6 → RQuat) (B : ℝ)
    (hp : ∀ i, normSq (p i) = 1)
    (ht : ∀ i : Fin 20, i≠5 → |matchingTriple p i|≤B) :
    ∀ i : Fin 44, i≠5 → |oddTerm p i|≤B := by
  have hs (i : Fin 6) : |(p i).s|≤1 := scalar_abs_le_one _ (hp i)
  have hd (i j : Fin 6) : |dot (p i) (p j)|≤1 := dot_abs_le_one_unit _ _ (hp i) (hp j)
  intro i hi
  fin_cases i
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 0 (by decide)) (hs 3) (hs 4) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 1 (by decide)) (hs 2) (hs 4) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 2 (by decide)) (hs 2) (hs 3) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 3 (by decide)) (hs 2) (hs 3) (hs 4)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 4 (by decide)) (hs 1) (hs 4) (hs 5)
  · exact False.elim (hi rfl)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 6 (by decide)) (hs 1) (hs 3) (hs 4)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 7 (by decide)) (hs 1) (hs 2) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 8 (by decide)) (hs 1) (hs 2) (hs 4)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 9 (by decide)) (hs 1) (hs 2) (hs 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 10 (by decide)) (hs 0) (hs 4) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 11 (by decide)) (hs 0) (hs 3) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 12 (by decide)) (hs 0) (hs 3) (hs 4)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 13 (by decide)) (hs 0) (hs 2) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 14 (by decide)) (hs 0) (hs 2) (hs 4)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 15 (by decide)) (hs 0) (hs 2) (hs 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 16 (by decide)) (hs 0) (hs 1) (hs 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 17 (by decide)) (hs 0) (hs 1) (hs 4)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 18 (by decide)) (hs 0) (hs 1) (hs 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_three_le (ht 19 (by decide)) (hs 0) (hs 1) (hs 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 0 (by decide)) (hs 5) (hd 3 4)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 16 (by decide)) (hs 5) (hd 0 1)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 13 (by decide)) (hs 5) (hd 0 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 7 (by decide)) (hs 5) (hd 1 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 0 (by decide)) (hs 4) (hd 3 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 17 (by decide)) (hs 4) (hd 0 1)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 14 (by decide)) (hs 4) (hd 0 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 8 (by decide)) (hs 4) (hd 1 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 0 (by decide)) (hs 3) (hd 4 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 18 (by decide)) (hs 3) (hd 0 1)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 15 (by decide)) (hs 3) (hd 0 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 9 (by decide)) (hs 3) (hd 1 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 1 (by decide)) (hs 2) (hd 4 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 19 (by decide)) (hs 2) (hd 0 1)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 15 (by decide)) (hs 2) (hd 0 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 9 (by decide)) (hs 2) (hd 1 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 4 (by decide)) (hs 1) (hd 4 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 19 (by decide)) (hs 1) (hd 0 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 18 (by decide)) (hs 1) (hd 0 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 9 (by decide)) (hs 1) (hd 2 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 10 (by decide)) (hs 0) (hd 4 5)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 19 (by decide)) (hs 0) (hd 1 2)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 18 (by decide)) (hs 0) (hd 1 3)
  · simpa [oddTerm, matchingTriple] using
      matching_det_prod_two_le (ht 15 (by decide)) (hs 0) (hd 2 3)

lemma matching_odd_principal_le (p : Fin 6 → RQuat) (B : ℝ)
    (hp : ∀ i, normSq (p i) = 1)
    (ht : ∀ i : Fin 20, i≠5 → |matchingTriple p i|≤B) :
    |oddTerm p 5|≤|odd6 p|+43*B := by
  classical
  have ht44 := matching_odd_nonprincipal p B hp ht
  have hsum : (∑ i∈Finset.univ.erase (5 : Fin 44), oddTerm p i)+oddTerm p 5 = odd6 p := by
    unfold odd6
    exact Finset.sum_erase_add _ _ (Finset.mem_univ _)
  have habs : |∑ i∈Finset.univ.erase (5 : Fin 44), oddTerm p i|≤43*B := by
    calc
      _ ≤ ∑ i∈Finset.univ.erase (5 : Fin 44), |oddTerm p i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i∈Finset.univ.erase (5 : Fin 44), B := by
        apply Finset.sum_le_sum
        intro i hi
        exact ht44 i (Finset.mem_erase.mp hi).1
      _ = 43*B := by simp
  have he : oddTerm p 5=odd6 p-(∑ i∈Finset.univ.erase (5 : Fin 44), oddTerm p i) := by linarith
  rw [he]
  exact (matching_abs_sub_le _ _).trans (by linarith)

lemma allowed_matching_cycle {ι : Type*} (a b c d e f : ι)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hde : d ≠ e) (hef : e ≠ f) (hfa : f ≠ a) :
    AllowedCycle [a,b,c,d,e,f] := by
  simp [AllowedCycle,List.isChain_cons_cons,hab,hbc,hcd,hde,hef,hfa]

lemma matching_cycle_mirrorDifference {ι : Type*} (U : ι → ι → RQuat) (a b c d e f : ι) :
    mirrorDifference U [a,b,c,d,e,f] =
      2*odd6 (matchingFactors (U a b) (U b c) (U c d) (U d e) (U e f) (U f a)) := by
  have heval (V : ι → ι → RQuat) : closedWordMatrix V [a,b,c,d,e,f] =
      sixMatrix (matchingFactors (V a b) (V b c) (V c d) (V d e) (V e f) (V f a)) := by
    simp [closedWordMatrix,chainMatrix,sixMatrix,matchingFactors,mul_assoc]
  unfold mirrorDifference
  rw [heval U, heval (mirrorGain U), six_halfTrace, six_halfTrace]
  have hm : matchingFactors ((mirrorGain U) a b) ((mirrorGain U) b c)
      ((mirrorGain U) c d) ((mirrorGain U) d e) ((mirrorGain U) e f) ((mirrorGain U) f a) =
      fun i => mirror (matchingFactors (U a b) (U b c) (U c d) (U d e) (U e f) (U f a) i) := by
    funext i; fin_cases i <;> simp [matchingFactors,mirrorGain]
  rw [hm]
  exact six_odd_identity _

/-- DRE14 §3.5 with its original 49152. Connector bounds are derived from
actual path/wedge words; no determinant, coordinate or word-success promise is supplied. -/
theorem matching_visibility {ι : Type*} (U : ι → ι → RQuat) (H : ℝ) (o a b c d e f : ι)
    (hu : ∀ i j, normSq (U i j) = 1)
    (hrev : ∀ i j, U j i = mirror (U i j))
    (hanchor : ∀ i, U o i = oneQ ∧ U i o = oneQ)
    (hao : a ≠ o) (hbo : b ≠ o) (hco : c ≠ o) (hdo : d ≠ o) (heo : e ≠ o) (hfo : f ≠ o)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f)
        (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
        (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e)
            (hdf : d ≠ f) (hef : e ≠ f)
    (hH : MirrorBound U H) : |det3 (U a b) (U c d) (U e f)|≤49152*H := by
  let x := U a b; let y := U c d; let z := U e f
  let h := U b c; let k := U d e; let l := U f a
  have hpabc : |det3 x h y|≤H/2 :=
    path_visibility U H hH o a b c d (hanchor a).1 (hanchor d).2
      hao.symm hab hbc hcd hdo
  have hH0 : 0≤H := by linarith [abs_nonneg (det3 x h y)]
  let B := 384*H
  have hB0 : 0≤B := by dsimp [B]; linarith
  have hh0 : |det3 h y z|≤B := by
    have hw := wedge_visibility U H o b c d e f hu hrev hanchor
      hbo hco hdo heo hfo
      hbc hbd hbe hbf hcd hce hcf hde hdf hef hH
    exact hw
  have hh1 : |det3 x h z|≤B := by
    have hw := wedge_visibility U H o a b c e f hu hrev hanchor
      hao hbo hco heo hfo
      hab hac hae haf hbc hbe hbf hce hcf hef hH
    exact hw
  have hk1 : |det3 x k z|≤B := by
    have hw := wedge_visibility U H o d e f a b hu hrev hanchor
      hdo heo hfo hao hbo
      hde hdf had.symm hbd.symm hef hae.symm hbe.symm haf.symm hbf.symm hab hH
    rw [det3_cycle] at hw
    exact hw
  have hk2 : |det3 x y k|≤B := by
    have hw := wedge_visibility U H o c d e a b hu hrev hanchor
      hco hdo heo hao hbo
      hcd hce hac.symm hbc.symm hde had.symm hbd.symm hae.symm hbe.symm hab hH
    rw [det3_cycle] at hw
    exact hw
  have hl0 : |det3 l y z|≤B := by
    have hw := wedge_visibility U H o e f a c d hu hrev hanchor
      heo hfo hao hco hdo
      hef hae.symm hce.symm hde.symm haf.symm hcf.symm hdf.symm hac had hcd hH
    rw [← det3_cycle] at hw
    exact hw
  have hl2 : |det3 x y l|≤B := by
    have hw := wedge_visibility U H o f a b c d hu hrev hanchor
      hfo hao hbo hco hdo
      haf.symm hbf.symm hcf.symm hdf.symm hab hac had hbc hbd hcd hH
    rw [← det3_cycle] at hw
    exact hw
  have hh2 : |det3 x y h|≤B := by
    rw [det3_swap23,abs_neg]
    dsimp [B]; linarith
  have hk0 : |det3 k y z|≤B := by
    have hp := path_visibility U H hH o c d e f (hanchor c).1 (hanchor f).2
      hco.symm hcd hde hef hfo
    rw [det3_swap12,abs_neg]
    dsimp [B]; linarith
  have hl1 : |det3 x l z|≤B := by
    have hp := path_visibility U H hH o e f a b (hanchor e).1 (hanchor b).2
      heo.symm hef haf.symm hab hbo
    rw [← det3_cycle,det3_swap12,abs_neg] at hp
    dsimp [B]; linarith
  by_cases hsmall : |det3 x y z|≤49152*H
  · exact hsmall
  have hlarge : 49152*H < |det3 x y z| := lt_of_not_ge hsmall
  have hdpos : 0 < |det3 x y z| := by linarith
  have hd : det3 x y z≠0 := abs_pos.mp hdpos
  let κ := B/|det3 x y z|
  have κ0 : 0≤κ := div_nonneg hB0 (abs_nonneg _)
  have κ1 : κ≤1/128 := by
    apply (div_le_iff₀ hdpos).mpr
    dsimp [B]; linarith
  have hratio : κ*|det3 x y z|=B := by
    dsimp [κ]
    exact div_mul_cancel₀ B (ne_of_gt hdpos)
  have hc : ∀ i, |starCoefficients x y z h i|≤κ :=
    star_cramer_entry_bound x y z h B hd hh0 hh1 hh2
  have kc : ∀ i, |starCoefficients x y z k i|≤κ :=
    star_cramer_entry_bound x y z k B hd hk0 hk1 hk2
  have lc : ∀ i, |starCoefficients x y z l i|≤κ :=
    star_cramer_entry_bound x y z l B hd hl0 hl1 hl2
  have hn : ‖WithLp.toLp 2 (imag h)‖≤3*κ := by
    have hb := star_reconstruction_norm_le_sum x y z h (hu a b) (hu c d) (hu e f) hd
    linarith [hc 0,hc 1,hc 2]
  have kn : ‖WithLp.toLp 2 (imag k)‖≤3*κ := by
    have hb := star_reconstruction_norm_le_sum x y z k (hu a b) (hu c d) (hu e f) hd
    linarith [kc 0,kc 1,kc 2]
  have ln : ‖WithLp.toLp 2 (imag l)‖≤3*κ := by
    have hb := star_reconstruction_norm_le_sum x y z l (hu a b) (hu c d) (hu e f) hd
    linarith [lc 0,lc 1,lc 2]
  have hs := matching_scalar_product h k l κ (hu b c) (hu d e) (hu f a) κ0 κ1 hn kn ln
  let p := matchingFactors x h y k z l
  have pu : ∀ i, normSq (p i)=1 := by
    intro i; fin_cases i <;> simp [p,matchingFactors,x,y,z,h,k,l,hu]
  have ht : ∀ i : Fin 20, i≠5 → |matchingTriple p i|≤B := by
    intro i hi
    have ht := matching_nonprincipal_triples x y z h k l κ hd κ0 κ1 hc kc lc i hi
    rwa [hratio] at ht
  have hmain := matching_odd_principal_le p B pu ht
  have hprincipal : |oddTerm p 5|=|det3 x y z| * |h.s*k.s*l.s| := by
    simp [p,oddTerm,matchingFactors,abs_mul,mul_assoc]
  have hmainlow : (1-27*κ^2)*|det3 x y z|≤|oddTerm p 5| := by
    rw [hprincipal,mul_comm |det3 x y z|]
    exact mul_le_mul_of_nonneg_right hs (abs_nonneg _)
  have hw := hH [a,b,c,d,e,f]
    (allowed_matching_cycle a b c d e f hab hbc hcd hde hef haf.symm)
  rw [matching_cycle_mirrorDifference] at hw
  change |2*odd6 p|≤H at hw
  rw [abs_mul,show |(2 : ℝ)|=2 by norm_num] at hw
  have hsq : κ^2≤(1/128 : ℝ)^2 := by nlinarith [sq_nonneg (κ-1/128)]
  have hnum : 43*κ+27*κ^2<1/2 := by nlinarith
  have hg : 0 < |det3 x y z| * (1/2-(43*κ+27*κ^2)) :=
    mul_pos hdpos (by linarith)
  rw [← hratio] at hmain
  nlinarith

end AbphLean.GRR01.QuaternionMirror


noncomputable section
open Matrix
namespace AbphLean.GRR01.QuaternionMirror
/-- Quantitative source short-walk bound with every incidence branch filled. -/
theorem quantitative_short_walk_visibility {ι : Type*} (U : ι → ι → RQuat)
    (H : ℝ) (o : ι) (hH0 : 0 ≤ H)
    (hu : ∀ i j, normSq (U i j) = 1)
    (hrev : ∀ i j, U j i = mirror (U i j))
    (hanchor : ∀ i, U o i = oneQ ∧ U i o = oneQ) (hH : MirrorBound U H)
    (a b c d e f : ι) : |det3 (U a b) (U c d) (U e f)| ≤ 49152*H := by
  apply visibility_of_matching_bound U H o hH0 hu hrev hanchor hH ?_ a b c d e f
  intro a b c d e f hao hbo hco hdo heo hfo
    hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef
  exact matching_visibility U H o a b c d e f hu hrev hanchor
    hao hbo hco hdo heo hfo hab hac had hae haf hbc hbd hbe hbf hcd hce hcf hde hdf hef hH

end AbphLean.GRR01.QuaternionMirror




noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength
open AbphLean.GRR01.QuaternionMirror
open AbphLean.GRR01.PhysicalWordAcquisition
  (SignedGain allowed_list_native_encoding closedWordMatrix_eq_holonomy wordList)
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback

private theorem upper_witness_lt {k : ℕ} {i j : Fin (k + 1)}
    (h : ∃ e : NonanchorId k, edgeL e = i ∧ edgeR e = j) : i<j := by
  obtain ⟨a,hl,hr⟩ := h
  simpa only [hl,hr] using edgeL_lt_edgeR a

theorem labelledGain_reverse_exact {k : ℕ} (U : NonanchorId k → RQuat) (i j : Fin (k + 1)) :
    labelledGain U j i = mirror (labelledGain U i j) := by
  classical
  by_cases hf : ∃ e : NonanchorId k, edgeL e=i ∧ edgeR e=j
  · have hr : ¬∃ e : NonanchorId k, edgeL e=j ∧ edgeR e=i :=
      fun h => lt_asymm (upper_witness_lt hf) (upper_witness_lt h)
    simp only [labelledGain,dite_eq_right hr,dite_eq_left hf]
  · by_cases hr : ∃ e : NonanchorId k, edgeL e=j ∧ edgeR e=i
    · simp only [labelledGain,dite_eq_left hr,dite_eq_right hf,mirror_mirror]
    · simp only [labelledGain,dite_eq_right hr,dite_eq_right hf,mirror_oneQ]

theorem labelledGain_anchor_exact {k : ℕ} (U : NonanchorId k → RQuat) (i : Fin (k + 1)) :
    labelledGain U 0 i = oneQ ∧ labelledGain U i 0 = oneQ := by
  classical
  have hF : ¬∃ e : NonanchorId k, edgeL e=0 ∧ edgeR e=i :=
    fun ⟨e,h,_⟩ => edgeL_ne_zero e h
  have hR : ¬∃ e : NonanchorId k, edgeL e=i ∧ edgeR e=0 :=
    fun ⟨e,_,h⟩ => edgeR_ne_zero e h
  simp only [labelledGain,dite_eq_right hF,dite_eq_right hR,and_self]

theorem labelledGain_actual_edge {k : ℕ} (U : NonanchorId k → RQuat) (i : NonanchorId k) :
    labelledGain U (edgeL i) (edgeR i) = U i := by
  classical
  have hi : ∃ a : NonanchorId k, edgeL a=edgeL i ∧ edgeR a=edgeR i := ⟨i,rfl,rfl⟩
  obtain ⟨hl,hr⟩ := Classical.choose_spec hi
  have hEq := edge_endpoints_injective (Prod.ext hl hr)
  rw [labelledGain,dite_eq_left hi,hEq]

theorem labelledGain_unit_exact {k : ℕ} (U : NonanchorId k → RQuat) (hU : ∀ i, normSq (U i) = 1)
    (i j : Fin (k + 1)) : normSq (labelledGain U i j)=1 := by
  rw [← signedLabel_eval]
  exact SignedGain.unit U hU _

theorem candidate_wordlist_mirror_difference {k : ℕ} (U : NonanchorId k
    → RQuat) (w : CandidateWord k) :
    mirrorDifference (labelledGain U) (wordList w.2) = w.oddPart U := by
  have hm : mirrorGain (labelledGain U) = labelledGain (fun i => mirror (U i)) := by
    funext i j
    exact (labelledGain_mirror U i j).symm
  simp only [mirrorDifference,CandidateWord.oddPart,predictedTraceDifference,
    CandidateWord.predictedTrace,predictedTraceFromSlots,wordTrace,wordHolonomy,
    closedWordMatrix_eq_holonomy,hm,halfTrace]

/-- Exhaustive finite predicted maximum really bounds every allowed closed
    list in the five-pattern visibility argument, with cyclic repetitions
    interpreted as the same labelled readings. -/
theorem actual_candidate_maximum_closed_bound {k : ℕ} (U : NonanchorId k → RQuat) :
    MirrorBound (labelledGain U) ((maximumCandidateWord U).separation U) := by
  classical
  intro l hl
  obtain ⟨s,z,hz,hword⟩ := allowed_list_native_encoding l hl
  let w : CandidateWord k := ⟨s,z⟩
  have hw : w.admissible := hz
  have he := maximum_candidate_word_spec U w
  rw [← hword]
  change |mirrorDifference (labelledGain U) (wordList w.2)| ≤ _
  rw [candidate_wordlist_mirror_difference U w]
  simpa only [CandidateWord.separation,ite_eq_left hw] using he

private theorem candidate_word_separation_nonneg {k : ℕ} (U : NonanchorId k → RQuat)
    (w : CandidateWord k) : 0 ≤ w.separation U := by
  classical
  unfold CandidateWord.separation
  split_ifs <;> positivity

namespace NativeMenu.BaseTranscript
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- The literal source visibility constant for the actual normalized,
    positive-pivot measured candidate, authenticated against the actual
    finite selector maximum rather than a different word family. -/
theorem actual_candidate_visibility (R : S.BaseTranscript) (hg : normalizationGate S) :
    maximumVolume R.normalizedImagFactor/49152 ≤
      (maximumCandidateWord (searchPositiveGains R.normalizedCandidate)).separation
        (searchPositiveGains R.normalizedCandidate) := by
  let C := searchPositiveGains R.normalizedCandidate
  let t := R.selectedPivotTuple hg.1
  let U := labelledGain C
  let H := (maximumCandidateWord C).separation C
  have hK := quantitative_short_walk_visibility U H 0 (candidate_word_separation_nonneg C _)
    (labelledGain_unit_exact C (R.positive_chart_units hg).2)
    (labelledGain_reverse_exact C) (labelledGain_anchor_exact C)
    (actual_candidate_maximum_closed_bound C)
    (edgeL (t 0)) (edgeR (t 0)) (edgeL (t 1)) (edgeR (t 1)) (edgeL (t 2)) (edgeR (t 2))
  have hx : det3 (U (edgeL (t 0)) (edgeR (t 0))) (U (edgeL (t 1)) (edgeR (t 1)))
      (U (edgeL (t 2)) (edgeR (t 2))) = maximumVolume R.normalizedImagFactor := by
    unfold U
    simp only [labelledGain_actual_edge,det3_search_pivot]
    have ht : (![t 0,t 1,t 2] : Fin 3 → NonanchorId k) = t := by
      funext i
      fin_cases i <;> rfl
    rw [ht]
    change (pivot (searchVectorFactor (searchPositiveGains R.normalizedCandidate)) t).det = _
    rw [R.observed_positive_vector_factor]
    exact (R.measured_positive_pivot_spec hg).1
  rw [hx,abs_of_nonneg (maximumVolume_nonneg _)] at hK
  exact (div_le_iff₀ (by norm_num : (0 : ℝ)<49152)).mpr (by simpa only [mul_comm] using hK)


/-- The absence of a selected word, once the relative gates pass, is exactly
    failure of the observed contrast bound; it cannot conceal an extra read. -/
theorem no_selection_contrast_bound (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate)
    (hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
        = none) :
    (maximumCandidateWord (searchPositiveGains R.normalizedCandidate)).separation
      (searchPositiveGains R.normalizedCandidate)
          ≤ selectorThreshold S.noiseBudget R.normalizedCandidate := by
  by_contra h
  have hc := lt_of_not_ge h
  have hr := R.raw_selector_relative_gate_exact.mpr ⟨hg,hRel⟩
  have hs := candidate_selector_picks_maximum _ S.noiseBudget_nonneg _ hr hc
  rw [R.raw_selector_selects_candidate] at hnone
  rw [hnone] at hs
  contradiction

/-- Exact numerical split on the actual failed measured contrast gate.
    The latter branch still needs the singular-volume bridge to turn it into
    an s bound; it does not claim the final physical uniform error. -/
theorem failed_actual_orientation_dichotomy (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate)
    (hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
        = none) :
    R.empiricalFallbackScale^2 ≤ 12884901891*gainBudget S ∨
      maximumVolume R.normalizedImagFactor ≤ 4*49152*(S.noiseBudget+306*gainBudget S) := by
  have hB := (R.actual_candidate_visibility hg).trans (R.no_selection_contrast_bound hg hRel hnone)
  let d := maximumVolume R.normalizedImagFactor
  let K := (2 : ℝ)*49152*131072
  have hd : 0 ≤ d := maximumVolume_nonneg _
  change d/49152 ≤ 131072*d*R.relativeError+2*(S.noiseBudget+306*gainBudget S) at hB
  by_cases hE : 1/K ≤ R.relativeError
  · left
    have hg0 := hRel.2.1
    have h := (le_div_iff₀ hg0).mp hE
    change (1/K)*R.pivotGap ≤ gainBudget S at h
    unfold K pivotGap at h
    linarith
  · right
    change d ≤ 4*49152*(S.noiseBudget+306*gainBudget S)
    have hm := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hE))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 131072) hd)
    have hD : 131072*d*R.relativeError ≤ d/(2*49152) := by
      calc
        _ ≤ (131072*d)*(1/K) := hm
        _ = _ := by unfold K; ring
    linarith

end NativeMenu.BaseTranscript
end C110.SingleStrength

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace GRR01.ProperReflectionFallback

/-- The volume of a three-column pivot dominates the cube of its least
    singular value, including the singular case. The relevant eigenvalues
    are those of the actual matrix `P * Pᵀ`. -/
theorem least_singular_cube_le_abs_det (P : Matrix (Fin 3) (Fin 3) ℝ) :
    (leastLeftSingularValue P)^3 ≤ |P.det| := by
  let A := P*Pᵀ
  have hA : A.IsHermitian := by
    change (P*Pᴴ).IsHermitian
    exact Matrix.isHermitian_mul_conjTranspose_self P
  let s := leastLeftSingularValue P
  have hs : 0 ≤ s := leastLeftSingularValue_nonneg P
  have he (i : Fin 3) : s^2 ≤ hA.eigenvalues i := by
    let x := hA.eigenvectorBasis i
    have hx : ‖x‖=1 := hA.eigenvectorBasis.orthonormal.1 i
    have hmin : s ≤ ‖Pᵀ.toEuclideanLin x‖ := leastLeftSingularValue_min P x hx
    have hq : hA.eigenvalues i = ‖Pᵀ.toEuclideanLin x‖^2 := by
      rw [← leftGram_quadratic P]
      change hA.eigenvalues i = inner ℝ (A.toEuclideanLin x) x
      rw [real_inner_comm,EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
      change _ = star x.ofLp ⬝ᵥ (A *ᵥ x.ofLp)
      exact hA.eigenvalues_eq i
    rw [hq]
    exact (sq_le_sq₀ hs (norm_nonneg _)).mpr hmin
  have hprod : (∏ _i : Fin 3, s^2) ≤ ∏ i : Fin 3, hA.eigenvalues i :=
    Finset.prod_le_prod₀ (fun _ _ => sq_nonneg s) (fun i _ => he i)
  rw [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hprod
  have hdet : (∏ i : Fin 3, hA.eigenvalues i) = P.det^2 := by
    have heig : A.det = ∏ i : Fin 3, hA.eigenvalues i := by
      simpa only [RCLike.ofReal_real_eq_id,id_eq] using hA.det_eq_prod_eigenvalues
    rw [← heig]
    simp only [A,Matrix.det_mul,Matrix.det_transpose,pow_two]
  rw [hdet] at hprod
  apply (sq_le_sq₀ (pow_nonneg hs 3) (abs_nonneg _)).mp
  rw [sq_abs]
  convert hprod using 1
  ring

end GRR01.ProperReflectionFallback

namespace C110.SingleStrength.NativeMenu.BaseTranscript
open GRR01.MaximumVolumePivot GRR01.ProperReflectionFallback
open AbphLean.GRR01.QuaternionMirror (toMatrix)
open AbphLean.GRR01.HolonomyReduction (QMat)
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- The measured pivot volume and scale in the decoder, not the source
    configuration or an alternative pivot, obey the singular-volume floor. -/
theorem measured_pivot_volume_floor (R : S.BaseTranscript) (hg : normalizationGate S) :
    R.empiricalFallbackScale^3 ≤ maximumVolume R.normalizedImagFactor := by
  rw [R.measured_pivot_scale hg]
  calc
    _ ≤ |(R.measuredPositivePivot hg.1).det| := least_singular_cube_le_abs_det _
    _ = _ := by rw [(R.measured_positive_pivot_spec hg).1,abs_of_nonneg (maximumVolume_nonneg _)]

/-- (S_*) in §5, with the literal C0 and Cb constants and the known budget. -/
def uniformFallbackScale (S : NativeMenu k p) : ℝ :=
  max (Real.sqrt (12884901891*gainBudget S))
    ((4*49152*(S.noiseBudget+306*gainBudget S))^(1/3 : ℝ))

/-- (Q_*) in §5, valid on either observed orientation branch. -/
def uniformGainEnvelope (S : NativeMenu k p) : ℝ :=
  orthogonalBudget S+2*Real.sqrt 3*uniformFallbackScale S

/-- Literal branch-specific gain budget: no read uses (q_f), one certified
    read uses (q_c). Normalization failure is a separate trivial bound. -/
def selectedGainBudget (R : S.BaseTranscript) : ℝ :=
  match rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation with
  | none => R.properFallbackBudget
  | some _ => R.certifiedPolarBudget

omit [Nonempty p] in
private theorem envelope_gainBudget_nonneg (S : NativeMenu k p) : 0 ≤ gainBudget S := by
  unfold gainBudget
  have := S.noiseBudget_nonneg
  positivity

omit [Nonempty p] in
theorem uniformFallbackScale_nonneg (S : NativeMenu k p) : 0 ≤ uniformFallbackScale S :=
  (Real.sqrt_nonneg _).trans (le_max_left _ _)

private theorem fallback_scale_le_of_squared (R : S.BaseTranscript)
    (hs : R.empiricalFallbackScale ^ 2 ≤ 12884901891 * gainBudget S) :
    R.empiricalFallbackScale ≤ uniformFallbackScale S := by
  apply le_trans _ (le_max_left _ _)
  apply (sq_le_sq₀ (R.empiricalFallbackScale_nonneg) (Real.sqrt_nonneg _)).mp
  rw [Real.sq_sqrt (mul_nonneg (by norm_num) (envelope_gainBudget_nonneg S))]
  exact hs

/-- The actual refusal branch is covered whether it refused on relative
    conditioning or on measured contrast. This includes lower-rank data. -/
theorem failed_candidate_scale_le_envelope (R : S.BaseTranscript) (hg : normalizationGate S)
    (hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
        = none) :
    R.empiricalFallbackScale ≤ uniformFallbackScale S := by
  by_cases hRel : R.relativePivotGate
  · rcases R.failed_actual_orientation_dichotomy hg hRel hnone with hs|hd
    · exact R.fallback_scale_le_of_squared hs
    · apply le_trans _ (le_max_right _ _)
      have hpow := (R.measured_pivot_volume_floor hg).trans hd
      have hb := envelope_gainBudget_nonneg S
      have hτ := S.noiseBudget_nonneg
      have hcap : 0 ≤ 4*49152*(S.noiseBudget+306*gainBudget S) := by positivity
      rw [one_div, Real.le_rpow_inv_iff_of_pos R.empiricalFallbackScale_nonneg hcap
          (by norm_num : (0:ℝ)<3)]
      change R.empiricalFallbackScale^((3:ℕ):ℝ) ≤ _
      rw [Real.rpow_natCast]
      exact hpow
  · exact R.fallback_scale_le_of_squared
      ((R.failed_relative_gate_scale_sq hRel).trans
        (mul_le_mul_of_nonneg_right (by norm_num) (envelope_gainBudget_nonneg S)))

theorem actual_fallback_budget_le_envelope (R : S.BaseTranscript) (hg : normalizationGate S)
    (hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
        = none) :
    R.properFallbackBudget ≤ uniformGainEnvelope S := by
  unfold properFallbackBudget uniformGainEnvelope
  have hC : 0 ≤ (2:ℝ)*Real.sqrt 3 := mul_nonneg (by norm_num) (Real.sqrt_nonneg _)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (R.failed_candidate_scale_le_envelope hg hnone) hC)

theorem actual_certified_budget_le_envelope (R : S.BaseTranscript) (hg : normalizationGate S)
    (hRel : R.relativePivotGate) : R.certifiedPolarBudget ≤ uniformGainEnvelope S :=
  (R.certified_polar_budget_le_orthogonal hg hRel).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (uniformFallbackScale_nonneg S)))

private theorem raw_none_of_relative_failure (R : S.BaseTranscript) (hn : ¬R.relativePivotGate) :
    rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation = none := by
  rw [R.raw_selector_selects_candidate]
  exact candidate_selector_none_of_relative_failure _ _ _
    (fun h => hn (R.raw_selector_relative_gate_exact.mp h).2)

/-- Exact uniform gain envelope for the actual observation-dependent
    selection. No branch presumes unobserved true orientation or true rank. -/
theorem selected_gain_budget_le_envelope (R : S.BaseTranscript) (hg : normalizationGate S) :
    R.selectedGainBudget ≤ uniformGainEnvelope S := by
  unfold selectedGainBudget
  cases hraw : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg
      R.rawObservation with
  | none => exact R.actual_fallback_budget_le_envelope hg hraw
  | some _ =>
      have hr : R.relativePivotGate := by
        by_contra h
        rw [R.raw_none_of_relative_failure h] at hraw
        contradiction
      exact R.actual_certified_budget_le_envelope hg hr

/-- One actual proper SU(2) gain alignment at the uniform bound, separated
    into the literal no-read and at-most-one selected reading outcomes. -/
theorem actual_adaptive_proper_gain_branches (R : S.BaseTranscript) (hg : normalizationGate S) :
    (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation = none ∧
      R.tailFlag (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg) = 0 ∧
      ∃ H : QMat, H ∈ unitary QMat ∧ H.det=1 ∧
        ∀ i, ‖H*toMatrix (searchPositiveGains R.normalizedCandidate i)*Hᴴ-
            S.anchorGain (edgeL i) (edgeR i)‖ ≤ uniformGainEnvelope S) ∨
    (∃ w : CandidateWord k, ∃ hw : w.admissible,
      rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation =
        some (w.toOrientation hw) ∧
      R.tailFlag (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg) = 1 ∧
      ∀ O : R.radii.WordRead w.2 hw,
        ∃ H : QMat, H ∈ unitary QMat ∧ H.det=1 ∧
          ∀ i, ‖H*toMatrix (R.measuredCertifiedGain w O.estimate i)*Hᴴ-
              S.anchorGain (edgeL i) (edgeR i)‖ ≤ uniformGainEnvelope S) := by
  classical
  let C := searchPositiveGains R.normalizedCandidate
  by_cases hy : R.relativePivotGate ∧
      selectorThreshold S.noiseBudget R.normalizedCandidate < (maximumCandidateWord C).separation C
  · obtain ⟨w,hw,hr,_,hproof⟩ := R.selected_raw_certified_polar_gain hg hy.1 hy.2
    right
    refine ⟨w,hw,hr,?_,?_⟩
    · unfold tailFlag
      rw [hr]
    · intro O
      obtain ⟨H,hU,hd,hest⟩ := hproof O
      exact ⟨H,hU,hd,fun i => (hest i).trans (R.actual_certified_budget_le_envelope hg hy.1)⟩
  · have hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
      = none := by
      by_cases hr : R.relativePivotGate
      · rw [R.raw_selector_selects_candidate]
        exact candidate_selector_none_of_contrast_failure _ _ _
          (le_of_not_gt (fun h => hy ⟨hr,h⟩))
      · exact R.raw_none_of_relative_failure hr
    obtain ⟨hzero,H,hU,hd,hest⟩ := R.no_optional_read_proper_fallback hg hnone
    exact Or.inl ⟨hnone,hzero,H,hU,hd,fun i => (hest i).trans
        (R.actual_fallback_budget_le_envelope hg hnone)⟩

end C110.SingleStrength.NativeMenu.BaseTranscript

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength.NativeMenu
open AbphLean.GRR01.HolonomyReduction (QMat)
open AbphLean.GRR01.QuaternionMirror (RQuat normSq toMatrix toMatrix_one toMatrix_mirror)
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

omit [Nonempty p] in
/-- The true physical radius is symmetric, derived from unchanged original
    frame overlaps and unitary gains rather than put in the transcript. -/
theorem native_radius_reverse (S : NativeMenu k p) (i j : Fin (k + 1)) (hij : i ≠ j) :
    S.r j i = S.r i j := by
  have hnorm (a b : Fin (k+1)) (hab : a≠b) :
      ‖(S.anchoredFrame a)ᴴ*S.anchoredFrame b‖ = S.r a b := by
    rw [S.anchoredFrame_overlap a b hab,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg ((le_of_lt S.hρ).trans (S.hr a b hab).1),
      CStarRing.norm_of_mem_unitary (S.anchorGain_unitary a b),mul_one]
  rw [← hnorm j i hij.symm,← hnorm i j hij,← Matrix.l2_opNorm_conjTranspose
      ((S.anchoredFrame i)ᴴ*S.anchoredFrame j),
    Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose]

theorem oriented_radius_error (R : S.SharedRadii) (i j : Fin (k + 1)) (hij : i ≠ j) :
    S.rho ≤ R.radius (sortedPair i j hij) ∧
      R.radius (sortedPair i j hij) ≤ 1 ∧
      |R.radius (sortedPair i j hij)-S.r i j| ≤ errorBudget S.h S.Δ S.η S.β := by
  have he := R.radius_error (sortedPair i j hij)
  by_cases h : i≤j
  · simpa only [sortedPair,min_eq_left h,max_eq_right h] using he
  · have h' := le_of_not_ge h
    simpa only [sortedPair,min_eq_right h',max_eq_left h',S.native_radius_reverse i j hij] using he

private def externalGain (H : QMat) (U : NonanchorId k → RQuat) (i j : Fin (k + 1)) :
    QMat := H*toMatrix (labelledGain U i j)*Hᴴ

private theorem externalGain_reverse (H : QMat) (U : NonanchorId k → RQuat) (i j : Fin (k + 1)) :
    externalGain H U j i = (externalGain H U i j)ᴴ := by
  rw [externalGain,externalGain,labelledGain_reverse_exact U i j,toMatrix_mirror]
  simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.mul_assoc]

private theorem externalGain_eq_one (H : QMat) (hH : H ∈ unitary QMat) (U : NonanchorId k → RQuat)
    {i j : Fin (k + 1)} (he : labelledGain U i j = AbphLean.GRR01.QuaternionMirror.oneQ) :
    externalGain H U i j = 1 := by
  rw [externalGain,he,toMatrix_one,mul_one]
  exact hH.2

private theorem labelled_diag_native (U : NonanchorId k → RQuat) (i : Fin (k + 1)) :
    labelledGain U i i = AbphLean.GRR01.QuaternionMirror.oneQ := by
  classical
  have hn : ¬∃ e : NonanchorId k, edgeL e=i ∧ edgeR e=i := by
    rintro ⟨e,hl,hr⟩
    exact lt_irrefl i (by simpa only [hl,hr] using edgeL_lt_edgeR e)
  simp only [labelledGain,dite_eq_right hn]

omit [Nonempty p] in
/-- A coherent gain alignment on the nonanchor list extends to every actual
    directed labelled block, including reversals and all anchor/diagonal edges. -/
theorem all_native_gains_in_candidate_gauge (S : NativeMenu k p) (U : NonanchorId k → RQuat)
    (H : QMat) (hH : H ∈ unitary QMat) (q : ℝ) (hq : 0 ≤ q)
    (hAlign : ∀ e, ‖H * toMatrix (U e) * Hᴴ - S.anchorGain (edgeL e) (edgeR e)‖ ≤ q)
    (i j : Fin (k + 1)) :
    ‖toMatrix (labelledGain U i j) - Hᴴ * S.anchorGain i j * H‖ ≤ q := by
  have hall : ‖externalGain H U i j-S.anchorGain i j‖≤q := by
    by_cases hi : i=0
    · subst i
      rw [externalGain_eq_one H hH U (labelledGain_anchor_exact U j).1,
        (S.anchored_anchor_identity j).1,sub_self,norm_zero]
      exact hq
    by_cases hj : j=0
    · subst j
      rw [externalGain_eq_one H hH U (labelledGain_anchor_exact U i).2,
        (S.anchored_anchor_identity i).2,sub_self,norm_zero]
      exact hq
    rcases lt_trichotomy i j with h | h | h
    · obtain ⟨e,hl,hr⟩ := (nonanchor_endpoints_complete i j hi hj h).exists
      rw [← hl,← hr,externalGain,labelledGain_actual_edge]
      exact hAlign e
    · subst j
      rw [externalGain_eq_one H hH U (labelled_diag_native U i),S.anchorGain_diag_exact i,
          sub_self,norm_zero]
      exact hq
    · rw [externalGain_reverse H U j i,S.anchorGain_reverse_exact j i,← Matrix.conjTranspose_sub,
        Matrix.l2_opNorm_conjTranspose]
      obtain ⟨e,hl,hr⟩ := (nonanchor_endpoints_complete j i hj hi h).exists
      rw [← hl,← hr,externalGain,labelledGain_actual_edge]
      exact hAlign e
  let A := S.anchorGain i j
  let X := toMatrix (labelledGain U i j)-Hᴴ*A*H
  have hstar : Hᴴ ∈ unitary QMat := by
    simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hH
  have hunit : H*Hᴴ=1 := hH.2
  have hcancel : H*(Hᴴ*A*H)*Hᴴ = A := by
    calc
      _ = (H*Hᴴ)*A*(H*Hᴴ) := by noncomm_ring
      _ = A := by rw [hunit,one_mul,mul_one]
  have hx : H*X*Hᴴ = externalGain H U i j-A := by
    dsimp only [X]
    rw [mul_sub,sub_mul,hcancel,externalGain]
  change ‖X‖≤q
  calc
    ‖X‖ = ‖H*X‖ := (CStarRing.norm_mem_unitary_mul X hH).symm
    _ = ‖H*X*Hᴴ‖ := (CStarRing.norm_mul_mem_unitary (H*X) hstar).symm
    _ ≤ q := by rw [hx]; exact hall

/-- A reconstruction block using the measured radius of the sorted label pair. -/
def reconstructionBlockFromRadii (radius : UpperPair (Fin (k + 1)) → ℝ) (U : NonanchorId k → RQuat)
    (i j : Fin (k + 1)) : QMat :=
  if h : i ≠ j then radius (sortedPair i j h) • toMatrix (labelledGain U i j) else 1

/-- The decoder's observation-only blocks, using the transcript's shared radii. -/
def observedReconstructionBlock (R : S.SharedRadii) (U : NonanchorId k → RQuat)
    (i j : Fin (k + 1)) : QMat :=
  reconstructionBlockFromRadii R.radius U i j

/-- Full frame assembled from the anchored native frames in the common gauge. -/
def nativeBlockFrame (S : NativeMenu k p) (H : QMat) : Matrix p (Fin (k+1) × Spin) ℂ :=
  fun a s => (S.anchoredFrame s.1*H) a s.2

/-- Gram matrix of the native gauged block frame used as the reconstruction reference. -/
def nativeTrueReconstructionGram (S : NativeMenu k p) (H : QMat) :
    Matrix (Fin (k+1) × Spin) (Fin (k+1) × Spin) ℂ :=
  (S.nativeBlockFrame H)ᴴ*S.nativeBlockFrame H

/-- Full reconstructed Gram assembled from observed radii and candidate gains. -/
def reconstructionGramFromRadii (radius : UpperPair (Fin (k + 1)) → ℝ) (U : NonanchorId k → RQuat) :
    Matrix (Fin (k + 1) × Spin) (Fin (k + 1) × Spin) ℂ :=
  fun a b => reconstructionBlockFromRadii radius U a.1 b.1 a.2 b.2

/-- Full observed Gram assembled from the transcript's shared radii and candidate gains. -/
def observedReconstructionGram (R : S.SharedRadii) (U : NonanchorId k → RQuat) :
    Matrix (Fin (k+1) × Spin) (Fin (k+1) × Spin) ℂ :=
  reconstructionGramFromRadii R.radius U

/-- Two-by-two block of a full Gram matrix indexed by a pair of labels. -/
def reconstructionBlock {m : Type*} (A : Matrix (m × Spin) (m × Spin) ℂ) (i j : m) : QMat :=
  A.submatrix (fun s => (i,s)) (fun s => (j,s))

omit [Nonempty p] in
theorem native_true_reconstruction_block (S : NativeMenu k p) (H : QMat) (hH : H ∈ unitary QMat)
    (i j : Fin (k + 1)) :
    reconstructionBlock (S.nativeTrueReconstructionGram H) i j =
      if i=j then 1 else S.r i j • (Hᴴ*S.anchorGain i j*H) := by
  change (S.anchoredFrame i*H)ᴴ*(S.anchoredFrame j*H) = _
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Hᴴ*((S.anchoredFrame i)ᴴ*S.anchoredFrame j)*H := by simp only [Matrix.mul_assoc]
    _ = _ := by
      by_cases h : i=j
      · subst j
        simp only [S.anchoredFrame_isometry,mul_one]
        exact hH.1
      · rw [ite_eq_right h,S.anchoredFrame_overlap i j h,mul_smul_comm,smul_mul_assoc]

theorem physical_each_reconstruction_block (R : S.SharedRadii) (U : NonanchorId k → RQuat)
    (H : QMat) (hH : H ∈ unitary QMat) (q : ℝ) (hq : 0 ≤ q)
    (hAlign : ∀ e, ‖H * toMatrix (U e) * Hᴴ - S.anchorGain (edgeL e) (edgeR e)‖ ≤ q)
    (i j : Fin (k + 1)) :
    ‖reconstructionBlock (observedReconstructionGram R U - S.nativeTrueReconstructionGram H) i j‖ ≤
      errorBudget S.h S.Δ S.η S.β + q := by
  change ‖observedReconstructionBlock R U i j-reconstructionBlock
      (S.nativeTrueReconstructionGram H) i j‖≤_
  rw [S.native_true_reconstruction_block H hH]
  by_cases hij : i=j
  · rw [ite_eq_left hij,observedReconstructionBlock,reconstructionBlockFromRadii,
      dite_eq_right (not_ne_iff.mpr hij),
      sub_self,norm_zero]
    have hu : 0≤errorBudget S.h S.Δ S.η S.β := by
      unfold errorBudget
      have := S.hh
      have := S.hΔ
      have := S.hη
      have := S.hβ
      positivity
    exact add_nonneg hu hq
  · rw [ite_eq_right hij,observedReconstructionBlock,reconstructionBlockFromRadii,
        dite_eq_left hij]
    let rh := R.radius (sortedPair i j hij)
    let A := toMatrix (labelledGain U i j)
    let B := Hᴴ*S.anchorGain i j*H
    let r := S.r i j
    have hr := oriented_radius_error R i j hij
    have hr0 : 0≤rh := (le_of_lt S.hρ).trans hr.1
    have hU : B∈unitary QMat :=
      (unitary QMat).mul_mem ((unitary QMat).mul_mem
        (by simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hH)
        (S.anchorGain_unitary _ _)) hH
    have hA := S.all_native_gains_in_candidate_gauge U H hH q hq hAlign i j
    change ‖rh • A-r • B‖≤_
    calc
      _ = ‖(rh-r)•B+rh•(A-B)‖ := by
        congr 1
        rw [sub_smul,smul_sub]
        abel
      _ ≤ ‖(rh-r)•B‖+‖rh•(A-B)‖ := norm_add_le _ _
      _ ≤ _ := by
        rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hr0,
          CStarRing.norm_of_mem_unitary hU,mul_one]
        exact add_le_add hr.2.2 ((mul_le_of_le_one_left (norm_nonneg _) hr.2.1).trans hA)


/-- Shared radii and quaternion adjoints make the literal observed Gram
    Hermitian. Positivity is not assumed for it. -/
theorem observed_reconstruction_isHermitian (R : S.SharedRadii) (U : NonanchorId k → RQuat) :
    (observedReconstructionGram R U).IsHermitian := by
  have hb (i j : Fin (k+1)) :
      (observedReconstructionBlock R U j i)ᴴ = observedReconstructionBlock R U i j := by
    by_cases hij : i=j
    · subst j
      simp only [observedReconstructionBlock,reconstructionBlockFromRadii,
      dite_eq_right (not_ne_iff.mpr rfl),
          Matrix.conjTranspose_one]
    · have hd : i≠j := hij
      have hd' : j≠i := hd.symm
      rw [observedReconstructionBlock,reconstructionBlockFromRadii,
        dite_eq_left hd',observedReconstructionBlock,reconstructionBlockFromRadii,
        dite_eq_left hd,
        sortedPair_reverse i j hd, labelledGain_reverse_exact U i j,toMatrix_mirror]
      simp only [Matrix.conjTranspose_smul,star_trivial,Matrix.conjTranspose_conjTranspose]
  ext ⟨i,a⟩ ⟨j,b⟩
  exact congrArg (fun M : QMat => M a b) (hb i j)

omit [Nonempty p] in
/-- The comparison Gram is the actual anchored and gauged physical frame
    Gram. Its positivity uses the source frame map, not a measured premise. -/
theorem native_true_reconstruction_posSemidef (S : NativeMenu k p) (H : QMat) :
    (S.nativeTrueReconstructionGram H).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self _

omit [Nonempty p] in
theorem gauged_anchored_frame_preserves_projector (S : NativeMenu k p) (H : QMat)
    (hH : H ∈ unitary QMat) (i : Fin (k + 1)) :
    (S.anchoredFrame i*H)*(S.anchoredFrame i*H)ᴴ = S.Q i*(S.Q i)ᴴ := by
  have hunit : H*Hᴴ=1 := hH.2
  rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc H Hᴴ,
    hunit,Matrix.one_mul,S.anchoredFrame_projector]

end C110.SingleStrength.NativeMenu

noncomputable section
open Matrix Unitary
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength.NativeMenu
open AbphLean.GRR01.HolonomyReduction (QMat)
variable {k : ℕ}

private def blockVector (x : Fin (k + 1) × Spin → ℂ) (i : Fin (k + 1)) :
    EuclideanSpace ℂ Spin := WithLp.toLp 2 (fun s => x (i,s))

private theorem blockVector_mulVec (A : Matrix (Fin (k + 1) × Spin) (Fin (k + 1) × Spin) ℂ)
    (x : Fin (k + 1) × Spin → ℂ) (i : Fin (k + 1)) :
    blockVector (A *ᵥ x) i =
      ∑ j : Fin (k+1), (reconstructionBlock A i j).toEuclideanLin (blockVector x j) := by
  apply WithLp.ofLp_injective 2
  rw [WithLp.ofLp_sum]
  funext t
  simp only [blockVector,WithLp.ofLp_toLp,Finset.sum_apply,Matrix.toLpLin_apply,Matrix.mulVec,
    dotProduct,reconstructionBlock,Matrix.submatrix_apply,Fintype.sum_prod_type]

/-- Hermitian zero-diagonal-block row estimate in the literal complex
    operator norm: choose the largest component block of each eigenvector. -/
theorem hermitian_reconstruction_block_row_bound
    (A : Matrix (Fin (k + 1) × Spin) (Fin (k + 1) × Spin) ℂ) (hA : A.IsHermitian)
    (a : ℝ) (ha : 0 ≤ a) (hdiag : ∀ i, reconstructionBlock A i i = 0)
    (hblock : ∀ i j, i ≠ j → ‖reconstructionBlock A i j‖ ≤ a) : ‖A‖ ≤ (k : ℝ) * a := by
  classical
  have he (t : Fin (k+1) × Spin) : |hA.eigenvalues t|≤(k:ℝ)*a := by
    let x := (hA.eigenvectorBasis t).ofLp
    let r := hA.eigenvalues t
    let f := fun i => ‖blockVector x i‖
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    have hi' (j : Fin (k+1)) : ‖blockVector x j‖≤‖blockVector x i‖ := hi j (Finset.mem_univ _)
    have hp : 0<‖blockVector x i‖ := by
      by_contra h0
      have hzero (j : Fin (k+1)) : blockVector x j=0 :=
        norm_eq_zero.mp (le_antisymm ((hi' j).trans (le_of_not_gt h0)) (norm_nonneg _))
      have hx0 : x=0 := by
        funext e
        exact congrArg (fun v : EuclideanSpace ℂ Spin => v.ofLp e.2) (hzero e.1)
      have hn : ‖WithLp.toLp 2 x‖ = (1:ℝ) := hA.eigenvectorBasis.orthonormal.1 t
      rw [hx0] at hn
      simp at hn
    let y := fun j : Fin (k+1) => (reconstructionBlock A i j).toEuclideanLin (blockVector x j)
    have heig : A *ᵥ x = (r:ℂ) • x := hA.mulVec_eigenvectorBasis t
    have hsum : (r:ℂ) • blockVector x i = ∑ j, y j := by
      change blockVector ((r:ℂ) • x) i = _
      rw [← heig,blockVector_mulVec]
    have hzero : y i=0 := by
      dsimp only [y]
      rw [hdiag,map_zero,LinearMap.zero_apply]
    have hsum' : ∑ j : Fin (k+1), y j = ∑ j ∈ Finset.univ.erase i, y j := by
      have hh := Finset.sum_erase_add (Finset.univ : Finset (Fin (k+1))) y (Finset.mem_univ i)
      rw [hzero,add_zero] at hh
      exact hh.symm
    rw [hsum'] at hsum
    have hb (j : Fin (k+1)) (hj : j∈Finset.univ.erase i) : ‖y j‖≤a*‖blockVector x i‖ := by
      have h := (reconstructionBlock A i j).l2_opNorm_mulVec (blockVector x j)
      exact h.trans (mul_le_mul (hblock i j (Finset.ne_of_mem_erase hj).symm) (hi' j)
        (norm_nonneg _) ha)
    have hnorm : ‖(r:ℂ) • blockVector x i‖ ≤ (k:ℝ)*a*‖blockVector x i‖ := by
      rw [hsum]
      calc
        _ ≤ ∑ j ∈ Finset.univ.erase i, ‖y j‖ := norm_sum_le _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i, a*‖blockVector x i‖ := Finset.sum_le_sum hb
        _ = _ := by
          rw [Finset.sum_const,Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_univ,Fintype.card_fin]
          simp only [Nat.add_sub_cancel,nsmul_eq_mul,mul_assoc]
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs] at hnorm
    exact le_of_mul_le_mul_right hnorm hp
  rw [hA.spectral_theorem]
  simp only [conjStarAlgAut_apply,← coe_star,CStarRing.norm_mul_coe_unitary,
    CStarRing.norm_coe_unitary_mul,l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by positivity) ha)).mpr
  intro t
  change ‖(hA.eigenvalues t:ℂ)‖≤_
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact he t

end C110.SingleStrength.NativeMenu

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength.NativeMenu
open AbphLean.GRR01.HolonomyReduction (QMat)
open AbphLean.GRR01.QuaternionMirror (RQuat toMatrix)
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- Exact Eq. (geometricD) for the actual physical Gram and literal
    observation-only array after either selected orientation outcome. -/
theorem physical_reconstruction_gram_error (R : S.SharedRadii) (U : NonanchorId k → RQuat)
    (H : QMat) (hH : H ∈ unitary QMat) (q : ℝ) (hq : 0 ≤ q)
    (hAlign : ∀ e, ‖H * toMatrix (U e) * Hᴴ - S.anchorGain (edgeL e) (edgeR e)‖ ≤ q) :
    ‖observedReconstructionGram R U - S.nativeTrueReconstructionGram H‖ ≤
      (k : ℝ) * (errorBudget S.h S.Δ S.η S.β + q) := by
  let A := observedReconstructionGram R U - S.nativeTrueReconstructionGram H
  have hA : A.IsHermitian :=
    (observed_reconstruction_isHermitian R U).sub
        (S.native_true_reconstruction_posSemidef H).isHermitian
  have hdiag (i : Fin (k+1)) : reconstructionBlock A i i=0 := by
    change observedReconstructionBlock R U i i-reconstructionBlock
        (S.nativeTrueReconstructionGram H) i i=0
    rw [observedReconstructionBlock,reconstructionBlockFromRadii,
      dite_eq_right (not_ne_iff.mpr rfl),
      S.native_true_reconstruction_block H hH,ite_eq_left rfl,sub_self]
  have hu : 0≤errorBudget S.h S.Δ S.η S.β := by
    unfold errorBudget
    have := S.hh
    have := S.hΔ
    have := S.hη
    have := S.hβ
    positivity
  exact hermitian_reconstruction_block_row_bound A hA _ (add_nonneg hu hq) hdiag
    (fun i j _ => physical_each_reconstruction_block R U H hH q hq hAlign i j)

namespace BaseTranscript

/-- The printed spectral D, with the actual observation-selected q. -/
def physicalGramBudget (R : S.BaseTranscript) : ℝ :=
  (k:ℝ)*(errorBudget S.h S.Δ S.η S.β+R.selectedGainBudget)

theorem physical_gram_budget_le_uniform (R : S.BaseTranscript) (hg : normalizationGate S) :
    R.physicalGramBudget ≤ (k:ℝ)*(errorBudget S.h S.Δ S.η S.β+uniformGainEnvelope S) := by
  unfold physicalGramBudget
  have hk : (0:ℝ) ≤ (k:ℝ) := by positivity
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (R.selected_gain_budget_le_envelope hg)) hk

/-- Source frames and shared radii are paired with the exact selected raw
    outcome; the estimated Gram is not an independently supplied matrix. -/
theorem actual_decoded_gram_branches (R : S.BaseTranscript) (hg : normalizationGate S) :
    (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation = none ∧
      ∃ H : QMat, H∈unitary QMat ∧ H.det=1 ∧
        ‖observedReconstructionGram R.radii (searchPositiveGains R.normalizedCandidate) -
          S.nativeTrueReconstructionGram H‖≤R.physicalGramBudget) ∨
    (∃ w : CandidateWord k, ∃ hw : w.admissible,
      rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation =
        some (w.toOrientation hw) ∧
      ∀ O : R.radii.WordRead w.2 hw,
        ∃ H : QMat, H∈unitary QMat ∧ H.det=1 ∧
          ‖observedReconstructionGram R.radii (R.measuredCertifiedGain w O.estimate) -
            S.nativeTrueReconstructionGram H‖≤R.physicalGramBudget) := by
  classical
  let C := searchPositiveGains R.normalizedCandidate
  by_cases hy : R.relativePivotGate ∧
      selectorThreshold S.noiseBudget R.normalizedCandidate < (maximumCandidateWord C).separation C
  · obtain ⟨w,hw,hr,_,hproof⟩ := R.selected_raw_certified_polar_gain hg hy.1 hy.2
    right
    refine ⟨w,hw,hr,fun O => ?_⟩
    obtain ⟨H,hH,hd,hAlign⟩ := hproof O
    refine ⟨H,hH,hd,?_⟩
    rw [physicalGramBudget,selectedGainBudget,hr]
    exact physical_reconstruction_gram_error R.radii _ H hH _
      ((norm_nonneg _).trans (hAlign ⟨0,hg.1⟩)) hAlign
  · have hnone : rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation
      = none := by
      by_cases hr : R.relativePivotGate
      · rw [R.raw_selector_selects_candidate]
        exact candidate_selector_none_of_contrast_failure _ _ _
          (le_of_not_gt (fun h => hy ⟨hr,h⟩))
      · rw [R.raw_selector_selects_candidate]
        exact candidate_selector_none_of_relative_failure _ _ _
          (fun h => hr (R.raw_selector_relative_gate_exact.mp h).2)
    obtain ⟨_,H,hH,hd,hAlign⟩ := R.no_optional_read_proper_fallback hg hnone
    refine Or.inl ⟨hnone,H,hH,hd,?_⟩
    rw [physicalGramBudget,selectedGainBudget,hnone]
    exact physical_reconstruction_gram_error R.radii _ H hH _
      ((norm_nonneg _).trans (hAlign ⟨0,hg.1⟩)) hAlign

end BaseTranscript
end C110.SingleStrength.NativeMenu


/-!
Actual physical Gram repair from DRE14 §7, inherited by DRE15 §5.
The input here is the Hermitian estimated full Gram with identity diagonal blocks,
plus the true PSD Gram and an L2 operator norm error bound. The global decoder
that supplies this estimate is a separate obligation.
-/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

noncomputable section
namespace GRR01.PhysicalGramRepair

/-- Coordinate index consisting of a label and one of its two spin slots. -/
abbrev FullIndex (m : ℕ) := Fin m × Fin 2
/-- Complex Gram matrices on all spin slots of the finite label family. -/
abbrev FullGram (m : ℕ) := Matrix (FullIndex m) (FullIndex m) ℂ
/-- Complex two-by-two Gram matrix for a single frame block. -/
abbrev TwoGram := Matrix (Fin 2) (Fin 2) ℂ
/-- Two-column complex frame indexed by the full spin-label space. -/
abbrev Frame (m : ℕ) := Matrix (FullIndex m) (Fin 2) ℂ

variable {m : ℕ}

/-- The literal source correction: the positive part of the negative estimate. -/
def correction (Ghat : FullGram m) : FullGram m := (-Ghat)⁺

/-- Observed Gram matrix after adding the positivity correction. -/
def repaired (Ghat : FullGram m) : FullGram m := Ghat + correction Ghat

/-- Positive square root of the repaired Gram matrix. -/
def factor (Ghat : FullGram m) : FullGram m := CFC.sqrt (repaired Ghat)

/-- Diagonal two-by-two block at the specified physical label. -/
def block (M : FullGram m) (i : Fin m) : TwoGram :=
  M.submatrix (fun a => (i, a)) (fun a => (i, a))

/-- Two columns of the repaired square-root factor corresponding to one frame. -/
def frameBlock (Ghat : FullGram m) (i : Fin m) : Frame m :=
  (factor Ghat).submatrix id (fun a => (i, a))

/-- Genuine CFC inverse square root, with exponent minus one half. -/
def inverseSqrt (A : TwoGram) : TwoGram := CFC.rpow A (-(1 / 2 : ℝ))

/-- Repaired two-column frame after inverse-square-root block normalization. -/
def normalizedFrame (Ghat : FullGram m) (i : Fin m) : Frame m :=
  frameBlock Ghat i * inverseSqrt ((frameBlock Ghat i)ᴴ * frameBlock Ghat i)

/-- Projector built from the normalized repaired frame. -/
def projector (Ghat : FullGram m) (i : Fin m) : FullGram m :=
  normalizedFrame Ghat i * (normalizedFrame Ghat i)ᴴ

theorem correction_posSemidef (Ghat : FullGram m) : (correction Ghat).PosSemidef :=
  (CFC.posPart_nonneg (-Ghat)).posSemidef

theorem repaired_eq_posPart (Ghat : FullGram m) (hhat : Ghat.IsHermitian) :
    repaired Ghat = Ghat⁺ := by
  have hh : IsSelfAdjoint Ghat := hhat
  have he := CFC.posPart_sub_negPart Ghat hh
  dsimp [repaired, correction]
  rw [CFC.posPart_neg]
  exact (sub_eq_iff_eq_add.mp he).symm

theorem repaired_posSemidef (Ghat : FullGram m) (hhat : Ghat.IsHermitian) :
    (repaired Ghat).PosSemidef := by
  rw [repaired_eq_posPart Ghat hhat]
  exact (CFC.posPart_nonneg Ghat).posSemidef

theorem correction_norm_le (Ghat G : FullGram m) (hG : G.PosSemidef)
    (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) : ‖correction Ghat‖ ≤ D := by
  have hlo : -Ghat ≤ G - Ghat := by
    rw [Matrix.le_iff]
    convert hG using 1
    abel
  calc
    ‖correction Ghat‖ ≤ ‖(G - Ghat)⁺‖ := CStarAlgebra.norm_posPart_mono hlo
    _ ≤ ‖G - Ghat‖ := CStarAlgebra.norm_posPart_le _
    _ = ‖Ghat - G‖ := norm_sub_rev _ _
    _ ≤ D := herr

theorem repaired_error_le (Ghat G : FullGram m) (hG : G.PosSemidef)
    (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) : ‖repaired Ghat - G‖ ≤ 2 * D := by
  have hC := correction_norm_le Ghat G hG D herr
  calc
    ‖repaired Ghat - G‖ = ‖(Ghat - G) + correction Ghat‖ := by
      congr 1
      dsimp [repaired]
      abel
    _ ≤ ‖Ghat - G‖ + ‖correction Ghat‖ := norm_add_le _ _
    _ ≤ D + D := add_le_add herr hC
    _ = 2 * D := by ring

theorem factor_gram (Ghat : FullGram m) (hhat : Ghat.IsHermitian) :
    (factor Ghat)ᴴ * factor Ghat = repaired Ghat := by
  have hR := (repaired_posSemidef Ghat hhat).nonneg
  have hF := (CFC.sqrt_nonneg (repaired Ghat)).isSelfAdjoint
  change star (CFC.sqrt (repaired Ghat)) * CFC.sqrt (repaired Ghat) = _
  rw [hF.star_eq, CFC.sqrt_mul_sqrt_self (repaired Ghat) hR]

theorem frameBlock_gram (Ghat : FullGram m) (hhat : Ghat.IsHermitian) (i : Fin m) :
    (frameBlock Ghat i)ᴴ * frameBlock Ghat i = block (repaired Ghat) i := by
  rw [frameBlock, Matrix.conjTranspose_submatrix]
  rw [← Matrix.submatrix_mul _ _ (fun a => (i, a)) id (fun a => (i, a))
    Function.bijective_id]
  rw [factor_gram Ghat hhat]
  rfl

theorem frameBlock_gram_eq_one_add (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    (frameBlock Ghat i)ᴴ * frameBlock Ghat i = 1 + block (correction Ghat) i := by
  rw [frameBlock_gram Ghat hhat i]
  change (Ghat + correction Ghat).submatrix _ _ = _
  rw [Matrix.submatrix_add]
  change block Ghat i + block (correction Ghat) i = _
  rw [hdiag]

theorem frameBlock_gram_ge_one (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    1 ≤ (frameBlock Ghat i)ᴴ * frameBlock Ghat i := by
  rw [frameBlock_gram_eq_one_add Ghat hhat hdiag i, Matrix.le_iff, add_sub_cancel_left]
  exact (correction_posSemidef Ghat).submatrix (fun a => (i, a))

theorem frameBlock_gram_posDef (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    ((frameBlock Ghat i)ᴴ * frameBlock Ghat i).PosDef := by
  rw [frameBlock_gram_eq_one_add Ghat hhat hdiag i]
  exact Matrix.PosDef.one.add_posSemidef
    ((correction_posSemidef Ghat).submatrix (fun a => (i, a)))

theorem inverseSqrt_hermitian (A : TwoGram) : (inverseSqrt A).IsHermitian :=
  (CFC.rpow_nonneg (a := A) (y := -(1 / 2 : ℝ))).isSelfAdjoint

theorem inverseSqrt_normalizes (A : TwoGram) (hA : A.PosDef) :
    inverseSqrt A * A * inverseSqrt A = 1 := by
  change (A ^ (-(1 / 2 : ℝ))) * A * (A ^ (-(1 / 2 : ℝ))) = 1
  calc
    (A ^ (-(1 / 2 : ℝ))) * A * (A ^ (-(1 / 2 : ℝ))) =
        (A ^ (-(1 / 2 : ℝ))) * (A ^ (1 : ℝ)) * (A ^ (-(1 / 2 : ℝ))) := by
      rw [CFC.rpow_one A hA.posSemidef.nonneg]
    _ = A ^ ((-(1 / 2 : ℝ) + 1) + -(1 / 2 : ℝ)) := by
      rw [← CFC.rpow_add hA.isUnit, ← CFC.rpow_add hA.isUnit]
    _ = 1 := by
      norm_num [CFC.rpow_zero A hA.posSemidef.nonneg]

theorem normalizedFrame_gram (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    (normalizedFrame Ghat i)ᴴ * normalizedFrame Ghat i = 1 := by
  let F := frameBlock Ghat i
  let A := Fᴴ * F
  have hA := frameBlock_gram_posDef Ghat hhat hdiag i
  change (F * inverseSqrt A)ᴴ * (F * inverseSqrt A) = 1
  rw [Matrix.conjTranspose_mul, (inverseSqrt_hermitian A).eq]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Fᴴ F, ← Matrix.mul_assoc]
  exact inverseSqrt_normalizes A hA

theorem projector_hermitian (Ghat : FullGram m) (i : Fin m) :
    (projector Ghat i).IsHermitian := by
  dsimp [projector]
  exact Matrix.isHermitian_mul_conjTranspose_self _

theorem projector_idempotent (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    projector Ghat i * projector Ghat i = projector Ghat i := by
  dsimp [projector]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (normalizedFrame Ghat i)ᴴ,
    normalizedFrame_gram Ghat hhat hdiag i, Matrix.one_mul]

theorem projector_posSemidef (Ghat : FullGram m) (i : Fin m) :
    (projector Ghat i).PosSemidef := by
  exact Matrix.posSemidef_self_mul_conjTranspose _

theorem projector_rank_two (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) : (projector Ghat i).rank = 2 := by
  rw [projector, Matrix.rank_self_mul_conjTranspose,
    ← Matrix.rank_conjTranspose_mul_self, normalizedFrame_gram Ghat hhat hdiag i,
    Matrix.rank_one]
  simp



end GRR01.PhysicalGramRepair


/-! An actual operator square-root Hölder estimate, obtained using operator
monotonicity and scalar shifts. No square-root continuity estimate is a premise. -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace GRR01.PhysicalGramRepair

section AbstractSqrt
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]

omit [Nontrivial A] in
theorem sqrt_add_scalar_le (a : A) (ha : 0 ≤ a) (t : ℝ) (ht : 0 ≤ t) :
    CFC.sqrt (a + t • 1) ≤ CFC.sqrt a + Real.sqrt t • 1 := by
  have hX : 0 ≤ CFC.sqrt a + Real.sqrt t • (1 : A) :=
    add_nonneg (CFC.sqrt_nonneg a) (smul_nonneg (Real.sqrt_nonneg _) zero_le_one)
  have hexp : (CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2 =
      a + t • 1 + (2 * Real.sqrt t) • CFC.sqrt a := by
    rw [pow_two, add_mul, mul_add, mul_add]
    simp only [CFC.sqrt_mul_sqrt_self a ha, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul, smul_smul, Real.mul_self_sqrt ht]
    module
  have hsquare : a + t • (1 : A) ≤ (CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2 := by
    rw [hexp]
    exact le_add_of_nonneg_right (smul_nonneg (by positivity) (CFC.sqrt_nonneg a))
  calc
    CFC.sqrt (a + t • 1) ≤ CFC.sqrt ((CFC.sqrt a + Real.sqrt t • (1 : A)) ^ 2) :=
      CFC.monotone_sqrt hsquare
    _ = CFC.sqrt a + Real.sqrt t • (1 : A) := CFC.sqrt_sq _ hX

omit [Nontrivial A] in
theorem sqrt_sub_le_scalar (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    CFC.sqrt a - CFC.sqrt b ≤ Real.sqrt ‖a - b‖ • (1 : A) := by
  have hab : a ≤ b + ‖a - b‖ • (1 : A) := by
    have hd := IsSelfAdjoint.le_algebraMap_norm_self (a - b)
      (ha.isSelfAdjoint.sub hb.isSelfAdjoint)
    rw [Algebra.algebraMap_eq_smul_one] at hd
    exact (sub_le_iff_le_add').mp hd
  have hm := (CFC.monotone_sqrt hab).trans (sqrt_add_scalar_le b hb _ (norm_nonneg _))
  exact (sub_le_iff_le_add').mpr hm

theorem sqrt_holder (a b : A) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖CFC.sqrt a - CFC.sqrt b‖ ≤ Real.sqrt ‖a - b‖ := by
  have hu := sqrt_sub_le_scalar a b ha hb
  have hl : -(Real.sqrt ‖a - b‖ • (1 : A)) ≤ CFC.sqrt a - CFC.sqrt b := by
    have hh := sqrt_sub_le_scalar b a hb ha
    rw [norm_sub_rev] at hh
    simpa only [neg_sub] using neg_le_neg hh
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu
    ((CFC.sqrt_nonneg a).isSelfAdjoint.sub (CFC.sqrt_nonneg b).isSelfAdjoint)
  simpa only [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
    max_self, mul_one, norm_one] using hn
end AbstractSqrt

variable {m : ℕ} [NeZero m]

theorem factor_error_le (Ghat G : FullGram m) (hhat : Ghat.IsHermitian)
    (hG : G.PosSemidef) (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) :
    ‖factor Ghat - CFC.sqrt G‖ ≤ Real.sqrt (2 * D) := by
  calc
    ‖factor Ghat - CFC.sqrt G‖ ≤ Real.sqrt ‖repaired Ghat - G‖ :=
      sqrt_holder _ _ (repaired_posSemidef Ghat hhat).nonneg hG.nonneg
    _ ≤ Real.sqrt (2 * D) := Real.sqrt_le_sqrt (repaired_error_le Ghat G hG D herr)


end GRR01.PhysicalGramRepair


/-! Canonical Gram-coordinate proximity for the actual physical repair.
The active-span isometry to arbitrary original physical frames is a separate
bridge, not a premise hidden in these norm estimates. -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace GRR01.PhysicalGramRepair
variable {m : ℕ}

theorem inverseSqrt_mul_sqrt (A : TwoGram) (hA : A.PosDef) :
    inverseSqrt A * CFC.sqrt A = 1 := by
  rw [inverseSqrt, CFC.sqrt_eq_rpow]
  change (A ^ (-(1 / 2 : ℝ))) * (A ^ (1 / 2 : ℝ)) = 1
  exact CFC.rpow_neg_mul_rpow (1 / 2 : ℝ) hA.isStrictlyPositive

theorem inverseSqrt_eq_inverse_sqrt (A : TwoGram) (hA : A.PosDef) :
    inverseSqrt A = (CFC.sqrt A)⁻¹ :=
  (Matrix.inv_eq_left_inv (inverseSqrt_mul_sqrt A hA)).symm

theorem frameBlock_reconstruction (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    frameBlock Ghat i = normalizedFrame Ghat i *
      CFC.sqrt ((frameBlock Ghat i)ᴴ * frameBlock Ghat i) := by
  rw [normalizedFrame, Matrix.mul_assoc,
    inverseSqrt_mul_sqrt _ (frameBlock_gram_posDef Ghat hhat hdiag i), Matrix.mul_one]

theorem frame_norm_one_of_gram (Q : Frame m) (hQ : Qᴴ * Q = 1) : ‖Q‖ = 1 := by
  have hn := Matrix.l2_opNorm_conjTranspose_mul_self Q
  rw [hQ, norm_one] at hn
  nlinarith [norm_nonneg Q]

theorem normalizedFrame_norm_one (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) : ‖normalizedFrame Ghat i‖ = 1 :=
  frame_norm_one_of_gram _ (normalizedFrame_gram Ghat hhat hdiag i)

/-- Coordinate inclusion selecting the two spin columns of a label. -/
def selector (i : Fin m) : Frame m :=
  (1 : FullGram m).submatrix id (fun a => (i, a))

theorem selector_gram (i : Fin m) : (selector i)ᴴ * selector i = 1 := by
  rw [selector, Matrix.conjTranspose_submatrix]
  rw [← Matrix.submatrix_mul _ _ (fun a => (i, a)) id (fun a => (i, a))
    Function.bijective_id]
  simp only [Matrix.conjTranspose_one, Matrix.one_mul]
  exact Matrix.submatrix_one _ (fun _ _ h => Prod.mk.inj h |>.2)

theorem selector_norm_one (i : Fin m) : ‖selector i‖ = 1 :=
  frame_norm_one_of_gram _ (selector_gram i)

theorem columns_eq_mul_selector (M : FullGram m) (i : Fin m) :
    M.submatrix id (fun a => (i, a)) = M * selector i := by
  simpa [selector] using (Matrix.mul_submatrix_one (Equiv.refl _) (fun a => (i, a)) M).symm

theorem columns_norm_le (M : FullGram m) (i : Fin m) :
    ‖M.submatrix id (fun a => (i, a))‖ ≤ ‖M‖ := by
  rw [columns_eq_mul_selector]
  simpa [selector_norm_one i] using Matrix.l2_opNorm_mul M (selector i)

theorem block_eq_selector_mul (M : FullGram m) (i : Fin m) :
    block M i = (selector i)ᴴ * M * selector i := by
  have hl : (selector i)ᴴ * M = M.submatrix (fun a => (i, a)) id := by
    dsimp [selector]
    rw [Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
    simpa only [Equiv.refl_symm, Equiv.coe_refl, Function.id_comp] using
      Matrix.one_submatrix_mul (fun a => (i, a)) (Equiv.refl _) M
  rw [hl]
  simpa only [selector, block, Equiv.refl_symm, Equiv.coe_refl, Function.id_comp,
    Matrix.submatrix_submatrix, Function.comp_id] using
    (Matrix.mul_submatrix_one (Equiv.refl _) (fun a => (i, a))
      (M.submatrix (fun a => (i, a)) id)).symm

theorem block_norm_le (M : FullGram m) (i : Fin m) : ‖block M i‖ ≤ ‖M‖ := by
  rw [block_eq_selector_mul]
  calc
    ‖(selector i)ᴴ * M * selector i‖ ≤ ‖(selector i)ᴴ * M‖ * ‖selector i‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ ‖(selector i)ᴴ‖ * ‖M‖ * ‖selector i‖ :=
      mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ = ‖M‖ := by rw [Matrix.l2_opNorm_conjTranspose, selector_norm_one]; ring

section AbstractNormalization
variable {A : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [Nontrivial A]
omit [Nontrivial A] in
theorem sqrt_identity_gap_norm_le (C : A) (hC : 0 ≤ C)
    (D : ℝ) (hCD : ‖C‖ ≤ D) : ‖CFC.sqrt (1 + C) - 1‖ ≤ D / 2 := by
  have hD : 0 ≤ D := (norm_nonneg C).trans hCD
  have hcle : C ≤ D • (1 : A) := by
    have h := IsSelfAdjoint.le_algebraMap_norm_self C hC.isSelfAdjoint
    rw [Algebra.algebraMap_eq_smul_one] at h
    apply h.trans
    exact smul_le_smul_of_nonneg_right hCD (zero_le_one : (0 : A) ≤ 1)
  have hX : 0 ≤ (1 + D / 2) • (1 : A) :=
    smul_nonneg (by positivity) zero_le_one
  have htop : (1 : A) + C ≤ ((1 + D / 2) • (1 : A)) ^ 2 := by
    calc
      (1 : A) + C ≤ 1 + D • (1 : A) := by
        simpa only [add_comm] using add_le_add_left hcle (1 : A)
      _ = (1 + D) • (1 : A) := by module
      _ ≤ (1 + D / 2) ^ 2 • (1 : A) :=
        smul_le_smul_of_nonneg_right (show (1 + D : ℝ) ≤ (1 + D / 2) ^ 2 by nlinarith)
          (zero_le_one : (0 : A) ≤ 1)
      _ = ((1 + D / 2) • (1 : A)) ^ 2 := by
        simp [pow_two, smul_smul]
  have hs : CFC.sqrt (1 + C) ≤ (1 + D / 2) • (1 : A) := by
    have ht := CFC.monotone_sqrt htop
    rwa [CFC.sqrt_sq _ hX] at ht
  have hlo : (1 : A) ≤ CFC.sqrt (1 + C) := by
    simpa only [CFC.sqrt_one] using CFC.monotone_sqrt
      (show (1 : A) ≤ 1 + C from le_add_of_nonneg_right hC)
  have hnonneg : 0 ≤ CFC.sqrt (1 + C) - (1 : A) := sub_nonneg.mpr hlo
  have hub : CFC.sqrt (1 + C) - (1 : A) ≤ (D / 2) • (1 : A) := by
    have hh : (1 + D / 2) • (1 : A) = (D / 2) • (1 : A) + 1 := by module
    rw [hh] at hs
    exact sub_le_iff_le_add.mpr hs
  apply (CStarAlgebra.norm_le_iff_le_algebraMap _ (by positivity) hnonneg).mpr
  simpa only [Algebra.algebraMap_eq_smul_one] using hub

end AbstractNormalization

theorem normalization_error_le (Ghat G : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (hG : G.PosSemidef)
    (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) (i : Fin m) :
    ‖frameBlock Ghat i - normalizedFrame Ghat i‖ ≤ D / 2 := by
  have hCi := (correction_posSemidef Ghat).submatrix (fun a => (i, a))
  have hCin : ‖block (correction Ghat) i‖ ≤ D :=
    (block_norm_le _ i).trans (correction_norm_le Ghat G hG D herr)
  have hS : ‖CFC.sqrt ((frameBlock Ghat i)ᴴ * frameBlock Ghat i) - 1‖ ≤ D / 2 := by
    rw [frameBlock_gram_eq_one_add Ghat hhat hdiag i]
    exact sqrt_identity_gap_norm_le _ hCi.nonneg D hCin
  calc
    ‖frameBlock Ghat i - normalizedFrame Ghat i‖ =
        ‖normalizedFrame Ghat i * (CFC.sqrt ((frameBlock Ghat i)ᴴ * frameBlock Ghat i) - 1)‖ := by
      congr 1
      rw [Matrix.mul_sub, Matrix.mul_one, ← frameBlock_reconstruction Ghat hhat hdiag i]
    _ ≤ ‖normalizedFrame Ghat i‖ * ‖CFC.sqrt ((frameBlock Ghat i)ᴴ * frameBlock Ghat i) - 1‖ :=
      Matrix.l2_opNorm_mul _ _
    _ ≤ D / 2 := by simpa [normalizedFrame_norm_one Ghat hhat hdiag i] using hS


end GRR01.PhysicalGramRepair


/-! Projector proximity in the canonical full-Gram coordinates. A later source
bridge must identify these true canonical frames with arbitrary original frames
through one active-span isometry. This file does not assume that isometry. -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace GRR01.PhysicalGramRepair
variable {m : ℕ} [NeZero m]

/-- Canonical two-column frame obtained from the true Gram matrix. -/
def canonicalFrame (G : FullGram m) (i : Fin m) : Frame m :=
  (CFC.sqrt G).submatrix id (fun a => (i, a))

/-- Projector onto the corresponding canonical true frame. -/
def canonicalProjector (G : FullGram m) (i : Fin m) : FullGram m :=
  canonicalFrame G i * (canonicalFrame G i)ᴴ

omit [NeZero m] in
theorem canonicalFrame_gram (G : FullGram m) (hG : G.PosSemidef) (i : Fin m) :
    (canonicalFrame G i)ᴴ * canonicalFrame G i = block G i := by
  have hF : (CFC.sqrt G)ᴴ * CFC.sqrt G = G := by
    change star (CFC.sqrt G) * CFC.sqrt G = G
    rw [(CFC.sqrt_nonneg G).isSelfAdjoint.star_eq, CFC.sqrt_mul_sqrt_self G hG.nonneg]
  rw [canonicalFrame, Matrix.conjTranspose_submatrix]
  rw [← Matrix.submatrix_mul _ _ (fun a => (i, a)) id (fun a => (i, a))
    Function.bijective_id, hF]
  rfl

omit [NeZero m] in
theorem canonicalFrame_norm_one (G : FullGram m) (hG : G.PosSemidef)
    (hdiag : ∀ i, block G i = 1) (i : Fin m) : ‖canonicalFrame G i‖ = 1 := by
  apply frame_norm_one_of_gram
  rw [canonicalFrame_gram G hG i, hdiag]

theorem frameBlock_canonical_error_le (Ghat G : FullGram m) (hhat : Ghat.IsHermitian)
    (hG : G.PosSemidef) (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) (i : Fin m) :
    ‖frameBlock Ghat i - canonicalFrame G i‖ ≤ Real.sqrt (2 * D) := by
  calc
    ‖frameBlock Ghat i - canonicalFrame G i‖ =
        ‖(factor Ghat - CFC.sqrt G).submatrix id (fun a => (i, a))‖ := by
      congr 1
    _ ≤ ‖factor Ghat - CFC.sqrt G‖ := columns_norm_le _ i
    _ ≤ Real.sqrt (2 * D) := factor_error_le Ghat G hhat hG D herr

theorem normalizedFrame_canonical_error_le (Ghat G : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (hG : G.PosSemidef)
    (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) (i : Fin m) :
    ‖normalizedFrame Ghat i - canonicalFrame G i‖ ≤ Real.sqrt (2 * D) + D / 2 := by
  calc
    ‖normalizedFrame Ghat i - canonicalFrame G i‖ ≤
        ‖normalizedFrame Ghat i - frameBlock Ghat i‖ +
        ‖frameBlock Ghat i - canonicalFrame G i‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ D / 2 + Real.sqrt (2 * D) := by
      apply add_le_add
      · rw [norm_sub_rev]
        exact normalization_error_le Ghat G hhat hdiag hG D herr i
      · exact frameBlock_canonical_error_le Ghat G hhat hG D herr i
    _ = Real.sqrt (2 * D) + D / 2 := add_comm _ _

omit [NeZero m] in
theorem frame_projector_error_le (Q R : Frame m) (hQ : Qᴴ * Q = 1) (hR : Rᴴ * R = 1) :
    ‖Q * Qᴴ - R * Rᴴ‖ ≤ 2 * ‖Q - R‖ := by
  have hQn := frame_norm_one_of_gram Q hQ
  have hRn := frame_norm_one_of_gram R hR
  calc
    ‖Q * Qᴴ - R * Rᴴ‖ = ‖(Q - R) * Qᴴ + R * (Q - R)ᴴ‖ := by
      congr 1
      simp only [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub]
      abel
    _ ≤ ‖(Q - R) * Qᴴ‖ + ‖R * (Q - R)ᴴ‖ := norm_add_le _ _
    _ ≤ ‖Q - R‖ * ‖Qᴴ‖ + ‖R‖ * ‖(Q - R)ᴴ‖ :=
      add_le_add (Matrix.l2_opNorm_mul _ _) (Matrix.l2_opNorm_mul _ _)
    _ = 2 * ‖Q - R‖ := by
      rw [Matrix.l2_opNorm_conjTranspose, Matrix.l2_opNorm_conjTranspose, hQn, hRn]
      ring

omit [NeZero m] in
theorem frame_projector_complement_posSemidef (Q : Frame m) (hQ : Qᴴ * Q = 1) :
    (1 - Q * Qᴴ).PosSemidef := by
  have hP : (Q * Qᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self _
  have hid : (Q * Qᴴ) * (Q * Qᴴ) = Q * Qᴴ := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Qᴴ, hQ, Matrix.one_mul]
  have hc : (1 - Q * Qᴴ)ᴴ * (1 - Q * Qᴴ) = 1 - Q * Qᴴ := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP.eq]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hid]
    abel
  rw [← hc]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem frame_projector_error_cap (Q R : Frame m) (hQ : Qᴴ * Q = 1) (hR : Rᴴ * R = 1) :
    ‖Q * Qᴴ - R * Rᴴ‖ ≤ 1 := by
  have hQP : 0 ≤ Q * Qᴴ := (Matrix.posSemidef_self_mul_conjTranspose Q).nonneg
  have hRP : 0 ≤ R * Rᴴ := (Matrix.posSemidef_self_mul_conjTranspose R).nonneg
  have hQt : Q * Qᴴ ≤ 1 := (Matrix.le_iff).mpr (frame_projector_complement_posSemidef Q hQ)
  have hRt : R * Rᴴ ≤ 1 := (Matrix.le_iff).mpr (frame_projector_complement_posSemidef R hR)
  have hu : Q * Qᴴ - R * Rᴴ ≤ 1 := (sub_le_self _ hRP).trans hQt
  have hl : -(1 : FullGram m) ≤ Q * Qᴴ - R * Rᴴ := by
    have hh := (sub_le_self (R * Rᴴ) hQP).trans hRt
    simpa only [neg_sub] using neg_le_neg hh
  have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hl hu
    ((Matrix.isHermitian_mul_conjTranspose_self Q).sub
        (Matrix.isHermitian_mul_conjTranspose_self R))
  simpa only [norm_neg, norm_one, max_self] using hn

theorem canonicalProjector_error_le (Ghat G : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (hG : G.PosSemidef) (hGdiag : ∀ i, block G i = 1)
    (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) (i : Fin m) :
    ‖projector Ghat i - canonicalProjector G i‖ ≤ 2 * Real.sqrt (2 * D) + D := by
  have htrue : (canonicalFrame G i)ᴴ * canonicalFrame G i = 1 := by
    rw [canonicalFrame_gram G hG i, hGdiag]
  calc
    ‖projector Ghat i - canonicalProjector G i‖ ≤
        2 * ‖normalizedFrame Ghat i - canonicalFrame G i‖ :=
      frame_projector_error_le _ _ (normalizedFrame_gram Ghat hhat hdiag i) htrue
    _ ≤ 2 * (Real.sqrt (2 * D) + D / 2) :=
      mul_le_mul_of_nonneg_left (normalizedFrame_canonical_error_le Ghat G hhat hdiag hG D herr i)
        (by positivity)
    _ = 2 * Real.sqrt (2 * D) + D := by ring

theorem canonicalProjector_error_min_bound (Ghat G : FullGram m) (hhat : Ghat.IsHermitian)
    (hdiag : ∀ i, block Ghat i = 1) (hG : G.PosSemidef) (hGdiag : ∀ i, block G i = 1)
    (D : ℝ) (herr : ‖Ghat - G‖ ≤ D) (i : Fin m) :
    ‖projector Ghat i - canonicalProjector G i‖ ≤ min 1 (4 * Real.sqrt D) := by
  have htrue : (canonicalFrame G i)ᴴ * canonicalFrame G i = 1 := by
    rw [canonicalFrame_gram G hG i, hGdiag]
  have hcap : ‖projector Ghat i - canonicalProjector G i‖ ≤ 1 :=
    frame_projector_error_cap _ _ (normalizedFrame_gram Ghat hhat hdiag i) htrue
  refine le_min hcap ?_
  by_cases hlarge : 1 ≤ 4 * Real.sqrt D
  · exact hcap.trans hlarge
  · have hD : 0 ≤ D := (norm_nonneg _).trans herr
    have hs := Real.sq_sqrt hD
    have hs2 := Real.sq_sqrt (show 0 ≤ 2 * D by positivity)
    have hDroot : D ≤ Real.sqrt D := by nlinarith [Real.sqrt_nonneg D]
    have hs2bound : Real.sqrt (2 * D) ≤ (3 / 2 : ℝ) * Real.sqrt D := by
      nlinarith [Real.sqrt_nonneg D, Real.sqrt_nonneg (2 * D)]
    exact (canonicalProjector_error_le Ghat G hhat hdiag hG hGdiag D herr i).trans (by linarith)


end GRR01.PhysicalGramRepair


noncomputable section
open Matrix
namespace GRR01.ActiveSpan
variable {n d e : Type*} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
  [Fintype e] [DecidableEq e]

omit [DecidableEq d] [DecidableEq e] in
theorem equalGram_norm (A : Matrix d n ℂ) (B : Matrix e n ℂ)
    (h : Aᴴ * A = Bᴴ * B) (x : EuclideanSpace ℂ n) :
    ‖A.toEuclideanLin x‖ = ‖B.toEuclideanLin x‖ := by
  classical
  have hi : inner ℂ (A.toEuclideanLin x) (A.toEuclideanLin x) =
      inner ℂ (B.toEuclideanLin x) (B.toEuclideanLin x) := by
    rw [← LinearMap.adjoint_inner_right, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    change inner ℂ x ((Aᴴ.toEuclideanLin ∘ₗ A.toEuclideanLin) x) =
      inner ℂ x ((Bᴴ.toEuclideanLin ∘ₗ B.toEuclideanLin) x)
    rw [← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, h]
  have hr : ‖A.toEuclideanLin x‖ ^ 2 = ‖B.toEuclideanLin x‖ ^ 2 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ), hi]
  nlinarith [norm_nonneg (A.toEuclideanLin x), norm_nonneg (B.toEuclideanLin x)]

section Generic
variable {V E F : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (T : V →ₗ[ℂ] E) (S : V →ₗ[ℂ] F) (hn : ∀ x, ‖T x‖ = ‖S x‖)

include hn
theorem ker_le_of_norm : T.ker ≤ S.ker := by
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  apply norm_eq_zero.mp
  rw [← hn, hx, norm_zero]

/-- Complex-linear range map determined by sending each first-factor image to the
 second-factor image. -/
def rangeLift : T.range →ₗ[ℂ] F :=
  ((T.ker).liftQ S (ker_le_of_norm T S hn)).comp T.quotKerEquivRange.symm.toLinearMap

theorem rangeLift_image (x : V) (hx : T x ∈ T.range) :
    rangeLift T S hn ⟨T x, hx⟩ = S x := by
  simp [rangeLift]

theorem rangeLift_norm (x : T.range) : ‖rangeLift T S hn x‖ = ‖x‖ := by
  obtain ⟨v, hv⟩ := x.property
  have hx : x = ⟨T v, LinearMap.mem_range_self T v⟩ := Subtype.ext hv.symm
  rw [hx, rangeLift_image]
  exact (hn v).symm

/-- Isometric range map furnished by equality of norms on the two factorizations. -/
def rangeIsometry : T.range →ₗᵢ[ℂ] F :=
  { rangeLift T S hn with norm_map' := rangeLift_norm T S hn }

variable [FiniteDimensional ℂ E]
/-- Extension of the range isometry by orthogonal projection onto the original image. -/
def spanMap : E →L[ℂ] F :=
  (rangeIsometry T S hn).toContinuousLinearMap.comp T.range.orthogonalProjectionOnto

theorem spanMap_image (x : V) : spanMap T S hn (T x) = S x := by
  change rangeLift T S hn (T.range.orthogonalProjectionOnto (T x)) = S x
  have hp : T.range.orthogonalProjectionOnto (T x) =
      ⟨T x, LinearMap.mem_range_self T x⟩ :=
    T.range.orthogonalProjectionOnto_mem_subspace_eq_self ⟨T x, LinearMap.mem_range_self T x⟩
  rw [hp, rangeLift_image]

theorem spanMap_norm (x : E) (hx : x ∈ T.range) : ‖spanMap T S hn x‖ = ‖x‖ := by
  change ‖rangeIsometry T S hn (T.range.orthogonalProjectionOnto x)‖ = _
  rw [(rangeIsometry T S hn).norm_map]
  change ‖(T.range.orthogonalProjectionOnto x : E)‖ = ‖x‖
  exact T.range.norm_orthogonalProjectionOnto_apply hx

theorem spanMap_orthogonal_zero (x : E) (hx : x ∈ T.rangeᗮ) : spanMap T S hn x = 0 := by
  change rangeIsometry T S hn (T.range.orthogonalProjectionOnto x) = 0
  rw [T.range.orthogonalProjectionOnto_apply_of_mem_orthogonal hx, map_zero]

variable [CompleteSpace E] [CompleteSpace F]
theorem spanMap_adjoint_comp :
    (spanMap T S hn).adjoint.comp (spanMap T S hn) = T.range.starProjection := by
  let L := (rangeIsometry T S hn).toContinuousLinearMap
  let P := T.range.orthogonalProjectionOnto
  have hL : L.adjoint.comp L = 1 := (rangeIsometry T S hn).adjoint_comp_self
  change (L.comp P).adjoint.comp (L.comp P) = _
  rw [ContinuousLinearMap.adjoint_comp]
  rw [← ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc P.adjoint,
    hL, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]
  exact congrArg (fun Q => Q.comp P) T.range.adjoint_orthogonalProjectionOnto
end Generic
end GRR01.ActiveSpan


open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
namespace GRR01.PhysicalGramRepair
variable {m : ℕ} {d : Type*} [Fintype d] [DecidableEq d]

/-- Gram of the actual assembled original source frames. -/
def sourceGram (A : Matrix d (FullIndex m) ℂ) : FullGram m := Aᴴ * A

/-- Two source columns corresponding to a specified frame label. -/
def sourceFrame (A : Matrix d (FullIndex m) ℂ) (i : Fin m) : Matrix d (Fin 2) ℂ :=
  A.submatrix id (fun a => (i, a))

/-- Physical projector formed from the two columns of the specified source frame. -/
def sourceProjector (A : Matrix d (FullIndex m) ℂ) (i : Fin m) : Matrix d d ℂ :=
  sourceFrame A i * (sourceFrame A i)ᴴ

omit [DecidableEq d] in
theorem sourceGram_posSemidef (A : Matrix d (FullIndex m) ℂ) : (sourceGram A).PosSemidef :=
  Matrix.posSemidef_conjTranspose_mul_self A

omit [DecidableEq d] in
theorem sourceFrame_gram (A : Matrix d (FullIndex m) ℂ) (i : Fin m) :
    (sourceFrame A i)ᴴ * sourceFrame A i = block (sourceGram A) i := by
  rw [sourceFrame, Matrix.conjTranspose_submatrix]
  rw [← Matrix.submatrix_mul _ _ (fun a => (i, a)) id (fun a => (i, a))
    Function.bijective_id]
  rfl

omit [DecidableEq d] in
theorem sourceGram_diag (A : Matrix d (FullIndex m) ℂ)
    (hframes : ∀ i, (sourceFrame A i)ᴴ * sourceFrame A i = 1) :
    ∀ i, block (sourceGram A) i = 1 := by
  intro i
  rw [← sourceFrame_gram, hframes]

omit [DecidableEq d] in
theorem sourceSqrt_gram (A : Matrix d (FullIndex m) ℂ) :
    (CFC.sqrt (sourceGram A))ᴴ * CFC.sqrt (sourceGram A) = sourceGram A := by
  change star (CFC.sqrt (sourceGram A)) * CFC.sqrt (sourceGram A) = sourceGram A
  rw [(CFC.sqrt_nonneg _).isSelfAdjoint.star_eq,
    CFC.sqrt_mul_sqrt_self _ (sourceGram_posSemidef A).nonneg]

omit [DecidableEq d] in
theorem sourceSqrt_norm (A : Matrix d (FullIndex m) ℂ) (x : EuclideanSpace ℂ (FullIndex m)) :
    ‖A.toEuclideanLin x‖ = ‖(CFC.sqrt (sourceGram A)).toEuclideanLin x‖ := by
  classical
  exact GRR01.ActiveSpan.equalGram_norm A _ (sourceSqrt_gram A).symm x

/-- One map, defined from A alone, on the complete joint active source span. -/
def activeSpanIsometry (A : Matrix d (FullIndex m) ℂ) :
    A.toEuclideanLin.range →ₗᵢ[ℂ] EuclideanSpace ℂ (FullIndex m) :=
  GRR01.ActiveSpan.rangeIsometry A.toEuclideanLin
    (CFC.sqrt (sourceGram A)).toEuclideanLin (sourceSqrt_norm A)

/-- Its actual zero extension; it need not be an isometry on the full ambient space. -/
def activeSpanMap (A : Matrix d (FullIndex m) ℂ) :
    EuclideanSpace ℂ d →L[ℂ] EuclideanSpace ℂ (FullIndex m) :=
  (activeSpanIsometry A).toContinuousLinearMap.comp A.toEuclideanLin.range.orthogonalProjectionOnto

/-- Literal rectangular matrix of the active-span map. -/
def activeSpanMatrix (A : Matrix d (FullIndex m) ℂ) : Matrix (FullIndex m) d ℂ :=
  Matrix.toEuclideanLin.symm (activeSpanMap A).toLinearMap

theorem activeSpanMatrix_toEuclideanLin (A : Matrix d (FullIndex m) ℂ) :
    (activeSpanMatrix A).toEuclideanLin = (activeSpanMap A).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

omit [DecidableEq d] in
theorem activeSpanMap_image (A : Matrix d (FullIndex m) ℂ) (x : EuclideanSpace ℂ (FullIndex m)) :
    activeSpanMap A (A.toEuclideanLin x) = (CFC.sqrt (sourceGram A)).toEuclideanLin x :=
  GRR01.ActiveSpan.spanMap_image A.toEuclideanLin _ (sourceSqrt_norm A) x

omit [DecidableEq d] in
theorem activeSpanMap_norm (A : Matrix d (FullIndex m) ℂ) (x : EuclideanSpace ℂ d)
    (hx : x ∈ A.toEuclideanLin.range) : ‖activeSpanMap A x‖ = ‖x‖ :=
  GRR01.ActiveSpan.spanMap_norm A.toEuclideanLin _ (sourceSqrt_norm A) x hx

omit [DecidableEq d] in
theorem activeSpanMap_orthogonal_zero (A : Matrix d (FullIndex m) ℂ) (x : EuclideanSpace ℂ d)
    (hx : x ∈ A.toEuclideanLin.rangeᗮ) : activeSpanMap A x = 0 :=
  GRR01.ActiveSpan.spanMap_orthogonal_zero A.toEuclideanLin _ (sourceSqrt_norm A) x hx

omit [DecidableEq d] in
theorem activeSpanMap_adjoint_comp (A : Matrix d (FullIndex m) ℂ) :
    (activeSpanMap A).adjoint.comp (activeSpanMap A) = A.toEuclideanLin.range.starProjection :=
  GRR01.ActiveSpan.spanMap_adjoint_comp A.toEuclideanLin _ (sourceSqrt_norm A)

theorem activeSpanMatrix_mul (A : Matrix d (FullIndex m) ℂ) :
    activeSpanMatrix A * A = CFC.sqrt (sourceGram A) := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, activeSpanMatrix_toEuclideanLin]
  apply LinearMap.ext
  intro x
  exact activeSpanMap_image A x

theorem activeSpanMatrix_norm (A : Matrix d (FullIndex m) ℂ) (x : EuclideanSpace ℂ d)
    (hx : x ∈ A.toEuclideanLin.range) : ‖(activeSpanMatrix A).toEuclideanLin x‖ = ‖x‖ := by
  rw [activeSpanMatrix_toEuclideanLin]
  exact activeSpanMap_norm A x hx

theorem activeSpanMatrix_orthogonal_zero (A : Matrix d (FullIndex m) ℂ) (x : EuclideanSpace ℂ d)
    (hx : x ∈ A.toEuclideanLin.rangeᗮ) : (activeSpanMatrix A).toEuclideanLin x = 0 := by
  rw [activeSpanMatrix_toEuclideanLin]
  exact activeSpanMap_orthogonal_zero A x hx

theorem activeSpanMatrix_initialProjection (A : Matrix d (FullIndex m) ℂ) :
    (activeSpanMatrix A)ᴴ * activeSpanMatrix A =
      Matrix.toEuclideanLin.symm A.toEuclideanLin.range.starProjection.toLinearMap := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    activeSpanMatrix_toEuclideanLin, ContinuousLinearMap.adjoint_toLinearMap,
    Matrix.toEuclideanLin.apply_symm_apply]
  exact congrArg ContinuousLinearMap.toLinearMap (activeSpanMap_adjoint_comp A)

theorem activeSpanMatrix_sourceFrame (A : Matrix d (FullIndex m) ℂ) (i : Fin m) :
    activeSpanMatrix A * sourceFrame A i = canonicalFrame (sourceGram A) i := by
  have h := congrArg (fun M => M.submatrix id (fun a => (i, a))) (activeSpanMatrix_mul A)
  rw [Matrix.submatrix_mul _ _ id id (fun a => (i, a)) Function.bijective_id] at h
  exact h

theorem activeSpanMatrix_sourceProjector (A : Matrix d (FullIndex m) ℂ) (i : Fin m) :
    activeSpanMatrix A * sourceProjector A i * (activeSpanMatrix A)ᴴ =
      canonicalProjector (sourceGram A) i := by
  unfold sourceProjector canonicalProjector
  rw [← Matrix.mul_assoc, Matrix.mul_assoc _ (sourceFrame A i)ᴴ,
    ← Matrix.conjTranspose_mul, activeSpanMatrix_sourceFrame]

variable [NeZero m]

/-- Literal Eq14.21/15.20 physical repair bound with one constructed map for all labels.
    The input norm bound is only the upstream Gram error, not the projector conclusion. -/
theorem physicalProjector_error_min_bound (A : Matrix d (FullIndex m) ℂ)
    (hframes : ∀ i, (sourceFrame A i)ᴴ * sourceFrame A i = 1)
    (Ghat : FullGram m) (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (D : ℝ) (herr : ‖Ghat - sourceGram A‖ ≤ D) (i : Fin m) :
    ‖projector Ghat i - activeSpanMatrix A * sourceProjector A i * (activeSpanMatrix A)ᴴ‖ ≤
      min 1 (4 * Real.sqrt D) := by
  rw [activeSpanMatrix_sourceProjector]
  exact canonicalProjector_error_min_bound Ghat (sourceGram A) hhat hdiag
    (sourceGram_posSemidef A) (sourceGram_diag A hframes) D herr i

theorem exists_single_activeSpan_physical_repair (A : Matrix d (FullIndex m) ℂ)
    (hframes : ∀ i, (sourceFrame A i)ᴴ * sourceFrame A i = 1)
    (Ghat : FullGram m) (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (D : ℝ) (herr : ‖Ghat - sourceGram A‖ ≤ D) :
    ∃ J : Matrix (FullIndex m) d ℂ,
      J * A = CFC.sqrt (sourceGram A) ∧
      (∀ x ∈ A.toEuclideanLin.range, ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      (∀ x ∈ A.toEuclideanLin.rangeᗮ, J.toEuclideanLin x = 0) ∧
      (∀ i, J * sourceProjector A i * Jᴴ = canonicalProjector (sourceGram A) i) ∧
      (∀ i, (projector Ghat i).IsHermitian ∧
        projector Ghat i * projector Ghat i = projector Ghat i ∧ (projector Ghat i).rank = 2) ∧
      (∀ i, ‖projector Ghat i - J * sourceProjector A i * Jᴴ‖ ≤ min 1 (4 * Real.sqrt D)) := by
  refine ⟨activeSpanMatrix A, activeSpanMatrix_mul A, activeSpanMatrix_norm A,
    activeSpanMatrix_orthogonal_zero A, activeSpanMatrix_sourceProjector A, ?_, ?_⟩
  · intro i
    exact ⟨projector_hermitian Ghat i, projector_idempotent Ghat hhat hdiag i,
      projector_rank_two Ghat hhat hdiag i⟩
  · exact physicalProjector_error_min_bound A hframes Ghat hhat hdiag D herr

end GRR01.PhysicalGramRepair



/-! Source DRE14 Eq14.22 / DRE15 Eq15.21: the actual observed full-Gram
minimum is used to certify positivity and the sharp positive-branch bound.
The general order argument derives its square-root estimate rather than taking
an operator Lipschitz constant as a hypothesis. -/

open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder
noncomputable section
namespace GRR01.PhysicalGramRepair



variable {m : ℕ} [NeZero m]

/-- Literal minimum of the complete observed Hermitian spectrum. -/
def observedMinimum (Ghat : FullGram m) (hhat : Ghat.IsHermitian) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty hhat.eigenvalues

theorem observedMinimum_le_eigenvalue (Ghat : FullGram m) (hhat : Ghat.IsHermitian)
    (i : FullIndex m) : observedMinimum Ghat hhat ≤ hhat.eigenvalues i :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem observedMinimum_spectral_floor (Ghat : FullGram m) (hhat : Ghat.IsHermitian) :
    observedMinimum Ghat hhat • (1 : FullGram m) ≤ Ghat := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine algebraMap_le_of_le_spectrum ?_ hhat
  intro x hx
  rw [hhat.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  exact observedMinimum_le_eigenvalue Ghat hhat i


theorem observedMinimum_attained (Ghat : FullGram m) (hhat : Ghat.IsHermitian) :
    ∃ i : FullIndex m, observedMinimum Ghat hhat = hhat.eigenvalues i := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (s := Finset.univ)
    Finset.univ_nonempty hhat.eigenvalues
  exact ⟨i, hi⟩

theorem observedMinimum_mem_spectrum (Ghat : FullGram m) (hhat : Ghat.IsHermitian) :
    observedMinimum Ghat hhat ∈ spectrum ℝ Ghat := by
  obtain ⟨i, hi⟩ := observedMinimum_attained Ghat hhat
  rw [hi]
  exact hhat.eigenvalues_mem_spectrum_real i

theorem observed_gate_true_floor (Ghat G : FullGram m)
    (hhat : Ghat.IsHermitian) (hG : G.IsHermitian) (D : ℝ)
    (herr : ‖Ghat - G‖ ≤ D) :
    (observedMinimum Ghat hhat - D) • (1 : FullGram m) ≤ G := by
  have hherr : ‖G - Ghat‖ ≤ D := by rwa [norm_sub_rev]
  have hlo := (norm_error_order G Ghat hG hhat D hherr).1
  have hfloor := observedMinimum_spectral_floor Ghat hhat
  exact (show (observedMinimum Ghat hhat - D) • (1 : FullGram m) ≤
      Ghat - D • (1 : FullGram m) by
    simpa only [sub_smul] using sub_le_sub_right hfloor (D • (1 : FullGram m))).trans hlo

/-- Both positivity conclusions follow from the observed gate and original Gram error. -/
theorem observed_gate_posDef (Ghat G : FullGram m)
    (hhat : Ghat.IsHermitian) (hG : G.IsHermitian) (D : ℝ)
    (herr : ‖Ghat - G‖ ≤ D) (hgate : D < observedMinimum Ghat hhat) :
    Ghat.PosDef ∧ G.PosDef := by
  have hD : 0 ≤ D := (norm_nonneg _).trans herr
  constructor
  · rw [hhat.posDef_iff_eigenvalues_pos]
    intro i
    exact (hD.trans_lt hgate).trans_le (observedMinimum_le_eigenvalue Ghat hhat i)
  · rw [hG.posDef_iff_eigenvalues_pos]
    intro i
    have hfloor := observed_gate_true_floor Ghat G hhat hG D herr
    rw [← Algebra.algebraMap_eq_smul_one] at hfloor
    have hmin := (algebraMap_le_iff_le_spectrum hG).mp hfloor _
      (hG.eigenvalues_mem_spectrum_real i)
    exact (sub_pos.mpr hgate).trans_le hmin

theorem observed_gate_sqrt_error_sharp (Ghat G : FullGram m)
    (hhat : Ghat.IsHermitian) (hG : G.IsHermitian) (D : ℝ)
    (herr : ‖Ghat - G‖ ≤ D) (hgate : D < observedMinimum Ghat hhat) :
    ‖CFC.sqrt Ghat - CFC.sqrt G‖ ≤
      D / (Real.sqrt (observedMinimum Ghat hhat - D) + Real.sqrt (observedMinimum Ghat hhat)) := by
  rw [norm_sub_rev]
  exact sqrt_sharp_of_positive_floor G Ghat hG hhat (observedMinimum Ghat hhat) D
    (observedMinimum_spectral_floor Ghat hhat) hgate (by rwa [norm_sub_rev])

omit [NeZero m] in
/-- The source's correction is literally zero on the observed positive branch. -/
theorem correction_eq_zero_of_posSemidef (Ghat : FullGram m) (hhat : Ghat.PosSemidef) :
    correction Ghat = 0 := by
  rw [correction, CFC.posPart_neg]
  exact (CFC.negPart_eq_zero_iff Ghat hhat.isHermitian).mpr hhat.nonneg

omit [NeZero m] in
theorem repaired_eq_self_of_posSemidef (Ghat : FullGram m) (hhat : Ghat.PosSemidef) :
    repaired Ghat = Ghat := by
  rw [repaired, correction_eq_zero_of_posSemidef Ghat hhat, add_zero]

omit [NeZero m] in
theorem factor_eq_sqrt_of_posSemidef (Ghat : FullGram m) (hhat : Ghat.PosSemidef) :
    factor Ghat = CFC.sqrt Ghat := by
  rw [factor, repaired_eq_self_of_posSemidef Ghat hhat]

omit [NeZero m] in
theorem frameBlock_gram_eq_one_of_posSemidef (Ghat : FullGram m) (hhat : Ghat.PosSemidef)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    (frameBlock Ghat i)ᴴ * frameBlock Ghat i = 1 := by
  rw [frameBlock_gram Ghat hhat.isHermitian i, repaired_eq_self_of_posSemidef Ghat hhat, hdiag]

omit [NeZero m] in
/-- Identity column Gram means there is no normalization cost on this branch. -/
theorem normalizedFrame_eq_frameBlock_of_posSemidef (Ghat : FullGram m) (hhat : Ghat.PosSemidef)
    (hdiag : ∀ i, block Ghat i = 1) (i : Fin m) :
    normalizedFrame Ghat i = frameBlock Ghat i := by
  rw [normalizedFrame, frameBlock_gram_eq_one_of_posSemidef Ghat hhat hdiag i,
    inverseSqrt, CFC.rpow_eq_pow, CFC.one_rpow, Matrix.mul_one]

theorem observed_gate_canonical_frame_error_sharp (Ghat G : FullGram m)
    (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (hG : G.IsHermitian) (D : ℝ) (herr : ‖Ghat - G‖ ≤ D)
    (hgate : D < observedMinimum Ghat hhat) (i : Fin m) :
    ‖normalizedFrame Ghat i - canonicalFrame G i‖ ≤
      D / (Real.sqrt (observedMinimum Ghat hhat - D) + Real.sqrt (observedMinimum Ghat hhat)) := by
  have hp := (observed_gate_posDef Ghat G hhat hG D herr hgate).1.posSemidef
  rw [normalizedFrame_eq_frameBlock_of_posSemidef Ghat hp hdiag i]
  calc
    ‖frameBlock Ghat i - canonicalFrame G i‖ =
        ‖(CFC.sqrt Ghat - CFC.sqrt G).submatrix id (fun a => (i, a))‖ := by
      rw [frameBlock, factor_eq_sqrt_of_posSemidef Ghat hp, canonicalFrame]
      congr 1
    _ ≤ ‖CFC.sqrt Ghat - CFC.sqrt G‖ := columns_norm_le _ i
    _ ≤ _ := observed_gate_sqrt_error_sharp Ghat G hhat hG D herr hgate

theorem observed_gate_canonical_projector_error_sharp (Ghat G : FullGram m)
    (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (hG : G.IsHermitian) (hGdiag : ∀ i, block G i = 1)
    (D : ℝ) (herr : ‖Ghat - G‖ ≤ D)
    (hgate : D < observedMinimum Ghat hhat) (i : Fin m) :
    ‖projector Ghat i - canonicalProjector G i‖ ≤
      2 * D / (Real.sqrt (observedMinimum Ghat hhat - D)
          + Real.sqrt (observedMinimum Ghat hhat)) := by
  have hp := (observed_gate_posDef Ghat G hhat hG D herr hgate).2.posSemidef
  have htrue : (canonicalFrame G i)ᴴ * canonicalFrame G i = 1 := by
    rw [canonicalFrame_gram G hp i, hGdiag]
  calc
    ‖projector Ghat i - canonicalProjector G i‖ ≤
        2 * ‖normalizedFrame Ghat i - canonicalFrame G i‖ :=
      frame_projector_error_le _ _ (normalizedFrame_gram Ghat hhat hdiag i) htrue
    _ ≤ 2 * (D / (Real.sqrt (observedMinimum Ghat hhat - D) +
        Real.sqrt (observedMinimum Ghat hhat))) :=
      mul_le_mul_of_nonneg_left
        (observed_gate_canonical_frame_error_sharp Ghat G hhat hdiag hG D herr hgate i)
        (by positivity)
    _ = _ := by ring


section PhysicalEndpoint
variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Eq14.22 / Eq15.21 for the original source projectors and the one constructed J. -/
theorem observed_gate_physical_projector_error_sharp (A : Matrix d (FullIndex m) ℂ)
    (hframes : ∀ i, (sourceFrame A i)ᴴ * sourceFrame A i = 1)
    (Ghat : FullGram m) (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (D : ℝ) (herr : ‖Ghat - sourceGram A‖ ≤ D)
    (hgate : D < observedMinimum Ghat hhat) (i : Fin m) :
    ‖projector Ghat i - activeSpanMatrix A * sourceProjector A i * (activeSpanMatrix A)ᴴ‖ ≤
      2 * D / (Real.sqrt (observedMinimum Ghat hhat - D)
          + Real.sqrt (observedMinimum Ghat hhat)) := by
  rw [activeSpanMatrix_sourceProjector]
  exact observed_gate_canonical_projector_error_sharp Ghat (sourceGram A) hhat hdiag
    (sourceGram_posSemidef A).isHermitian (sourceGram_diag A hframes) D herr hgate i

/-- The actual finite maximum over source labels, as printed in the two source equations. -/
theorem observed_gate_physical_max_projector_error_sharp (A : Matrix d (FullIndex m) ℂ)
    (hframes : ∀ i, (sourceFrame A i)ᴴ * sourceFrame A i = 1)
    (Ghat : FullGram m) (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (D : ℝ) (herr : ‖Ghat - sourceGram A‖ ≤ D)
    (hgate : D < observedMinimum Ghat hhat) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin m => ‖projector Ghat i -
        activeSpanMatrix A * sourceProjector A i * (activeSpanMatrix A)ᴴ‖) ≤
      2 * D / (Real.sqrt (observedMinimum Ghat hhat - D)
          + Real.sqrt (observedMinimum Ghat hhat)) := by
  apply Finset.sup'_le
  intro i _
  exact observed_gate_physical_projector_error_sharp A hframes Ghat hhat hdiag D herr hgate i

omit [DecidableEq d] in
/-- Positive branch certificates without importing positivity, a correction estimate,
    a block normalization estimate, a square-root bound, or a desired J as premises. -/
theorem observed_gate_physical_certificates (A : Matrix d (FullIndex m) ℂ)
    (Ghat : FullGram m) (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (D : ℝ) (herr : ‖Ghat - sourceGram A‖ ≤ D)
    (hgate : D < observedMinimum Ghat hhat) :
    Ghat.PosDef ∧ (sourceGram A).PosDef ∧ correction Ghat = 0 ∧ repaired Ghat = Ghat ∧
      (∀ i, (frameBlock Ghat i)ᴴ * frameBlock Ghat i = 1) ∧
      (∀ i, normalizedFrame Ghat i = frameBlock Ghat i) := by
  have hp := observed_gate_posDef Ghat (sourceGram A) hhat
    (sourceGram_posSemidef A).isHermitian D herr hgate
  exact ⟨hp.1, hp.2, correction_eq_zero_of_posSemidef Ghat hp.1.posSemidef,
    repaired_eq_self_of_posSemidef Ghat hp.1.posSemidef,
    frameBlock_gram_eq_one_of_posSemidef Ghat hp.1.posSemidef hdiag,
    normalizedFrame_eq_frameBlock_of_posSemidef Ghat hp.1.posSemidef hdiag⟩

theorem exists_single_activeSpan_observed_gate (A : Matrix d (FullIndex m) ℂ)
    (hframes : ∀ i, (sourceFrame A i)ᴴ * sourceFrame A i = 1)
    (Ghat : FullGram m) (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (D : ℝ) (herr : ‖Ghat - sourceGram A‖ ≤ D)
    (hgate : D < observedMinimum Ghat hhat) :
    ∃ J : Matrix (FullIndex m) d ℂ,
      J * A = CFC.sqrt (sourceGram A) ∧
      (∀ x ∈ A.toEuclideanLin.range, ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      (∀ x ∈ A.toEuclideanLin.rangeᗮ, J.toEuclideanLin x = 0) ∧
      (∀ i, J * sourceProjector A i * Jᴴ = canonicalProjector (sourceGram A) i) ∧
      (∀ i, (projector Ghat i).IsHermitian ∧
        projector Ghat i * projector Ghat i = projector Ghat i ∧ (projector Ghat i).rank = 2) ∧
      (∀ i, ‖projector Ghat i - J * sourceProjector A i * Jᴴ‖ ≤
        2 * D / (Real.sqrt (observedMinimum Ghat hhat - D)
            + Real.sqrt (observedMinimum Ghat hhat))) := by
  refine ⟨activeSpanMatrix A, activeSpanMatrix_mul A, activeSpanMatrix_norm A,
    activeSpanMatrix_orthogonal_zero A, activeSpanMatrix_sourceProjector A, ?_, ?_⟩
  · intro i
    exact ⟨projector_hermitian Ghat i, projector_idempotent Ghat hhat hdiag i,
      projector_rank_two Ghat hhat hdiag i⟩
  · exact observed_gate_physical_projector_error_sharp A hframes Ghat hhat hdiag D herr hgate
end PhysicalEndpoint

end GRR01.PhysicalGramRepair


noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace C110.SingleStrength.NativeMenu
open AbphLean.GRR01.HolonomyReduction (QMat)
open AbphLean.GRR01.QuaternionMirror (RQuat)
open GRR01.PhysicalGramRepair
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- The original, ungauged source frames, before *any* chart or orientation
    alignment. Its range is the original joint physical active span. -/
def originalFrameMatrix (S : NativeMenu k p) : Matrix p (FullIndex (k+1)) ℂ :=
  fun a s => S.Q s.1 a s.2

private def frameGaugeMatrix (W : Fin (k + 1) → QMat) : FullGram (k+1) :=
  fun x y => if x.1=y.1 then W x.1 x.2 y.2 else 0

omit [Fintype p] [DecidableEq p] [Nonempty p] in
private theorem sourceFrame_mul_frameGauge (A : Matrix p (FullIndex (k + 1)) ℂ)
    (W : Fin (k + 1) → QMat) (i : Fin (k + 1)) :
    sourceFrame (A*frameGaugeMatrix W) i = sourceFrame A i*W i := by
  classical
  ext a b
  change (A*frameGaugeMatrix W) a (i,b) = (sourceFrame A i*W i) a b
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply]
  have ht (j : Fin (k+1)) :
      (∑ t : Spin, A a (j,t)*frameGaugeMatrix W (j,t) (i,b)) =
        if j=i then ∑ t : Spin, A a (i,t)*W i t b else 0 := by
    by_cases h : j=i
    · subst j
      simp [frameGaugeMatrix]
    · simp [frameGaugeMatrix,h]
  simp_rw [ht]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
  rfl

omit [Fintype p] [DecidableEq p] [Nonempty p] in
private theorem sourceFrame_ext {A B : Matrix p (FullIndex (k + 1)) ℂ}
    (h : ∀ i, sourceFrame A i = sourceFrame B i) : A=B := by
  ext a ⟨i,t⟩
  exact congrArg (fun X : Matrix p Spin ℂ => X a t) (h i)

omit [Nonempty p] in
private theorem nativeFrame_gauge_forward (S : NativeMenu k p) (H : QMat) :
    S.originalFrameMatrix * frameGaugeMatrix (fun i => (S.U 0 i)ᴴ*H) = S.nativeBlockFrame H := by
  apply sourceFrame_ext
  intro i
  rw [sourceFrame_mul_frameGauge]
  change S.Q i*((S.U 0 i)ᴴ*H) = (S.Q i*(S.U 0 i)ᴴ)*H
  exact (Matrix.mul_assoc _ _ _).symm

omit [Nonempty p] in
private theorem nativeFrame_gauge_reverse (S : NativeMenu k p) (H : QMat) (hH : H ∈ unitary QMat) :
    S.nativeBlockFrame H * frameGaugeMatrix (fun i => ((S.U 0 i)ᴴ*H)ᴴ) = S.originalFrameMatrix := by
  apply sourceFrame_ext
  intro i
  rw [sourceFrame_mul_frameGauge]
  let W := (S.U 0 i)ᴴ*H
  have hW : W∈unitary QMat :=
    (unitary QMat).mul_mem
      (by simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem (S.edgeUnitary 0 i))
      hH
  have hs : sourceFrame (S.nativeBlockFrame H) i = S.Q i*W := by
    change (S.Q i*(S.U 0 i)ᴴ)*H = S.Q i*((S.U 0 i)ᴴ*H)
    exact Matrix.mul_assoc _ _ _
  have hW' : W*Wᴴ=1 := hW.2
  change sourceFrame (S.nativeBlockFrame H) i*Wᴴ = S.Q i
  rw [hs,Matrix.mul_assoc,hW',Matrix.mul_one]

omit [Nonempty p] in
/-- The one readback map is norm-preserving on the original, not merely a
    reassigned span: right unitary coordinates and their inverses preserve
    the entire joint range, including singular aggregate Grams. -/
theorem native_gauge_range_is_original (S : NativeMenu k p) (H : QMat) (hH : H ∈ unitary QMat) :
    (S.nativeBlockFrame H).toEuclideanLin.range = S.originalFrameMatrix.toEuclideanLin.range := by
  apply le_antisymm
  · rw [← S.nativeFrame_gauge_forward H, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _
  · rw [← S.nativeFrame_gauge_reverse H hH, Matrix.toLpLin_mul_same]
    exact LinearMap.range_comp_le_range _ _

omit [Nonempty p] in
theorem native_sourceFrame_isometry (S : NativeMenu k p) (H : QMat)
    (hH : H ∈ unitary QMat) (i : Fin (k + 1)) :
    (sourceFrame (S.nativeBlockFrame H) i)ᴴ * sourceFrame (S.nativeBlockFrame H) i = 1 := by
  change (S.anchoredFrame i*H)ᴴ*(S.anchoredFrame i*H)=1
  rw [Matrix.conjTranspose_mul]
  calc
    _ = Hᴴ*((S.anchoredFrame i)ᴴ*S.anchoredFrame i)*H := by simp only [Matrix.mul_assoc]
    _ = Hᴴ*H := by rw [S.anchoredFrame_isometry,Matrix.mul_one]
    _ = 1 := hH.1

omit [Nonempty p] in
theorem native_sourceProjector_exact (S : NativeMenu k p) (H : QMat)
    (hH : H ∈ unitary QMat) (i : Fin (k + 1)) :
    sourceProjector (S.nativeBlockFrame H) i = S.Q i*(S.Q i)ᴴ :=
  S.gauged_anchored_frame_preserves_projector H hH i

theorem observed_reconstruction_diagonal_identity (R : S.SharedRadii)
    (U : NonanchorId k → RQuat) (i : Fin (k + 1)) :
    block (observedReconstructionGram R U) i = 1 := by
  change observedReconstructionBlock R U i i=1
  rw [observedReconstructionBlock,reconstructionBlockFromRadii,
      dite_eq_right (not_ne_iff.mpr rfl)]

/-- The literal printed correction, square-root, block inverse-square-root,
    and projector, with no gauge or true Gram an input to the decoder. -/
def decodedPhysicalProjector (R : S.SharedRadii) (U : NonanchorId k → RQuat) (i : Fin (k + 1)) :
    FullGram (k+1) := projector (observedReconstructionGram R U) i

/-- A single rectangular J extending an actual isometry of the original
    ungauged joint span, and physical projector outputs for every label. -/
structure OriginalSpanRepairCertificate (S : NativeMenu k p) (A : Matrix p (FullIndex (k + 1)) ℂ)
    (Ghat : FullGram (k + 1)) (D : ℝ) where
  measured_hermitian : Ghat.IsHermitian
  repaired_psd : (repaired Ghat).PosSemidef
  block_normalizers_posDef : ∀ i, ((frameBlock Ghat i)ᴴ*frameBlock Ghat i).PosDef
  /-- One rectangular comparison matrix acting isometrically on the original joint frame span. -/
  J : Matrix (FullIndex (k+1)) p ℂ
  J_frameX : J*A = CFC.sqrt (sourceGram A)
  J_original_span : ∀ x ∈ S.originalFrameMatrix.toEuclideanLin.range, ‖J.toEuclideanLin x‖=‖x‖
  J_orthogonal_zero : ∀ x ∈ S.originalFrameMatrix.toEuclideanLin.rangeᗮ, J.toEuclideanLin x=0
  J_original_projector : ∀ i, J*(S.Q i*(S.Q i)ᴴ)*Jᴴ = canonicalProjector (sourceGram A) i
  physical_rank_two : ∀ i, (projector Ghat i).IsHermitian ∧
    projector Ghat i*projector Ghat i=projector Ghat i ∧ (projector Ghat i).rank=2
  uniform_pointwise : ∀ i,
    ‖projector Ghat i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖ ≤ min 1 (4*Real.sqrt D)
  uniform_max : Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (k+1) => ‖projector Ghat i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖) ≤ min 1 (4*Real.sqrt D)
  observed_positive : D < observedMinimum Ghat measured_hermitian → ∀ i,
    ‖projector Ghat i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖ ≤
      2*D/(Real.sqrt (observedMinimum Ghat measured_hermitian-D)+Real.sqrt
          (observedMinimum Ghat measured_hermitian))
  observed_positive_max : D < observedMinimum Ghat measured_hermitian →
    Finset.univ.sup' Finset.univ_nonempty
      (fun i : Fin (k+1) => ‖projector Ghat i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖) ≤
      2*D/(Real.sqrt (observedMinimum Ghat measured_hermitian-D)+Real.sqrt
          (observedMinimum Ghat measured_hermitian))

/-- The actual physical Gram repair read back in the original space, from a
    true gauged physical frame matrix and a Hermitian identity-diagonal raw Gram. -/
def certifyOriginalSpanRepair (S : NativeMenu k p) (H : QMat) (hH : H ∈ unitary QMat)
    (Ghat : FullGram (k + 1)) (hhat : Ghat.IsHermitian) (hdiag : ∀ i, block Ghat i = 1)
    (D : ℝ) (herr : ‖Ghat - S.nativeTrueReconstructionGram H‖ ≤ D) :
    OriginalSpanRepairCertificate S (S.nativeBlockFrame H) Ghat D := by
  let A := S.nativeBlockFrame H
  have hA : ∀ i, (sourceFrame A i)ᴴ*sourceFrame A i=1 := S.native_sourceFrame_isometry H hH
  have hrange := S.native_gauge_range_is_original H hH
  have he : ‖Ghat-sourceGram A‖≤D := herr
  let J := activeSpanMatrix A
  have hJ (i : Fin (k+1)) : sourceProjector A i = S.Q i*(S.Q i)ᴴ :=
    S.native_sourceProjector_exact H hH i
  have hnear (i : Fin (k+1)) :
      ‖projector Ghat i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖ ≤ min 1 (4*Real.sqrt D) := by
    rw [← hJ i]
    exact physicalProjector_error_min_bound A hA Ghat hhat hdiag D he i
  have hsharp (hp : D < observedMinimum Ghat hhat) (i : Fin (k+1)) :
      ‖projector Ghat i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖ ≤
        2*D/(Real.sqrt (observedMinimum Ghat hhat-D)+Real.sqrt (observedMinimum Ghat hhat)) := by
    rw [← hJ i]
    exact observed_gate_physical_projector_error_sharp A hA Ghat hhat hdiag D he hp i
  refine {
    measured_hermitian := hhat
    repaired_psd := repaired_posSemidef Ghat hhat
    block_normalizers_posDef := frameBlock_gram_posDef Ghat hhat hdiag
    J := J
    J_frameX := activeSpanMatrix_mul A
    J_original_span := ?_
    J_orthogonal_zero := ?_
    J_original_projector := ?_
    physical_rank_two := ?_
    uniform_pointwise := hnear
    uniform_max := Finset.sup'_le _ _ (fun i _ => hnear i)
    observed_positive := hsharp
    observed_positive_max := fun hp => Finset.sup'_le _ _ (fun i _ => hsharp hp i) }
  · rw [← hrange]
    exact activeSpanMatrix_norm A
  · rw [← hrange]
    exact activeSpanMatrix_orthogonal_zero A
  · intro i
    rw [← hJ i]
    exact activeSpanMatrix_sourceProjector A i
  · intro i
    exact ⟨projector_hermitian Ghat i,projector_idempotent Ghat hhat hdiag i,
      projector_rank_two Ghat hhat hdiag i⟩

/-- The measured array, not an independently supplied Gram, drives the
    actual v0.3 normalization and output. -/
def certifyObservedSpanRepair (R : S.SharedRadii) (U : NonanchorId k → RQuat)
    (H : QMat) (hH : H ∈ unitary QMat) (D : ℝ)
    (herr : ‖observedReconstructionGram R U - S.nativeTrueReconstructionGram H‖ ≤ D) :
    OriginalSpanRepairCertificate S (S.nativeBlockFrame H) (observedReconstructionGram R U) D :=
  S.certifyOriginalSpanRepair H hH (observedReconstructionGram R U)
    (observed_reconstruction_isHermitian R U) (observed_reconstruction_diagonal_identity R U) D herr

/-- On normalization refusal the fixed identity data Gram makes physical
    rank-two outputs with no unsupported accuracy and no true-data input. -/
def normalizationFallbackProjector {k : ℕ} (i : Fin (k + 1)) : FullGram (k+1) :=
  projector (1 : FullGram (k+1)) i

omit [Nonempty p] in
theorem trivial_original_span_repair (S : NativeMenu k p) :
    ∃ J : Matrix (FullIndex (k+1)) p ℂ,
      (∀ x ∈ S.originalFrameMatrix.toEuclideanLin.range, ‖J.toEuclideanLin x‖ = ‖x‖) ∧
      (∀ x ∈ S.originalFrameMatrix.toEuclideanLin.rangeᗮ, J.toEuclideanLin x=0) ∧
      (∀ i : Fin (k+1), (normalizationFallbackProjector i).IsHermitian ∧
        normalizationFallbackProjector i*normalizationFallbackProjector
            i=normalizationFallbackProjector i ∧
        (normalizationFallbackProjector i).rank=2) ∧
      (∀ i : Fin (k+1), ‖normalizationFallbackProjector i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖≤1) := by
  let I : FullGram (k+1) := 1
  have hDiag (i : Fin (k+1)) : block I i=1 := by
    ext a b
    simp [I,block,Matrix.one_apply]
  let D := ‖I-S.nativeTrueReconstructionGram (1 : QMat)‖
  have hunit : (1 : QMat)∈unitary QMat := (unitary QMat).one_mem
  let C := S.certifyOriginalSpanRepair 1 hunit I Matrix.isHermitian_one hDiag D le_rfl
  refine ⟨C.J,C.J_original_span,C.J_orthogonal_zero, C.physical_rank_two,?_⟩
  intro i
  exact (C.uniform_pointwise i).trans (min_le_left _ _)

/-- With exactly two settings there is no nonanchor gain to estimate. -/
def pairOnlyReconstructionGains : NonanchorId 1 → RQuat := fun e => Fin.elim0 e

/-- The separate m=2 outcome uses the single actual clipped pair radius,
    identity anchored gains and the literal Gram repair at q=0. -/
theorem actual_two_setting_pair_readback {T : NativeMenu 1 p} (R : T.SharedRadii) :
    Fintype.card (UpperPair (Fin 2)) = 1 ∧
    Nonempty (OriginalSpanRepairCertificate T (T.nativeBlockFrame (1 : QMat))
      (observedReconstructionGram R pairOnlyReconstructionGains)
          (errorBudget T.h T.Δ T.η T.β)) := by
  have hH : (1 : QMat)∈unitary QMat := (unitary QMat).one_mem
  have hAlign (e : NonanchorId 1) :
      ‖(1 : QMat)*AbphLean.GRR01.QuaternionMirror.toMatrix
          (pairOnlyReconstructionGains e)*(1 : QMat)ᴴ-
        T.anchorGain (edgeL e) (edgeR e)‖≤0 := Fin.elim0 e
  have herr := physical_reconstruction_gram_error R pairOnlyReconstructionGains (1 : QMat) hH
    (0 : ℝ) le_rfl hAlign
  refine ⟨?_,⟨certifyObservedSpanRepair R pairOnlyReconstructionGains 1 hH _ ?_⟩⟩
  · rw [upperPair_card,Fintype.card_fin]
    decide
  · simpa only [Nat.cast_one,one_mul,add_zero] using herr

end C110.SingleStrength.NativeMenu

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ComplexConjugate
namespace C110.SingleStrength.NativeMenu.BaseTranscript
open AbphLean.GRR01.HolonomyReduction (QMat)
open GRR01.PhysicalGramRepair (FullIndex)
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

/-- The literal nonadaptive bound obtained by replacing the selected q by
    Q*, while keeping the same measured radius budget u. -/
def uniformPhysicalBudget (_R : S.BaseTranscript) : ℝ :=
  (k:ℝ)*(errorBudget S.h S.Δ S.η S.β+uniformGainEnvelope S)

/-- Replacing q by Q* changes only the bound: the same repaired physical
    projectors and the same original-span isometry certify it. -/
theorem actual_budget_replacement_bound (R : S.BaseTranscript) (hg : normalizationGate S) :
    min 1 (4*Real.sqrt R.physicalGramBudget) ≤ min 1 (4*Real.sqrt R.uniformPhysicalBudget) := by
  have h : R.physicalGramBudget≤R.uniformPhysicalBudget := R.physical_gram_budget_le_uniform hg
  exact min_le_min le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by norm_num))

/-- Frozen §5 projector estimate and its observed-positive refinement for
    both data-only selector outcomes. The one common isometry in either
    certificate is on the unchanged original joint span. -/
theorem actual_selector_physical_readback (R : S.BaseTranscript) (hg : normalizationGate S) :
    (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation = none ∧
      R.tailFlag (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg)=0 ∧
      R.selectedGainBudget=R.properFallbackBudget ∧
      ∃ H : QMat, H∈unitary QMat ∧ H.det=1 ∧
        Nonempty (OriginalSpanRepairCertificate S (S.nativeBlockFrame H)
          (observedReconstructionGram R.radii
              (searchPositiveGains R.normalizedCandidate)) R.physicalGramBudget)) ∨
    (∃ w : CandidateWord k, ∃ hw : w.admissible,
      rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation =
        some (w.toOrientation hw) ∧
      R.tailFlag (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg)=1 ∧
      R.selectedGainBudget=R.certifiedPolarBudget ∧
      ∀ O : R.radii.WordRead w.2 hw, ∃ H : QMat, H∈unitary QMat ∧ H.det=1 ∧
        Nonempty (OriginalSpanRepairCertificate S (S.nativeBlockFrame H)
          (observedReconstructionGram R.radii (R.measuredCertifiedGain w
              O.estimate)) R.physicalGramBudget)) := by
  rcases R.actual_decoded_gram_branches hg with ⟨hsel,H,hH,hd,herr⟩ | ⟨w,hw,hsel,hwproof⟩
  · left
    refine ⟨hsel,?_,?_,H,hH,hd,⟨certifyObservedSpanRepair R.radii _ H hH _ herr⟩⟩
    · rw [tailFlag,hsel]
    · rw [selectedGainBudget,hsel]
  · right
    refine ⟨w,hw,hsel,?_,?_,?_⟩
    · rw [tailFlag,hsel]
    · rw [selectedGainBudget,hsel]
    · intro O
      obtain ⟨H,hH,hd,herr⟩ := hwproof O
      exact ⟨H,hH,hd,⟨certifyObservedSpanRepair R.radii _ H hH _ herr⟩⟩

/-- On normalization refusal the protocol makes no optional orientation
    query. A fixed data-free physical choice gives the correct worst-case
    cap one on the original span without asserting any gain accuracy. -/
theorem actual_normalization_failure_physical_fallback (R : S.BaseTranscript)
    (hg : ¬normalizationGate S) :
    rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg R.rawObservation = none ∧
    R.tailFlag (rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg)=0 ∧
    ∃ J : Matrix (FullIndex (k+1)) p ℂ,
      (∀ x ∈ S.originalFrameMatrix.toEuclideanLin.range, ‖J.toEuclideanLin x‖=‖x‖) ∧
      (∀ x ∈ S.originalFrameMatrix.toEuclideanLin.rangeᗮ, J.toEuclideanLin x=0) ∧
      (∀ i : Fin (k+1), (normalizationFallbackProjector i).IsHermitian ∧
        normalizationFallbackProjector i*normalizationFallbackProjector
            i=normalizationFallbackProjector i ∧
        (normalizationFallbackProjector i).rank=2) ∧
      (∀ i : Fin (k+1), ‖normalizationFallbackProjector i-J*(S.Q i*(S.Q i)ᴴ)*Jᴴ‖≤1) := by
  obtain ⟨h0,h1⟩ := R.normalization_failure_no_orientation_read hg
  exact ⟨h0,h1,S.trivial_original_span_repair⟩

end C110.SingleStrength.NativeMenu.BaseTranscript

noncomputable section
namespace C110.Resources

/-- Frozen Appendix E, with κ=m−1 and N=choose(m−1,2). -/
def targetR (κ δ : ℝ) : ℝ := δ^2/(16*κ)
/-- Intermediate Appendix E perturbation budget enforcing all required repair bounds. -/
def targetB (N R : ℝ) : ℝ :=
  min (1/2) (min (R/8) (min (R^2/(384*N)) (min (R^2/(48*12884901891))
    (R^3/(512*(3:ℝ)^(3/2:ℝ)*49152*307)))))
/-- Scalar error target enforcing the Gram budget and the radius normalization bound. -/
def targetU (ρ N R : ℝ) : ℝ :=
  min (R/4) (min (ρ*targetB N R/(1152*N)) (ρ/(2304*N)))

/-- Ordinary coupling strength equal to a sixth of the gap times the scalar error target. -/
def ordinaryStrength (Δ u : ℝ) : ℝ := Δ*u/6
/-- Ordinary slope error budget from finite coupling, absolute read error and proportional
read error. -/
def ordinaryError (h Δ η β : ℝ) : ℝ := 2*h/Δ+η/h+β
/-- Protected scalar target clipped by the promised overlap floor. -/
def protectedT (ρ u : ℝ) : ℝ := min u (ρ/256)
/-- Protected coupling strength chosen from the gap, overlap floor and scalar target. -/
def protectedStrength (Δ ρ t : ℝ) : ℝ := Δ*Real.sqrt ((ρ/16)*t/36)
/-- Protected slope-error expression with quadratic coupling and read-error terms. -/
def protectedError (h Δ ρ η β : ℝ) : ℝ := 12*h^2/((ρ/16)*Δ^2)+5*η/h+3*β

theorem three_three_halves : (3:ℝ)^(3/2:ℝ) = 3*Real.sqrt 3 := by
  rw [show (3/2:ℝ)=1+1/2 by norm_num, Real.rpow_add (by norm_num : (0:ℝ)<3),
    Real.rpow_one,← Real.sqrt_eq_rpow]

theorem targetB_spec {N R : ℝ} (hN : 0 < N) (hR : 0 < R) :
    0 < targetB N R ∧ targetB N R ≤ 1 / 2 ∧ targetB N R ≤ R / 8 ∧
      targetB N R ≤ R ^ 2 / (384 * N) ∧ targetB N R ≤ R ^ 2 / (48 * 12884901891) ∧
      targetB N R ≤ R ^ 3 / (512 * (3 : ℝ) ^ (3 / 2 : ℝ) * 49152 * 307) := by
  unfold targetB
  refine ⟨lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity)))),min_le_left _ _,?_⟩
  exact ⟨(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_left _ _))),
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
        (min_le_right _ _)))⟩

theorem targetU_spec {ρ N R : ℝ} (hρ : 0 < ρ) (hN : 0 < N) (hR : 0 < R) :
    0<targetU ρ N R ∧ targetU ρ N R≤R/4 ∧
      targetU ρ N R≤ρ*targetB N R/(1152*N) ∧ targetU ρ N R≤ρ/(2304*N) := by
  have hb := (targetB_spec hN hR).1
  unfold targetU
  exact ⟨lt_min (by positivity) (lt_min (by positivity) (by positivity)),
    min_le_left _ _,(min_le_right _ _).trans (min_le_left _ _),
    (min_le_right _ _).trans (min_le_right _ _)⟩

theorem ordinary_prescribed_budget {ρ N R Δ η β : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N) (hR : 0 < R) (hΔ : 0 < Δ)
    (hη : η ≤ Δ * (targetU ρ N R) ^ 2 / 18) (hβ : β ≤ targetU ρ N R / 3) :
    let u := targetU ρ N R
    let h := ordinaryStrength Δ u
    0<h ∧ h≤Δ/4 ∧ ordinaryError h Δ η β≤u := by
  let u := targetU ρ N R
  let h := ordinaryStrength Δ u
  have hN0 : 0<N := lt_of_lt_of_le zero_lt_one hN
  obtain ⟨hu,_,_,hu3⟩ := targetU_spec hρ hN0 hR
  have hh : 0<h := by unfold h ordinaryStrength; positivity
  have huSmall : u≤1 := hu3.trans
    ((div_le_iff₀ (by positivity : 0<2304*N)).mpr (by linarith))
  have hhsmall : h≤Δ/4 := by
    change Δ*u/6≤Δ/4
    have hmul := mul_le_mul_of_nonneg_left huSmall hΔ.le
    linarith
  have hv : 2*h/Δ=u/3 := by
    dsimp only [h,ordinaryStrength]
    field_simp
    ring
  have he : η/h≤u/3 := by
    apply (div_le_iff₀ hh).mpr
    calc
      η ≤ Δ*u^2/18 := hη
      _ = (u/3)*h := by unfold h ordinaryStrength; ring
  refine ⟨hh,hhsmall,?_⟩
  unfold ordinaryError
  rw [hv]
  have hb : β≤u/3 := hβ
  linarith

/-- Appendix E. The numerical bound uses the same envelope as the actual
    selector and the same m−1 block row constant, including the cube-root case. -/
theorem targetU_implies_actual_envelope {ρ N κ δ u : ℝ}
    (hρ : 0 < ρ) (hN : 1 ≤ N) (hκ : 0 < κ) (hδ : 0 < δ) (hu0 : 0 ≤ u)
    (hu : u ≤ targetU ρ N (targetR κ δ)) :
    let τ := 72*u/ρ
    let b := 16*N*τ
    let Sstar := max (Real.sqrt (12884901891*b))
      ((4*49152*(τ+306*b))^(1/3:ℝ))
    let Qstar := b+Real.sqrt (6*N*b)+2*Real.sqrt 3*Sstar
    let D := κ*(u+Qstar)
    τ≤1/(32*N) ∧ b≤targetB N (targetR κ δ) ∧
      2*Real.sqrt 3*Sstar≤targetR κ δ/2 ∧ D≤δ^2/16 ∧
      min 1 (4*Real.sqrt D)≤δ := by
  let R := targetR κ δ
  let τ := 72*u/ρ
  let b := 16*N*τ
  let ν := τ+306*b
  let w := 4*49152*ν
  let t := Real.sqrt 3
  let a := R/(4*t)
  let Sstar := max (Real.sqrt (12884901891*b)) (w^(1/3:ℝ))
  let Qstar := b+Real.sqrt (6*N*b)+2*t*Sstar
  let D := κ*(u+Qstar)
  have hN0 : 0<N := lt_of_lt_of_le zero_lt_one hN
  have hR : 0<R := by unfold R targetR; positivity
  obtain ⟨_,hUR,hUB,hUG⟩ := targetU_spec hρ hN0 hR
  obtain ⟨_,_,hB2,hB3,hB4,hB5⟩ := targetB_spec hN0 hR
  have hτ0 : 0≤τ := by unfold τ; positivity
  have hb0 : 0≤b := by unfold b; positivity
  have hw0 : 0≤w := by unfold w ν; positivity
  have ht : 0<t := by unfold t; positivity
  have ht2 : t^2=3 := Real.sq_sqrt (by norm_num)
  have ha : 0≤a := by unfold a; positivity
  have hτ : τ≤1/(32*N) := by
    have h := (le_div_iff₀ (by positivity : 0<2304*N)).mp (hu.trans hUG)
    have hs : τ*ρ=72*u := div_mul_cancel₀ _ hρ.ne'
    apply (le_div_iff₀ (by positivity : 0<32*N)).mpr
    apply le_of_mul_le_mul_right _ hρ
    rw [mul_comm τ (32*N),mul_assoc,hs]
    nlinarith only [h]
  have hb : b≤targetB N R := by
    have h := (le_div_iff₀ (by positivity : 0<1152*N)).mp (hu.trans hUB)
    have htρ : τ*ρ=72*u := div_mul_cancel₀ _ hρ.ne'
    apply le_of_mul_le_mul_right _ hρ
    change (16*N*τ)*ρ ≤ _
    rw [mul_assoc,htρ]
    nlinarith only [h]
  have hta : 2*t*a=R/2 := by
    unfold a
    field_simp [ht.ne']
    ring
  have hν : ν≤307*b := by
    have hbc : τ≤b := by
      change τ≤16*N*τ
      have := mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ 16*N by linarith) hτ0
      simpa only [one_mul] using this
    unfold ν
    linarith
  have hsqr : Real.sqrt (12884901891*b)≤a := by
    have h := (le_div_iff₀ (by norm_num : (0:ℝ)<48*12884901891)).mp (hb.trans hB4)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) ha).mp
    rw [Real.sq_sqrt (by positivity : 0≤12884901891*b)]
    have haa : a^2=R^2/48 := by
      unfold a
      rw [div_pow]
      rw [mul_pow,ht2]
      norm_num
    rw [haa]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<48)).mpr
    linarith
  have hcub : w^(1/3:ℝ)≤a := by
    rw [one_div,Real.rpow_inv_le_iff_of_pos hw0 ha (by norm_num : (0:ℝ)<3)]
    change w≤a^((3:ℕ):ℝ)
    rw [Real.rpow_natCast]
    have ht3 : t^3=3*t := by rw [pow_succ,ht2]
    have hB5' : targetB N R≤R^3/(512*(3*t)*49152*307) := by
      simpa only [three_three_halves] using hB5
    have hp : 0 < (512:ℝ)*(3*t)*49152*307 := by positivity
    have hBmul := (le_div_iff₀ hp).mp (hb.trans hB5')
    unfold a
    rw [div_pow]
    apply (le_div_iff₀ (pow_pos (mul_pos (by norm_num) ht) 3)).mpr
    calc
      w*(4*t)^3 ≤ (4*49152*(307*b))*(4*t)^3 := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hν (by norm_num))
            (by positivity)
      _ = b*(512*(3*t)*49152*307)/2 := by rw [mul_pow,ht3]; ring
      _ ≤ R^3 := by
        have hnonneg : 0≤b*(512*(3*t)*49152*307) := mul_nonneg hb0 hp.le
        linarith
  have hS : 2*t*Sstar≤R/2 := by
    rw [← hta]
    exact mul_le_mul_of_nonneg_left (max_le hsqr hcub) (by positivity)
  have hNterm : Real.sqrt (6*N*b)≤R/8 := by
    have h := (le_div_iff₀ (by positivity : 0<384*N)).mp (hb.trans hB3)
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity : 0≤6*N*b)]
    have he : (R/8)^2=R^2/64 := by ring
    rw [he]
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<64)).mpr
    linarith
  have hsum : u+Qstar≤R := by
    have huu : u≤R/4 := hu.trans hUR
    have hbb : b≤R/8 := hb.trans hB2
    unfold Qstar
    linarith
  have hD : D≤δ^2/16 := by
    calc
      D ≤ κ*R := mul_le_mul_of_nonneg_left hsum hκ.le
      _ = δ^2/16 := by unfold R targetR; field_simp
  have hD0 : 0≤D := by
    unfold D Qstar
    have hs0 : 0≤Sstar := (Real.sqrt_nonneg _).trans (le_max_left _ _)
    positivity
  have hroot : Real.sqrt D≤δ/4 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hD0]
    nlinarith only [hD]
  have hf : 4*Real.sqrt D≤δ := by linarith only [hroot]
  exact ⟨hτ,hb,hS,hD,(min_le_right _ _).trans hf⟩

theorem protected_prescribed_budget {ρ N R Δ η β : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hN : 1 ≤ N) (hR : 0 < R) (hΔ : 0 < Δ)
    (hη : η ≤ protectedStrength Δ ρ (protectedT ρ (targetU ρ N R)) *
      protectedT ρ (targetU ρ N R) / 15) (hβ : β ≤ protectedT ρ (targetU ρ N R) / 9) :
    let u := targetU ρ N R
    let t := protectedT ρ u
    let h := protectedStrength Δ ρ t
    0<h ∧ h≤Δ/8 ∧ h≤(ρ/16)*Δ/4 ∧ protectedError h Δ ρ η β≤u ∧
      2*h/Δ+η/h+β+protectedError h Δ ρ η β≤ρ/64 := by
  let u := targetU ρ N R
  let t := protectedT ρ u
  let x := (ρ/16)*t/36
  let h := protectedStrength Δ ρ t
  have hu := (targetU_spec hρ (lt_of_lt_of_le zero_lt_one hN) hR).1
  have ht : 0<t := lt_min hu (by positivity)
  have htu : t≤u := min_le_left _ _
  have htρ : t≤ρ/256 := min_le_right _ _
  have hx : 0<x := by unfold x; positivity
  have hh : 0<h := by unfold h protectedStrength; exact mul_pos hΔ (Real.sqrt_pos.2 hx)
  have hlow : Real.sqrt x≤ρ/384 := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt hx.le]
    unfold x
    have hp := mul_le_mul_of_nonneg_left htρ (le_of_lt hρ)
    nlinarith only [hp]
  have hhρ : h≤Δ*ρ/384 := by
    have hmul := mul_le_mul_of_nonneg_left hlow hΔ.le
    change Δ*Real.sqrt x≤_
    linarith
  have hhD : h≤Δ/8 := by
    have hmul := mul_le_mul_of_nonneg_left hρ1 hΔ.le
    linarith
  have hhg : h≤(ρ/16)*Δ/4 := by
    have hp : 0≤Δ*ρ := mul_nonneg hΔ.le hρ.le
    nlinarith
  have hbias : 12*h^2/((ρ/16)*Δ^2)=t/3 := by
    change 12*(Δ*Real.sqrt x)^2/((ρ/16)*Δ^2)=t/3
    rw [mul_pow,Real.sq_sqrt hx.le]
    unfold x
    field_simp
    ring
  have hηt : η/h≤t/15 := by
    apply (div_le_iff₀ hh).mpr
    have hz : η≤h*t/15 := hη
    linarith
  have hβt : β≤t/9 := hβ
  have hsum : protectedError h Δ ρ η β≤t := by
    unfold protectedError
    rw [hbias]
    have hscaled : 5*η/h=5*(η/h) := by ring
    rw [hscaled]
    linarith
  have hv : 2*h/Δ≤ρ/192 := by
    apply (div_le_iff₀ hΔ).mpr
    nlinarith only [hhρ]
  exact ⟨hh,hhD,hhg,hsum.trans htu,by linarith⟩

end C110.Resources

noncomputable section
open Matrix Filter Set
open scoped MatrixOrder Matrix.Norms.L2Operator Topology
namespace C110.SingleStrength
variable {κ p : Type*} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  [Fintype p] [DecidableEq p] [Nonempty p]

/-- The exact right-hand limiting slope is the true first-order compressed
    minimum. This is a limit, and not a raw finite-strength observation. -/
theorem routed_ideal_positive_strength_slope
    (H : κ → Matrix p p ℂ) (Q : κ → Matrix p Spin ℂ) (K : Matrix κ κ ℝ)
    (hHherm : ∀ i, (H i).IsHermitian)
    (hQ : ∀ i, (Q i)ᴴ * Q i = 1) (hHQ : ∀ i, H i * (Q i * (Q i)ᴴ) = 0)
    (hKs : ∀ i j, K i j = K j i) (hKn : ‖K‖ ≤ 1)
    (Δ : ℝ) (hΔ : 0 < Δ) (hgap : ∀ i, (H i - Δ • (1 - Q i * (Q i)ᴴ)).PosSemidef) :
    let E := fun h : ℝ => minimum (physicalOperator H K h)
        (physicalOperator_hermitian H K h hHherm hKs)
    let μ := minimum (physicalCompression Q K)
      (compress_hermitian (physicalFrame Q) (routedPerturbation K) (routed_hermitian K hKs))
    Tendsto (fun h => E h/h) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 μ) := by
  let E := fun h : ℝ => minimum (physicalOperator H K h)
      (physicalOperator_hermitian H K h hHherm hKs)
  let μ := minimum (physicalCompression Q K)
    (compress_hermitian (physicalFrame Q) (routedPerturbation K) (routed_hermitian K hKs))
  have hr : Iio (Δ/4) ∈ 𝓝 (0:ℝ) := Iio_mem_nhds (by positivity)
  have hb : ∀ᶠ h in 𝓝[Set.Ioi (0:ℝ)] 0, ‖E h/h-μ‖≤2*h/Δ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hr] with h hh hlt
    have hh' : 0<h := hh
    have hsmall : h≤Δ/4 := le_of_lt hlt
    have hy : |E h-minimum (physicalOperator H K h)
        (physicalOperator_hermitian H K h hHherm hKs)| ≤ (0:ℝ)+h*0 := by simp [E]
    have he := routed_single_strength_minimum H Q K hHherm hQ hHQ hKs hKn Δ h 0 0 (E h)
      hΔ hh' hsmall hgap hy
    simpa only [μ,Real.norm_eq_abs,errorBudget,zero_div,add_zero] using he
  have hl : Tendsto (fun h : ℝ => 2*h/Δ) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 0) := by
    have hc : Continuous (fun h : ℝ => 2*h/Δ) := by fun_prop
    simpa only [mul_zero,zero_div] using
      (hc.continuousAt (x:=0)).tendsto.mono_left nhdsWithin_le_nhds
  have ht := squeeze_zero_norm' hb hl
  simpa only [sub_add_cancel,zero_add] using
    ht.add (tendsto_const_nhds : Tendsto (fun _ : ℝ => μ) (𝓝[Set.Ioi (0:ℝ)] 0) (𝓝 μ))

end C110.SingleStrength

noncomputable section
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexConjugate
namespace C110.SingleStrength.NativeMenu
open AbphLean.GRR01.HolonomyReduction (QMat)
open AbphLean.GRR01.QuaternionMirror (RQuat)
open GRR01.PhysicalGramRepair (projector)
open C110.Resources
variable {k : ℕ} {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]
variable {S : NativeMenu k p}

omit [Nonempty p] in
theorem rho_le_one_of_nonanchor (S : NativeMenu k p) (hN : 0 < EdgeCount k) : S.rho≤1 := by
  let a : NonanchorId k := ⟨0,hN⟩
  have ht := S.hr (edgeL a) (edgeR a) (edgeL_lt_edgeR a).ne
  exact ht.1.trans ht.2

theorem edgeCount_positive_of_two_le (hk : 2 ≤ k) : 0 < EdgeCount k := Nat.choose_pos hk

theorem k_positive_of_edges (hN : 0 < EdgeCount k) : (0:ℝ)<k := by
  have hn : 0<k := by
    cases k with
    | zero => norm_num [EdgeCount] at hN
    | succ k => exact Nat.succ_pos k
  exact_mod_cast hn

/-- Appendix E scalar target evaluated at this menu's overlap floor and edge count. -/
def ordinaryResourceTarget (S : NativeMenu k p) (δ : ℝ) : ℝ :=
  targetU S.rho (EdgeCount k : ℝ) (targetR (k:ℝ) δ)

/-- Leave H, Q, overlap radii and gains unchanged; choose just the actual
    common strength and the measurement/controller allowances in Appendix E. -/
def ordinaryRecipeMenu (S : NativeMenu k p) (δ : ℝ) (hδ : 0 < δ) (hN : 0 < EdgeCount k)
    (η β : ℝ) (hη0 : 0 ≤ η) (hβ0 : 0 ≤ β)
    (hη : η ≤ S.Δ * (S.ordinaryResourceTarget δ) ^ 2 / 18)
    (hβ : β ≤ S.ordinaryResourceTarget δ / 3) : NativeMenu k p := by
  have hNr : (1:ℝ)≤(EdgeCount k:ℝ) := by exact_mod_cast hN
  have hk := k_positive_of_edges hN
  have hR : 0<targetR (k:ℝ) δ := by unfold targetR; positivity
  have h := ordinary_prescribed_budget S.hρ (S.rho_le_one_of_nonanchor hN) hNr hR S.hΔ hη hβ
  exact { S with
    h := ordinaryStrength S.Δ (S.ordinaryResourceTarget δ)
    η := η
    β := β
    hh := h.1
    hsmall := h.2.1
    hη := hη0
    hβ := hβ0 }

/-- An honest-noiseless transcript is a witness the typed query schedule is
    nonempty; the guarantees below are for *every* allowed noisy transcript. -/
def possibleWordRead (A : S.SharedRadii) {n : ℕ} [NeZero n] (w : ZMod n → Fin (k + 1))
    (hw : ∀ i, w i ≠ w (i + 1)) : A.WordRead w hw :=
  ⟨A.wordMinimum w hw,by
    rw [sub_self,abs_zero]
    exact add_nonneg S.hη (mul_nonneg S.hh.le S.hβ)⟩

/-- An admissible base transcript witnessing that the menu's observation conditions are
consistent. -/
def possibleBaseTranscript (S : NativeMenu k p) : S.BaseTranscript := by
  let A : S.SharedRadii := ⟨fun e => sourcePairMinimum S.H S.hHerm e.1.1 e.1.2 S.h,by
    intro e
    rw [sub_self,abs_zero]
    exact add_nonneg S.hη (mul_nonneg S.hh.le S.hβ)⟩
  exact ⟨A,fun i => possibleWordRead A (triWord i) (triWord_legal i),
    fun e => possibleWordRead A (dotWord e.1.1 e.1.2) (dotWord_legal e.1.1 e.1.2)⟩

/-- The literal ordinary envelope at the actual recipe menu, not just a
    scalar surrogate with independent gain or noise assumptions. -/
theorem ordinary_recipe_actual_budget (S : NativeMenu k p) (δ : ℝ) (hδ : 0 < δ)
    (hN : 0 < EdgeCount k)
    (η β : ℝ) (hη0 : 0 ≤ η) (hβ0 : 0 ≤ β)
    (hη : η ≤ S.Δ * (S.ordinaryResourceTarget δ) ^ 2 / 18)
    (hβ : β ≤ S.ordinaryResourceTarget δ / 3) :
    let T := S.ordinaryRecipeMenu δ hδ hN η β hη0 hβ0 hη hβ
    BaseTranscript.normalizationGate T ∧
      (∀ R : T.BaseTranscript, R.uniformPhysicalBudget≤δ^2/16 ∧
        min 1 (4*Real.sqrt R.uniformPhysicalBudget)≤δ) := by
  let T := S.ordinaryRecipeMenu δ hδ hN η β hη0 hβ0 hη hβ
  let u := errorBudget T.h T.Δ T.η T.β
  have hu0 : 0≤u := by
    unfold u errorBudget
    have hh := T.hh
    have hd := T.hΔ
    have he := T.hη
    have hb := T.hβ
    positivity
  have hNr : (1:ℝ)≤(EdgeCount k:ℝ) := by exact_mod_cast hN
  have hk := k_positive_of_edges hN
  have hR : 0<targetR (k:ℝ) δ := by unfold targetR; positivity
  have hu := (ordinary_prescribed_budget S.hρ (S.rho_le_one_of_nonanchor hN) hNr hR S.hΔ hη hβ).2.2
  have huu : u≤S.ordinaryResourceTarget δ := hu
  obtain ⟨hτ,_,_,hD,herr⟩ := targetU_implies_actual_envelope S.hρ hNr hk hδ hu0 huu
  exact ⟨⟨hN,hτ⟩,fun _ => ⟨hD,herr⟩⟩

namespace BaseTranscript

/-- Exact ordinary selector specialized to the menu calibration and independent of any
hidden gain. -/
def exactOrdinarySelector (_R : S.BaseTranscript) : (BaseQuery k → ℝ)
    → Option (OrientationWord k) :=
  rawCandidateSelector S.rho S.h S.noiseBudget S.noiseBudget_nonneg

/-- This is the actual initialized decoder output. The same certificate
    proves a physical rank-two output and J on the original joint span. -/
def AccuracyOnObservedGains (R : S.BaseTranscript) (U : NonanchorId k → RQuat) (δ : ℝ) : Prop :=
  ∃ H : QMat, H∈unitary QMat ∧ H.det=1 ∧
    ∃ C : OriginalSpanRepairCertificate S (S.nativeBlockFrame H)
        (observedReconstructionGram R.radii U) R.physicalGramBudget,
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin (k+1) => ‖decodedPhysicalProjector R.radii U i-
          C.J*(S.Q i*(S.Q i)ᴴ)*C.Jᴴ‖) ≤ δ

/-- Exact one-strength query count, true controller norms and the achieved projector
    tolerance, tied to the same actual one-strength raw selector. -/
structure OrdinaryCountAndAccuracy (R : S.BaseTranscript) (δ : ℝ) : Prop where
  rawCount : Fintype.card (QueryWithOrientation k (R.tailFlag R.exactOrdinarySelector)) ≤
    (k+1).choose 2+k.choose 2+(k.choose 2).choose 2+1
  pairNorm : ‖pairController‖ = 1
  triangleNorm : ∀ i : NonanchorId k, ‖R.radii.calibratedWord (triWord i) (triWord_legal i)‖≤1
  dotNorm : ∀ e : UpperPair (NonanchorId k),
    ‖R.radii.calibratedWord (dotWord e.1.1 e.1.2) (dotWord_legal e.1.1 e.1.2)‖≤1
  branches :
    (R.exactOrdinarySelector R.rawObservation=none ∧ R.tailFlag R.exactOrdinarySelector=0 ∧
      R.AccuracyOnObservedGains (searchPositiveGains R.normalizedCandidate) δ) ∨
    (∃ w : CandidateWord k, ∃ hw : w.admissible,
      R.exactOrdinarySelector R.rawObservation=some (w.toOrientation hw) ∧
      R.tailFlag R.exactOrdinarySelector=1 ∧
      ‖R.radii.calibratedWord w.2 hw‖≤1 ∧
      (Nonempty (R.radii.WordRead w.2 hw)) ∧
      ∀ O : R.radii.WordRead w.2 hw,
          R.AccuracyOnObservedGains (R.measuredCertifiedGain w O.estimate) δ)

theorem physical_readback_count_and_target (R : S.BaseTranscript) (δ : ℝ)
    (hg : normalizationGate S) (hδ : min 1 (4 * Real.sqrt R.uniformPhysicalBudget) ≤ δ) :
    R.OrdinaryCountAndAccuracy δ := by
  obtain ⟨hp,ht,hp2⟩ := R.controller_base_norms
  have hβ := (R.actual_budget_replacement_bound hg).trans hδ
  have hcnt := (count_with_optional_orientation k (R.tailFlag R.exactOrdinarySelector)).2
  refine ⟨hcnt,hp,ht,hp2,?_⟩
  rcases R.actual_selector_physical_readback hg with
      ⟨h0,hn,_,H,hH,hd,hC⟩ | ⟨w,hw,hsel,h1,_,hproof⟩
  · obtain ⟨C⟩ := hC
    exact Or.inl ⟨h0,hn,H,hH,hd,C,C.uniform_max.trans hβ⟩
  · have hO : R.radii.WordRead w.2 hw := possibleWordRead R.radii w.2 hw
    have hnorm := (R.adaptive_word_error (w.toOrientation hw) hO).1
    right
    refine ⟨w,hw,hsel,h1,hnorm,⟨hO⟩,?_⟩
    intro O
    obtain ⟨H,hH,hd,⟨C⟩⟩ := hproof O
    exact ⟨H,hH,hd,C,C.uniform_max.trans hβ⟩

end BaseTranscript

/-- Frozen Appendix E ordinary recipe. At the actual prescribed strength,
    every legal transcript has the printed rank-uniform accuracy and count. -/
theorem ordinary_appendixE_finite_count_and_accuracy (S : NativeMenu k p) (δ : ℝ)
    (hδ : 0 < δ) (hN : 0 < EdgeCount k)
    (η β : ℝ) (hη0 : 0 ≤ η) (hβ0 : 0 ≤ β)
    (hη : η ≤ S.Δ * (S.ordinaryResourceTarget δ) ^ 2 / 18)
    (hβ : β ≤ S.ordinaryResourceTarget δ / 3) :
    let T := S.ordinaryRecipeMenu δ hδ hN η β hη0 hβ0 hη hβ
    T.H=S.H ∧ T.Q=S.Q ∧ T.U=S.U ∧ T.r=S.r ∧
      T.h=ordinaryStrength S.Δ (S.ordinaryResourceTarget δ) ∧
      0<T.h ∧ T.h≤T.Δ/4 ∧
      BaseTranscript.normalizationGate T ∧ Nonempty T.BaseTranscript ∧
      ∀ R : T.BaseTranscript, R.OrdinaryCountAndAccuracy δ := by
  let T := S.ordinaryRecipeMenu δ hδ hN η β hη0 hβ0 hη hβ
  have h := S.ordinary_recipe_actual_budget δ hδ hN η β hη0 hβ0 hη hβ
  exact ⟨rfl,rfl,rfl,rfl,rfl,T.hh,T.hsmall,h.1,⟨T.possibleBaseTranscript⟩,
    fun R => R.physical_readback_count_and_target δ h.1 (h.2 R).2⟩

/-- Any requested accuracy has a strictly positive finite-strength and
    positive-tolerance ordinary protocol on the unchanged native menu. -/
theorem some_positive_ordinary_resource_reconstruction (S : NativeMenu k p) (δ : ℝ)
    (hδ : 0 < δ) (hN : 0 < EdgeCount k) :
    ∃ T : NativeMenu k p, T.H=S.H ∧ T.Q=S.Q ∧ T.U=S.U ∧ T.r=S.r ∧
      T.rho=S.rho ∧ T.Δ=S.Δ ∧ 0<T.η ∧ 0<T.β ∧ BaseTranscript.normalizationGate T ∧
      Nonempty T.BaseTranscript ∧ ∀ R : T.BaseTranscript, R.OrdinaryCountAndAccuracy δ := by
  let u := S.ordinaryResourceTarget δ
  have hk := k_positive_of_edges hN
  have hR : 0<targetR (k:ℝ) δ := by unfold targetR; positivity
  have hNr : 0<(EdgeCount k:ℝ) := by exact_mod_cast hN
  have hu : 0<u := (targetU_spec S.hρ hNr hR).1
  let η := S.Δ*u^2/18
  let β := u/3
  have he : 0<η := by unfold η; have hd := S.hΔ; positivity
  have hb : 0<β := by unfold β; positivity
  let T := S.ordinaryRecipeMenu δ hδ hN η β he.le hb.le le_rfl le_rfl
  obtain ⟨_,_,_,_,_,_,_,hg,hn,hr⟩ :=
    S.ordinary_appendixE_finite_count_and_accuracy δ hδ hN η β he.le hb.le le_rfl le_rfl
  exact ⟨T,rfl,rfl,rfl,rfl,rfl,rfl,he,hb,hg,hn,hr⟩

/-- Printed R2 bookkeeping for two pair slots and three slots per selected
    word. This is a cardinality statement, not a replacement acquisition or
    readback proof for the independent protected protocol. -/
abbrev ProtectedQuerySlots (k : ℕ) (extra : Fin 2) :=
  (UpperPair (Fin (k+1)) × Fin 2) ⊕
    (((NonanchorId k ⊕ UpperPair (NonanchorId k)) ⊕ Fin extra.val) × Fin 3)

theorem protected_slots_exact_count (k : ℕ) (extra : Fin 2) :
    Fintype.card (ProtectedQuerySlots k extra) =
      2*(k+1).choose 2+3*(k.choose 2+(k.choose 2).choose 2+extra.val) ∧
    Fintype.card (ProtectedQuerySlots k extra)≤
      2*(k+1).choose 2+3*(k.choose 2+(k.choose 2).choose 2+1) := by
  have he : Fintype.card (ProtectedQuerySlots k extra) =
      2*(k+1).choose 2+3*(k.choose 2+(k.choose 2).choose 2+extra.val) := by
    simp only [ProtectedQuerySlots,Fintype.card_sum,Fintype.card_prod,
        upperPair_card,Fintype.card_fin,
      NonanchorId]
    omega
  refine ⟨he,?_⟩
  rw [he]
  have h := extra.isLt
  omega

end C110.SingleStrength.NativeMenu


/- These identities are used as local computational rules in the historical proof sections.
At the combined module boundary, retain the theorems but use the canonical global
dot-product and one-slot determinant simplifications instead of competing rules. -/
