/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C149.C149DRE41InputSandwich
public import LeanPool.C149.C003B.QuantumEntropy
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# DRE41 physical input logarithm

The fixed-frame input sandwich bounds the operator logarithm and gives a normalized
cross-entropy limit for the physical reference witness.
-/

@[expose] public section

noncomputable section
open Matrix Filter
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology

namespace C149.DRE41.InputLog
open C149.DRE41.InputSandwich
open C149.DRE41.PhysicalWitness
variable {H J : Type*} [Fintype H] [DecidableEq H] [Fintype J] [DecidableEq J]

private def extend (U : Matrix H J ℂ) (hU : Uᴴ * U = 1) :
    Matrix J J ℂ →⋆ₙₐ[ℂ] Matrix H H ℂ where
  toFun A := U * A * Uᴴ
  map_zero' := by simp
  map_add' A B := by simp [Matrix.mul_add, Matrix.add_mul]
  map_mul' A B := by
    calc
      U * (A * B) * Uᴴ = U * A * (Uᴴ * U) * B * Uᴴ := by
        rw [hU]; simp only [Matrix.one_mul, Matrix.mul_assoc]
      _ = (U * A * Uᴴ) * (U * B * Uᴴ) := by simp only [Matrix.mul_assoc]
  map_smul' z A := by simp [Matrix.mul_smul, Matrix.smul_mul]
  map_star' A := by simp [star_eq_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

private lemma cfc_extend (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    {A : Matrix J J ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) (hf0 : f 0 = 0) :
    cfc f (U * A * Uᴴ) = U * cfc f A * Uᴴ := by
  let φ := extend U hU
  have hφ : Continuous φ := by
    change Continuous (fun X : Matrix J J ℂ => U * X * Uᴴ)
    fun_prop
  have hφA : (φ A).IsHermitian := isHermitian_mul_mul_conjTranspose U hA
  have hcA : ContinuousOn f (quasispectrum ℝ A) := by
    rw [quasispectrum_eq_spectrum_union_zero]
    exact (A.finite_real_spectrum.union (Set.finite_singleton 0)).continuousOn _
  have hcφA : ContinuousOn f (quasispectrum ℝ (φ A)) := by
    rw [quasispectrum_eq_spectrum_union_zero]
    exact ((φ A).finite_real_spectrum.union (Set.finite_singleton 0)).continuousOn _
  change cfc f (φ A) = φ (cfc f A)
  rw [← cfcₙ_eq_cfc (hf := hcφA) (hf0 := hf0),
    ← cfcₙ_eq_cfc (hf := hcA) (hf0 := hf0)]
  exact (φ.map_cfcₙ f A hcA hf0 hφ hA.isSelfAdjoint hφA.isSelfAdjoint).symm

private lemma log_add_one {A : Matrix H H ℂ} (hA : A.IsHermitian) :
    CFC.log (A + 1) = cfc (fun x : ℝ => Real.log (x + 1)) A := by
  have hc (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := A.finite_real_spectrum.continuousOn f
  have haff : cfc (fun x : ℝ => x + 1) A = A + 1 := by
    change cfc (fun x : ℝ => id x + (fun _ : ℝ => 1) x) A = _
    rw [cfc_add A id (fun _ => 1) (hc _) (hc _), cfc_id ℝ A hA.isSelfAdjoint,
      cfc_const_one ℝ A hA.isSelfAdjoint]
  rw [CFC.log, ← haff, ← cfc_comp' Real.log (fun x : ℝ => x + 1) A
    ((A.finite_real_spectrum.image _).continuousOn _) (hc _) hA.isSelfAdjoint]

/-- Exact fixed-frame model logarithm, including an empty frame and every unused direction. -/
theorem log_diagonalModel (U : Matrix H J ℂ) (hU : Uᴴ * U = 1) (d : J → ℝ) :
    CFC.log (diagonalModel U (Matrix.diagonal fun j => (d j : ℂ))) =
      U * Matrix.diagonal (fun j => (Real.log (d j) : ℂ)) * Uᴴ := by
  let E : Matrix J J ℂ := Matrix.diagonal fun j => ((d j - 1 : ℝ) : ℂ)
  have hE : E.IsHermitian := C003B.QuantumEntropy.realDiagonal_isHermitian _
  have heq : diagonalModel U (Matrix.diagonal fun j => (d j : ℂ)) = U * E * Uᴴ + 1 := by
    have hdiag : E = Matrix.diagonal (fun j => (d j : ℂ)) - 1 := by
      ext i j
      by_cases hij : i = j <;> simp [E, Matrix.diagonal, hij]
    rw [hdiag]
    simp only [diagonalModel, complement, Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_one]
    abel
  rw [heq, log_add_one (isHermitian_mul_mul_conjTranspose U hE),
    cfc_extend U hU hE (fun x => Real.log (x + 1)) (by simp)]
  have hc := C003B.QuantumEntropy.cfc_realDiagonal
    (fun x : ℝ => Real.log (x + 1)) (fun j => d j - 1)
  have hc' : cfc (fun x : ℝ => Real.log (x + 1)) E =
      Matrix.diagonal (fun j => (Real.log (d j) : ℂ)) := by
    simpa only [C003B.QuantumEntropy.realDiagonal, Function.comp_apply, sub_add_cancel] using hc
  rw [hc']

/-- Literal raw exponent matrix; its eigenvalues have no preparation cap. -/
def rawExponent (U : Matrix H J ℂ) (γ : J → ℝ) : Matrix H H ℂ :=
  U * Matrix.diagonal (fun j => (γ j : ℂ)) * Uᴴ

theorem log_exponentialModel (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (γ : J → ℝ) (s : ℝ) :
    CFC.log (diagonalModel U (Matrix.diagonal fun j => (Real.exp (-s * γ j) : ℂ))) =
      -s • rawExponent U γ := by
  rw [log_diagonalModel U hU]
  simp only [Real.log_exp]
  have he : Matrix.diagonal (fun j => ((-s * γ j : ℝ) : ℂ)) =
      -s • Matrix.diagonal (fun j => (γ j : ℂ)) := by
    ext i j
    by_cases hij : i = j <;> simp [Matrix.diagonal, hij]
  rw [he]
  simp only [rawExponent, Matrix.smul_mul, Matrix.mul_smul]

private lemma diagonalModel_mul (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (D E : Matrix J J ℂ) :
    diagonalModel U D * diagonalModel U E = diagonalModel U (D * E) := by
  have he (A B : Matrix J J ℂ) :
      (U * A * Uᴴ) * (U * B * Uᴴ) = U * (A * B) * Uᴴ := by
    calc
      _ = U * A * (Uᴴ * U) * B * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hU]; simp only [Matrix.one_mul, Matrix.mul_assoc]
  have hrU : complement U * U = 0 := by
    simp only [complement, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hU,
      Matrix.mul_one, sub_self]
  have hUr : Uᴴ * complement U = 0 := by
    simp only [complement, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hU,
      Matrix.one_mul, sub_self]
  have hrr : complement U * complement U = complement U := by
    unfold complement
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one]
    have hp : (U * Uᴴ) * (U * Uᴴ) = U * Uᴴ := by
      calc
        _ = U * (Uᴴ * U) * Uᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU, Matrix.mul_one]
    rw [hp]
    abel
  have hcrossD : (U * D * Uᴴ) * complement U = 0 := by
    rw [Matrix.mul_assoc (U * D) Uᴴ (complement U), hUr, Matrix.mul_zero]
  have hcrossE : complement U * (U * E * Uᴴ) = 0 := by
    rw [← Matrix.mul_assoc (complement U) (U * E) Uᴴ,
      ← Matrix.mul_assoc (complement U) U E, hrU, Matrix.zero_mul, Matrix.zero_mul]
  simp only [diagonalModel, Matrix.add_mul, Matrix.mul_add, he, hrr,
    hcrossD, hcrossE, zero_add, add_zero]

theorem diagonalModel_posDef (U : Matrix H J ℂ) (hU : Uᴴ * U = 1)
    (d : J → ℝ) (hd : ∀ j, 0 < d j) :
    (diagonalModel U (Matrix.diagonal fun j => (d j : ℂ))).PosDef := by
  have hD : (Matrix.diagonal fun j => (d j : ℂ)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => (Complex.zero_le_real).2 (hd j).le
  have hp : (diagonalModel U (Matrix.diagonal fun j => (d j : ℂ))).PosSemidef :=
    (hD.mul_mul_conjTranspose_same U).add (complement_posSemidef U hU)
  apply hp.posDef_iff_isUnit.mpr
  apply IsUnit.of_mul_eq_one (diagonalModel U (Matrix.diagonal fun j => ((d j)⁻¹ : ℝ)))
  rw [diagonalModel_mul U hU, Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (fun j => (d j : ℂ) * ((d j)⁻¹ : ℝ)) =
      (1 : Matrix J J ℂ) := by
    rw [← Matrix.diagonal_one]
    congr 1
    funext j
    simp [(hd j).ne']
  rw [hdiag]
  simp [diagonalModel, complement]

/-- Lower scalar comparison constant from the physical shear estimate. -/
def lowerConstant (m M : ℝ) : ℝ := (m / 2) / (2 * (m / 2) + 2 * (M / m) + 1)

/-- Upper scalar comparison constant from the physical shear estimate. -/
def upperConstant (m M : ℝ) : ℝ := 2 + 2 * (M / m) + M

/-- Sum of the absolute logarithms of the two scalar comparison constants. -/
def errorConstant (m M : ℝ) : ℝ :=
  |Real.log (lowerConstant m M)| + |Real.log (upperConstant m M)|

lemma constants_pos {m M : ℝ} (hm : 0 < m) (hM : 0 ≤ M) :
    0 < lowerConstant m M ∧ 0 < upperConstant m M := by
  unfold lowerConstant upperConstant
  have hk : 0 ≤ M / m := div_nonneg hM hm.le
  constructor <;> positivity

lemma errorConstant_nonneg (m M : ℝ) : 0 ≤ errorConstant m M :=
  add_nonneg (abs_nonneg _) (abs_nonneg _)

/-- Operator-log bridge for any faithful fixed-frame exponential model.
The comparison may fail to commute with either the model or its exponent. -/
theorem log_of_model_sandwich {U : Matrix H J ℂ} (hU : Uᴴ * U = 1)
    (γ : J → ℝ) (s : ℝ) {A : Matrix H H ℂ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 < C)
    (hlo : c • diagonalModel U (Matrix.diagonal fun j => (Real.exp (-s * γ j) : ℂ)) ≤ A)
    (hhi : A ≤ C • diagonalModel U (Matrix.diagonal fun j => (Real.exp (-s * γ j) : ℂ))) :
    A.PosDef ∧
    Real.log c • (1 : Matrix H H ℂ) ≤ CFC.log A + s • rawExponent U γ ∧
    CFC.log A + s • rawExponent U γ ≤ Real.log C • (1 : Matrix H H ℂ) := by
  let F := diagonalModel U (Matrix.diagonal fun j => (Real.exp (-s * γ j) : ℂ))
  have hF : F.PosDef := diagonalModel_posDef U hU _ (fun j => Real.exp_pos _)
  have hA : IsStrictlyPositive A := (hF.smul hc).isStrictlyPositive.of_le hlo
  have hl := CFC.log_le_log hlo (hF.smul hc).isStrictlyPositive
  have hu := CFC.log_le_log hhi hA
  rw [CFC.log_smul' F hc hF.isStrictlyPositive,
    Algebra.algebraMap_eq_smul_one, log_exponentialModel U hU γ s] at hl
  rw [CFC.log_smul' F hC hF.isStrictlyPositive,
    Algebra.algebraMap_eq_smul_one, log_exponentialModel U hU γ s] at hu
  refine ⟨hA.posDef, ?_, ?_⟩
  · have hh := add_le_add_right hl (s • rawExponent U γ)
    convert hh using 1 <;> module
  · have hh := add_le_add_right hu (s • rawExponent U γ)
    convert hh using 1 <;> module

variable {J₁ : Type*} [Fintype J₁] [DecidableEq J₁]

/-- The physical reference has a uniformly bounded logarithmic INPUT error.
Only eventual smallness of the opposite raw perturbation is needed here;
there is no alpha / beta cap on either raw rate family. -/
theorem physicalReference_log_bounds {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ) (s : ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₀ : ∀ j, Real.exp (-s * γ₀ j) ≤ 1)
    (hd₁ : ∀ j, Real.exp (-s * γ₁ j) ≤ m / 2) :
    let A := S * referenceEffect (S * U₀) (S * U₁)
      (fun j => Real.exp (-s * γ₀ j)) (fun j => Real.exp (-s * γ₁ j)) * S
    A.PosDef ∧
    Real.log (lowerConstant m M) • (1 : Matrix H H ℂ) ≤
      CFC.log A + s • rawExponent U₀ γ₀ ∧
    CFC.log A + s • rawExponent U₀ γ₀ ≤
      Real.log (upperConstant m M) • (1 : Matrix H H ℂ) := by
  dsimp only
  have hs := physicalReference_sandwich hm hM hS hSS hτ hU₀ hU₁ hcompat hfloor hceil
    (fun j => ⟨(Real.exp_pos _).le, hd₀ j⟩) (fun j => ⟨(Real.exp_pos _).le, hd₁ j⟩)
  have hk : 0 < 2 * (m / 2) + 2 * (M / m) + 1 := by
    have : 0 ≤ M / m := div_nonneg hM hm.le
    positivity
  have hl := smul_le_smul_of_nonneg_left hs.1 (inv_nonneg.mpr hk.le)
  have hl' : lowerConstant m M • diagonalModel U₀
      (Matrix.diagonal fun j => (Real.exp (-s * γ₀ j) : ℂ)) ≤
      S * referenceEffect (S * U₀) (S * U₁)
        (fun j => Real.exp (-s * γ₀ j)) (fun j => Real.exp (-s * γ₁ j)) * S := by
    simp only [smul_smul] at hl
    rw [inv_mul_cancel₀ hk.ne', one_smul] at hl
    convert hl using 1
    unfold lowerConstant
    rw [div_eq_mul_inv, mul_comm]
  exact log_of_model_sandwich hU₀ γ₀ s (constants_pos hm hM).1
    (constants_pos hm hM).2 hl' hs.2

omit [DecidableEq H] in
/-- Positive trace pairings preserve the actual noncommutative Loewner order. -/
private lemma trace_mono {B X Y : Matrix H H ℂ} (hB : B.PosSemidef) (hXY : X ≤ Y) :
    (trace (B * X)).re ≤ (trace (B * Y)).re := by
  classical
  have hp := C003B.PositiveTrace.trace_mul_nonneg hB (Matrix.le_iff.mp hXY)
  simpa only [C003B.PositiveTrace.rTr, Matrix.mul_sub, trace_sub,
    Complex.sub_re, sub_nonneg] using hp

/-- Uniform bounded trace error for every positive comparison matrix,
including singular comparisons. No state commutator is assumed. -/
theorem trace_error_bound {B E : Matrix H H ℂ} (hB : B.PosSemidef)
    {c C : ℝ} (hlo : Real.log c • (1 : Matrix H H ℂ) ≤ E)
    (hhi : E ≤ Real.log C • (1 : Matrix H H ℂ)) :
    |(trace (B * E)).re| ≤ (|Real.log c| + |Real.log C|) * (trace B).re := by
  have hl := trace_mono hB hlo
  have hu := trace_mono hB hhi
  have hb : 0 ≤ (trace B).re := (Complex.nonneg_iff.mp hB.trace_nonneg).1
  simp only [Matrix.mul_smul, Matrix.mul_one, trace_smul, Complex.real_smul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hl hu
  apply abs_le.mpr
  constructor
  · nlinarith [neg_abs_le (Real.log c), abs_nonneg (Real.log C)]
  · nlinarith [le_abs_self (Real.log C), abs_nonneg (Real.log c)]

/-- The bounded error is also a literal L2 operator-norm bound. -/
theorem log_error_norm {A G : Matrix H H ℂ} {s c C : ℝ}
    (hA : A.IsHermitian) (hG : G.IsHermitian)
    (hlo : Real.log c • (1 : Matrix H H ℂ) ≤ CFC.log A + s • G)
    (hhi : CFC.log A + s • G ≤ Real.log C • (1 : Matrix H H ℂ)) :
    ‖CFC.log A + s • G‖ ≤ |Real.log c| + |Real.log C| := by
  rcases isEmpty_or_nonempty H with hH | hH
  · let hEmpty := hH
    have hz : CFC.log A + s • G = 0 := Subsingleton.elim _ _
    rw [hz, norm_zero]
    positivity
  · let hNonempty := hH
    have hlog : IsSelfAdjoint (CFC.log A) := by
      rw [CFC.log, cfc_apply (ha := hA.isSelfAdjoint)
        (hf := A.finite_real_spectrum.continuousOn Real.log)]
      exact isSelfAdjoint_map _ _
    have hE : IsSelfAdjoint (CFC.log A + s • G) :=
      hlog.add
        ((IsSelfAdjoint.all s).smul hG.isSelfAdjoint)
    have hn := IsSelfAdjoint.norm_le_max_of_le_of_le hlo hhi hE
    have hl : ‖Real.log c • (1 : Matrix H H ℂ)‖ = |Real.log c| := by simp
    have hu : ‖Real.log C • (1 : Matrix H H ℂ)‖ = |Real.log C| := by simp
    rw [hl, hu] at hn
    exact hn.trans (max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _)))

/-- The raw INPUT coefficient is the positive comparison pairing with G. -/
def inputCoefficient (B : Matrix H H ℂ) (U : Matrix H J ℂ) (γ : J → ℝ) : ℝ :=
  (trace (B * rawExponent U γ)).re

omit [DecidableEq H] in
/-- Literal finite raw-rate sum appearing in native DRE41 §2.4. -/
theorem inputCoefficient_eq_sum (B : Matrix H H ℂ) (U : Matrix H J ℂ) (γ : J → ℝ) :
    inputCoefficient B U γ = ∑ j, γ j * ((Uᴴ * B * U) j j).re := by
  have ht : trace (B * rawExponent U γ) =
      trace ((Uᴴ * B * U) * Matrix.diagonal (fun j => (γ j : ℂ))) := by
    unfold rawExponent
    calc
      _ = trace ((B * U) * Matrix.diagonal (fun j => (γ j : ℂ)) * Uᴴ) := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [trace_mul_cycle]; simp only [Matrix.mul_assoc]
  unfold inputCoefficient
  rw [ht]
  simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal, Complex.mul_re, mul_comm]

/-- Quantitative INPUT cross-entropy coefficient, valid for arbitrary PSD B. -/
theorem physicalReference_trace_bound {S τ B : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ) (s : ℝ) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hd₀ : ∀ j, Real.exp (-s * γ₀ j) ≤ 1)
    (hd₁ : ∀ j, Real.exp (-s * γ₁ j) ≤ m / 2) (hB : B.PosSemidef) :
    let A := S * referenceEffect (S * U₀) (S * U₁)
      (fun j => Real.exp (-s * γ₀ j)) (fun j => Real.exp (-s * γ₁ j)) * S
    |-(trace (B * CFC.log A)).re - s * inputCoefficient B U₀ γ₀| ≤
      errorConstant m M * (trace B).re := by
  dsimp only
  have hs := physicalReference_log_bounds γ₀ γ₁ s hm hM hS hSS hτ hU₀ hU₁
    hcompat hfloor hceil hd₀ hd₁
  have ht := trace_error_bound hB hs.2.1 hs.2.2
  simp only [Matrix.mul_add, Matrix.mul_smul, trace_add, trace_smul,
    Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero] at ht
  dsimp only [inputCoefficient, errorConstant]
  convert ht using 1
  rw [← abs_neg]
  congr 1
  ring

omit [Fintype J] [DecidableEq J] in
/-- All fixed positive raw rates become small simultaneously, including an empty family. -/
theorem eventually_exponential_small [Finite J] (γ : J → ℝ) (hγ : ∀ j, 0 < γ j)
    {b : ℝ} (hb : 0 < b) :
    ∀ᶠ s : ℝ in atTop, ∀ j, Real.exp (-s * γ j) ≤ b := by
  apply eventually_all.mpr
  intro j
  filter_upwards [eventually_ge_atTop (-Real.log b / γ j)] with s hs
  apply (Real.le_log_iff_exp_le hb).mp
  have hh := (div_le_iff₀ (hγ j)).mp hs
  linarith

private theorem normalized_of_bounded_residual {x : ℝ → ℝ} {a K : ℝ}
    (h : ∀ᶠ s : ℝ in atTop, |x s - s * a| ≤ K) :
    Tendsto (fun s => x s / s) atTop (𝓝 a) := by
  have hb := h.mono (fun s hs => (abs_le.mp hs).1)
  have hB := h.mono (fun s hs => (abs_le.mp hs).2)
  have ht := tendsto_bdd_div_atTop_nhds_zero hb hB tendsto_id
  have ht' : Tendsto (fun s => (x s - s * a) / s + a) atTop (𝓝 a) := by
    simpa using ht.add_const a
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  field_simp
  ring

/-- A normalized matrix-log INPUT limit for the literal physical reference block.
The comparison is arbitrary PSD and may be singular. The rates are arbitrary
fixed positive numbers, independent of any preparation / noise caps. -/
theorem physicalReference_normalized_trace {S τ B : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hB : B.PosSemidef) :
    Tendsto (fun s => -(trace (B * CFC.log (S * referenceEffect (S * U₀) (S * U₁)
      (fun j => Real.exp (-s * γ₀ j)) (fun j => Real.exp (-s * γ₁ j)) * S))).re / s)
      atTop (𝓝 (inputCoefficient B U₀ γ₀)) := by
  apply normalized_of_bounded_residual (K := errorConstant m M * (trace B).re)
  filter_upwards [eventually_exponential_small γ₀ hγ₀ (by norm_num : (0 : ℝ) < 1),
    eventually_exponential_small γ₁ hγ₁ (by positivity : 0 < m / 2)] with s hs₀ hs₁
  exact physicalReference_trace_bound γ₀ γ₁ s hm hM hS hSS hτ hU₀ hU₁
    hcompat hfloor hceil hs₀ hs₁ hB

omit [DecidableEq H] [Fintype J] in
private theorem frame_gram_posDef [Finite J] {τ : Matrix H H ℂ} {U : Matrix H J ℂ}
    (hτ : τ.PosDef) (hU : Uᴴ * U = 1) : (Uᴴ * τ * U).PosDef := by
  classical
  let _ := Fintype.ofFinite J
  have hi : Function.Injective U.mulVec := by
    intro x y hxy
    have hh := congrArg (fun z => Uᴴ *ᵥ z) hxy
    simpa only [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec] using hh
  exact hτ.conjTranspose_mul_mul_same hi

/-- The source's block one is literally the frame-swapped block zero. -/
theorem physicalReference_swap {S τ : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (hS : S.IsHermitian) (hSS : S * S = τ) (hτ : τ.PosDef)
    (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (d₀ : J → ℝ) (d₁ : J₁ → ℝ) :
    τ - S * referenceEffect (S * U₀) (S * U₁) d₀ d₁ * S =
      S * referenceEffect (S * U₁) (S * U₀) d₁ d₀ * S := by
  have hG₀ : (gram (S * U₀)).PosDef := by
    rw [root_gram hS hSS]; exact frame_gram_posDef hτ hU₀
  have hG₁ : (gram (S * U₁)).PosDef := by
    rw [root_gram hS hSS]; exact frame_gram_posDef hτ hU₁
  have hs : 1 - referenceEffect (S * U₀) (S * U₁) d₀ d₁ =
      referenceEffect (S * U₁) (S * U₀) d₁ d₀ := by
    rw [referenceEffect_nativeFormula (S * U₀) (S * U₁) d₀ d₁ hG₁,
      referenceEffect_nativeFormula (S * U₁) (S * U₀) d₁ d₀ hG₀]
    unfold remainder
    module
  rw [← hs]
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hSS]

/-- Literal two-block cross entropy along the native physical witness. -/
def inputCrossEntropy (S τ C₀ : Matrix H H ℂ)
    (U₀ : Matrix H J ℂ) (U₁ : Matrix H J₁ ℂ)
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ) (s : ℝ) : ℝ :=
  let A₀ := S * referenceEffect (S * U₀) (S * U₁)
    (fun j => Real.exp (-s * γ₀ j)) (fun j => Real.exp (-s * γ₁ j)) * S;
  -(trace (C₀ * CFC.log A₀)).re +
    -(trace ((τ - C₀) * CFC.log (τ - A₀))).re

/-- Source-faithful normalized INPUT cross-entropy coefficient for every
0 ≤ C₀ ≤ τ and C₁ = τ - C₀, without faithfulness of the comparison. -/
theorem physicalInput_normalized {S τ C₀ : Matrix H H ℂ}
    {U₀ : Matrix H J ℂ} {U₁ : Matrix H J₁ ℂ}
    (γ₀ : J → ℝ) (γ₁ : J₁ → ℝ)
    (hγ₀ : ∀ j, 0 < γ₀ j) (hγ₁ : ∀ j, 0 < γ₁ j) {m M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hS : S.IsHermitian) (hSS : S * S = τ)
    (hτ : τ.PosDef) (hU₀ : U₀ᴴ * U₀ = 1) (hU₁ : U₁ᴴ * U₁ = 1)
    (hcompat : U₀ᴴ * τ * U₁ = 0)
    (hfloor : m • (1 : Matrix H H ℂ) ≤ τ) (hceil : τ ≤ M • (1 : Matrix H H ℂ))
    (hC₀ : C₀.PosSemidef) (hC₁ : C₀ ≤ τ) :
    Tendsto (fun s => inputCrossEntropy S τ C₀ U₀ U₁ γ₀ γ₁ s / s) atTop
      (𝓝 (inputCoefficient C₀ U₀ γ₀ + inputCoefficient (τ - C₀) U₁ γ₁)) := by
  have hcompat' : U₁ᴴ * τ * U₀ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hτ.isHermitian.eq, Matrix.conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hcompat
  have h₀ := physicalReference_normalized_trace γ₀ γ₁ hγ₀ hγ₁ hm hM hS hSS hτ
    hU₀ hU₁ hcompat hfloor hceil hC₀
  have h₁ := physicalReference_normalized_trace γ₁ γ₀ hγ₁ hγ₀ hm hM hS hSS hτ
    hU₁ hU₀ hcompat' hfloor hceil (show (τ - C₀).PosSemidef from hC₁)
  have hh := h₀.add h₁
  convert hh using 1
  funext s
  dsimp only [inputCrossEntropy]
  rw [physicalReference_swap hS hSS hτ hU₀ hU₁]
  ring

end C149.DRE41.InputLog
