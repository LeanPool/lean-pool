/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ExtractedMomentDeterminacy
public import LeanPool.C173.C173GeneralWords
public import LeanPool.C173.C173GibbsMoments
public import LeanPool.C173.C173PhysicalExtractor
public import LeanPool.C173.C173PhysicalWords

/-!
# Calibration by shared words in the original generator and readout

Two models may start with different finite coordinate dimensions. The universal
quadratic extractor is one shared word with coefficients independent of both
models. Its moments determine the extracted law and hence the dimension and
offset. The unweighted double commutator then determines the temperature.
-/

@[expose] public section

noncomputable section
open MeasureTheory MvPolynomial C173CollectiveCommutator C173OperatorWords
open scoped BigOperators

namespace C173.SharedCalibration

open C173.ScalarExtractor (force)
open C173.SmallBall (diagonalQuadratic extractedShift gibbsExtractedLaw)

/-- The original generator letter shared by both models. -/
def generatorWord : ObservablePolynomial :=
  MonoidAlgebra.of ℝ (FreeMonoid Bool) (FreeMonoid.of false)

/-- The unweighted observation multiplier letter shared by both models. -/
def readoutWord : ObservablePolynomial :=
  MonoidAlgebra.of ℝ (FreeMonoid Bool) (FreeMonoid.of true)

/-- The usual commutator in the shared noncommutative polynomial algebra. -/
def commWord (x y : ObservablePolynomial) : ObservablePolynomial :=
  x * y - y * x

/-- The normalized quadratic extractor in Eq. (10), containing no model parameter. -/
def extractionWord : ObservablePolynomial :=
  let A := commWord generatorWord readoutWord
  (-(1 : ℝ) / 1440) • commWord A (commWord A (commWord A (commWord generatorWord A)))

/-- The unweighted double commutator giving the common noise scale. -/
def scaleWord : ObservablePolynomial :=
  commWord (commWord generatorWord readoutWord) readoutWord

variable {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- The shared generator letter evaluates to the supplied original operator. -/
theorem eval_generatorWord (H M : Module.End ℝ E) :
    evalObservablePolynomial H M generatorWord = H := by
  exact evalObservablePolynomial_letter H M false

/-- The shared readout letter evaluates to the supplied original multiplier. -/
theorem eval_readoutWord (H M : Module.End ℝ E) :
    evalObservablePolynomial H M readoutWord = M := by
  exact evalObservablePolynomial_letter H M true

variable {ι : Type*}

/-- Word commutators evaluate with the original operator order. -/
theorem eval_commWord (H M : Op ι) (x y : ObservablePolynomial) :
    evalObservablePolynomial H M (commWord x y) =
      comm (evalObservablePolynomial H M x) (evalObservablePolynomial H M y) := by
  change evalObservablePolynomial H M (x * y - y * x) =
    evalObservablePolynomial H M x * evalObservablePolynomial H M y -
      evalObservablePolynomial H M y * evalObservablePolynomial H M x
  simp only [map_sub, map_mul]

/-- The exact extracted polynomial on the state coordinate algebra. -/
def extractedPolynomial {n : ℕ} (g : Fin n → ℝ) (K : Fin n → Fin n → ℝ) (T : ℝ) :
    Poly (Fin n) :=
  (∑ i, C (T ^ 3 * g i ^ 2) * X i ^ 2) + C (extractedShift g K T)

/-- The Eq. (10) word in the original generator acts by the printed shifted quadratic. -/
theorem eval_extractionWord {n : ℕ} (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K i j = K j i) (T : ℝ) :
    evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout) extractionWord =
      mulOp (extractedPolynomial g K T) := by
  simp only [extractionWord, map_smul, eval_commWord, eval_generatorWord, eval_readoutWord]
  exact PhysicalExtractor.physical_E T K g h hK

private theorem eval_extractedPolynomial {n : ℕ} (g : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (T : ℝ) (x : Fin n → ℝ) :
    eval x (extractedPolynomial g K T) =
      extractedShift g K T + diagonalQuadratic (fun i => T ^ 3 * g i ^ 2) x := by
  simp only [extractedPolynomial, diagonalQuadratic, map_add, map_sum, map_mul,
    eval_C, eval_X, map_pow]
  exact add_comm _ _

private theorem mulOp_pow_one (f : Poly ι) (k : ℕ) :
    ((mulOp f) ^ k) (1 : Poly ι) = f ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
    rfl

/-- Evaluate a shared word at the constant-one polynomial and average in the
normalized Gibbs state of the original physical model. -/
def gibbsWordExpectation {n : ℕ} (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (T : ℝ) (w : ObservablePolynomial) : ℝ :=
  ∫ x, eval x (evalObservablePolynomial (physicalOp T (force K g h))
    (mulOp readout) w (1 : Poly (Fin n))) ∂gibbsMeasure g h K T

/-- Polynomial expectation for the exact normalized Gibbs measure, as a linear functional. -/
def gibbsExpectationLinear [Fintype ι] (g h : ι → ℝ) (K : ι → ι → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) : Poly ι →ₗ[ℝ] ℝ where
  toFun p := ∫ x, eval x p ∂gibbsMeasure g h K T
  map_add' p q := by
    change (∫ x, eval x (p + q) ∂gibbsMeasure g h K T) =
      (∫ x, eval x p ∂gibbsMeasure g h K T) + ∫ x, eval x q ∂gibbsMeasure g h K T
    simp_rw [map_add]
    exact integral_add (integrable_gibbsPolynomial g h K hg hT p)
      (integrable_gibbsPolynomial g h K hg hT q)
  map_smul' r p := by
    change (∫ x, eval x (r • p) ∂gibbsMeasure g h K T) =
      r • (∫ x, eval x p ∂gibbsMeasure g h K T)
    have heval (x : ι → ℝ) : eval x (r • p) = r • eval x p := by
      rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, map_mul, eval_C, smul_eq_mul]
    simp_rw [heval, integral_smul]

/-- The observable word functional is the linear Gibbs expectation evaluated on the word at one. -/
theorem gibbsWordExpectation_eq_linear {n : ℕ} (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) (w : ObservablePolynomial) :
    gibbsWordExpectation g h K T w = gibbsExpectationLinear g h K hg hT
      (evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout) w 1) := rfl

/-- Powers of the common extractor word give the exact Gibbs moments of Eq. (10). -/
theorem gibbsWordExpectation_extractionWord_pow {n : ℕ}
    (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hK : ∀ i j, K i j = K j i) (T : ℝ) (k : ℕ) :
    gibbsWordExpectation g h K T (extractionWord ^ k) =
      ∫ x, (extractedShift g K T + diagonalQuadratic (fun i => T ^ 3 * g i ^ 2) x) ^ k
        ∂gibbsMeasure g h K T := by
  simp only [gibbsWordExpectation, map_pow, eval_extractionWord g h K hK T,
    mulOp_pow_one, eval_extractedPolynomial]

/-- The common scale word has normalized Gibbs expectation minus twice
temperature times the number of coordinates. -/
theorem gibbsWordExpectation_scaleWord {n : ℕ} (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (hg : ∀ i, 0 < g i) {T : ℝ} (hT : 0 < T) :
    gibbsWordExpectation g h K T scaleWord = -2 * T * (n : ℝ) := by
  let : IsProbabilityMeasure (gibbsMeasure g h K T) := isProbabilityMeasure_gibbsMeasure g h K hg hT
  unfold gibbsWordExpectation
  have hscale :
      evalObservablePolynomial (physicalOp T (force K g h)) (mulOp readout) scaleWord =
        (-2 * T * (n : ℝ)) • (LinearMap.id : Op (Fin n)) := by
    simp only [scaleWord, eval_commWord, eval_generatorWord, eval_readoutWord,
      PhysicalWords.physical_unweighted_scale, Fintype.card_fin]
  simp [hscale]

/-- Equality of all shared polynomial word expectations gives the same dimension,
temperature, exact quadratic offset, and extracted scalar law. The coordinate
types may differ before calibration. -/
theorem calibration_of_sharedWordExpectations {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g h : Fin n → ℝ) (g' h' : Fin m → ℝ)
    (K : Fin n → Fin n → ℝ) (K' : Fin m → Fin m → ℝ)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i)
    (hK : ∀ i j, K i j = K j i) (hK' : ∀ i j, K' i j = K' j i)
    {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hWords : ∀ w, gibbsWordExpectation g h K T w = gibbsWordExpectation g' h' K' T' w) :
    n = m ∧ T = T' ∧ extractedShift g K T = extractedShift g' K' T' ∧
      gibbsExtractedLaw g h K T = gibbsExtractedLaw g' h' K' T' := by
  have hLaw : gibbsExtractedLaw g h K T = gibbsExtractedLaw g' h' K' T' := by
    apply SmallBall.gibbsExtractedLaw_eq_of_moments g h g' h' K K' hg hg' hT hT'
    intro k
    rw [← gibbsWordExpectation_extractionWord_pow g h K hK T k,
      ← gibbsWordExpectation_extractionWord_pow g' h' K' hK' T' k]
    exact hWords (extractionWord ^ k)
  obtain ⟨hOffset, hDim⟩ :=
    SmallBall.endpoint_dimension_eq_of_same_gibbsExtractedLaw hn hm g h g' h' K K'
      hg hg' hT hT' hLaw
  have hScale := hWords scaleWord
  rw [gibbsWordExpectation_scaleWord g h K hg hT,
    gibbsWordExpectation_scaleWord g' h' K' hg' hT', hDim] at hScale
  have hCard : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hTemp : T = T' := by
    have hEq := mul_right_cancel₀ hCard hScale
    linarith
  exact ⟨hDim, hTemp, hOffset, hLaw⟩

end C173.SharedCalibration
