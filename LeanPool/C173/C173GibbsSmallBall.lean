/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173GibbsTail
public import LeanPool.C173.C173QuadraticSmallBall

/-!
# The small-ball dimension step for the literal Gibbs law

The Eq. (10) coefficients are positive at positive temperature. Normalized Gibbs
densities meet the continuity and positivity conditions used in Eq. (11).
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace C173.SmallBall

/-- The scalar offset in Eq. (10), expressed using the row sums of `K`. -/
noncomputable def extractedShift {n : ℕ} (g : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (T : ℝ) : ℝ :=
  2 * T ^ 3 / 15 * ∑ i, g i * ∑ j, K i j

/-- The law of the literal shifted quadratic in Eq. (10) under the Gibbs measure of §2. -/
noncomputable def gibbsExtractedLaw {n : ℕ} (g h : Fin n → ℝ) (K : Fin n → Fin n → ℝ)
    (T : ℝ) : Measure ℝ :=
  (C173.gibbsMeasure g h K T).map fun x =>
    extractedShift g K T + diagonalQuadratic (fun i => T ^ 3 * g i ^ 2) x

/-- Once the extracted laws agree, their two physical offsets and dimensions agree. -/
theorem endpoint_dimension_eq_of_same_gibbsExtractedLaw {n m : ℕ}
    (hn : 0 < n) (hm : 0 < m) (g h : Fin n → ℝ) (g' h' : Fin m → ℝ)
    (K : Fin n → Fin n → ℝ) (K' : Fin m → Fin m → ℝ)
    (hg : ∀ i, 0 < g i) (hg' : ∀ i, 0 < g' i) {T T' : ℝ} (hT : 0 < T) (hT' : 0 < T')
    (hsame : gibbsExtractedLaw g h K T = gibbsExtractedLaw g' h' K' T') :
    extractedShift g K T = extractedShift g' K' T' ∧ n = m := by
  let ρ := fun x => C173.gibbsWeight g h K T x / C173.gibbsNormalizer g h K T
  let ρ' := fun x => C173.gibbsWeight g' h' K' T' x / C173.gibbsNormalizer g' h' K' T'
  have hρ : Continuous ρ := (C173.continuous_gibbsWeight g h K T).div_const _
  have hρ' : Continuous ρ' := (C173.continuous_gibbsWeight g' h' K' T').div_const _
  have hρ0 : 0 < ρ 0 := div_pos (Real.exp_pos _) (C173.gibbsNormalizer_pos g h K hg hT)
  have hρ0' : 0 < ρ' 0 := div_pos (Real.exp_pos _) (C173.gibbsNormalizer_pos g' h' K' hg' hT')
  exact endpoint_dimension_eq_of_same_quadraticLaw hn hm
    (fun i => T ^ 3 * g i ^ 2) (fun i => T' ^ 3 * g' i ^ 2)
    (fun i => mul_pos (pow_pos hT _) (pow_pos (hg i) _))
    (fun i => mul_pos (pow_pos hT' _) (pow_pos (hg' i) _))
    ρ ρ' hρ.continuousAt hρ'.continuousAt hρ0 hρ0' hsame

end C173.SmallBall
