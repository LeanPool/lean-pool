/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113CPDiamondIdentity
public import LeanPool.FiniteStrictKMSLocality.C113ResetCentered

/-! Direct source-faithful CP-tail specialization of the standard norm identity.
The tail is a times Ad_C plus a times the actual centered Gibbs-reset CP map.
The positive scale and actual centered reset Kraus family are explicit. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n k l : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Fintype l]

omit [Fintype n] [DecidableEq n] in
lemma matrixAmplification_smul {m : Type*}
    (z : ℂ) (T : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ)
    (X : Matrix (n × m) (n × m) ℂ) :
    matrixAmplification (z • T) X = z • matrixAmplification T X := by
  ext a b
  rfl

/-- Scalar homogeneity for the proved CP-map norm, with a genuine supremum.
Complex scalars are permitted; positivity of the physical tail uses a≥0 below. -/
theorem scaled_noise_diamondNorm_eq (z : ℂ) (L : k → Matrix n n ℂ) :
    diamondNorm (z • (noiseOperator L).toLinearMap) = ‖z‖ * ‖jumpIntensity L‖ := by
  have hub : ∀ r ∈ diamondValues (z • (noiseOperator L).toLinearMap),
      r ≤ ‖z‖ * ‖jumpIntensity L‖ := by
    rintro r ⟨m, X, hX, rfl⟩
    rw [matrixAmplification_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left
      ((noiseMap_amplification_norm_le L X).trans
        (mul_le_of_le_one_right (_root_.norm_nonneg _) hX)) (_root_.norm_nonneg z)
  have hb : BddAbove (diamondValues (z • (noiseOperator L).toLinearMap)) :=
    ⟨‖z‖ * ‖jumpIntensity L‖, hub⟩
  have hmem : ‖jumpIntensity L‖ ∈ diamondValues (noiseOperator L).toLinearMap := by
    cases isEmpty_or_nonempty n with
    | inl h =>
      have hz : jumpIntensity L = 0 := Subsingleton.elim _ _
      rw [hz, _root_.norm_zero]
      exact zero_mem_diamondValues _
    | inr h => exact noise_effect_norm_mem_diamondValues L
  obtain ⟨m, X, hX, he⟩ := hmem
  apply le_antisymm (csSup_le ⟨0, zero_mem_diamondValues _⟩ hub)
  apply le_csSup hb
  refine ⟨m, X, hX, ?_⟩
  rw [matrixAmplification_smul, norm_smul, ← he]

/-- The two Kraus families indexed by a disjoint union. -/
def joinedKraus (L : k → Matrix n n ℂ) (R : l → Matrix n n ℂ) :
    k ⊕ l → Matrix n n ℂ := Sum.elim L R

omit [DecidableEq n] in
lemma joinedKraus_intensity (L : k → Matrix n n ℂ) (R : l → Matrix n n ℂ) :
    jumpIntensity (joinedKraus L R) = jumpIntensity L + jumpIntensity R := by
  simp [jumpIntensity, joinedKraus, Fintype.sum_sum_type]

lemma joinedKraus_noise (L : k → Matrix n n ℂ) (R : l → Matrix n n ℂ) :
    (noiseOperator (joinedKraus L R)).toLinearMap =
      (noiseOperator L).toLinearMap + (noiseOperator R).toLinearMap := by
  ext X a b
  simp [noiseMap, joinedKraus, Fintype.sum_sum_type]

/-- The source's actual positive CP tail, before any normalization by strength. -/
def cpNoiseTail (C : Matrix n n ℂ) (p : n → ℝ) (a : ℝ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ :=
  (a : ℂ) • ((conjugationOperator C).toLinearMap +
    (noiseOperator (centeredResetJump p)).toLinearMap)

/-- DRE13 Eq.36 identity for the explicit tail Kraus family. The input C may
be the source's centered modular lift; no modularity is needed for this prior-art
CP norm identity. p is the normalized reset state's diagonal eigenvalues. -/
theorem cpNoiseTail_diamondNorm_eq (C : Matrix n n ℂ) (p : n → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {a : ℝ} (ha : 0 ≤ a) :
    diamondNorm (cpNoiseTail C p a) =
      a * ‖Cᴴ * C + ((1 + 1 / (Fintype.card n : ℂ) ^ 2) • (1 : Matrix n n ℂ) -
        (2 / (Fintype.card n : ℂ)) • Matrix.diagonal (fun i => (p i : ℂ)))‖ := by
  let L : Unit → Matrix n n ℂ := fun _ => C
  have hL : (noiseOperator L).toLinearMap = (conjugationOperator C).toLinearMap := by
    ext X i j
    simp [noiseMap, L]
  have hQ : jumpIntensity L = Cᴴ * C := by simp [jumpIntensity, L]
  rw [cpNoiseTail, ← hL, ← joinedKraus_noise]
  rw [scaled_noise_diamondNorm_eq, joinedKraus_intensity, hQ,
    centeredResetJump_intensity p hp hs]
  simp [abs_of_nonneg ha]

end C113.SchattenOne
