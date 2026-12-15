/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113GenericCPContinuity
public import LeanPool.FiniteStrictKMSLocality.C113SpatialForwardBound

/-! Entire-generator comparison for a localized actual canonical completion.
The actual coherent residual is retained explicitly until the source's KMS
stability theorem is proved. No desired spatial or KMS estimate is assumed. -/

@[expose] public section

noncomputable section
open Matrix
open scoped ComplexOrder MatrixOrder BigOperators Matrix.Norms.L2Operator
namespace C113.SchattenOne
variable {n k l : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Fintype l]

lemma generator_same_noise_split (B C : Matrix n n ℂ) (L : k → Matrix n n ℂ) :
    generatorMap B L - generatorMap C L = coherentMap (B - C) := by
  apply LinearMap.ext
  intro X
  dsimp [generatorMap, coherentMap, leftMulMap, rightMulMap]
  simp only [Matrix.sub_mul, Matrix.mul_sub, smul_sub]
  module

/-- The whole-generator error at fixed noise is controlled at every ancilla. -/
theorem generator_same_noise_error (B C : Matrix n n ℂ) (L : k → Matrix n n ℂ) :
    diamondNorm (generatorMap B L - generatorMap C L) ≤ 2 * ‖B - C‖ := by
  apply csSup_le ⟨0, zero_mem_diamondValues _⟩
  rintro r ⟨m, X, hX, rfl⟩
  rw [generator_same_noise_split]
  exact (coherent_amplification_norm_le (B - C) X).trans
    (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * ‖B - C‖) hX)

/-- Triangle comparison uses actual complete state-acting generators. -/
theorem generator_error_triangle (B C D : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    diamondNorm (generatorMap B L - generatorMap D K) ≤
      diamondNorm (generatorMap B L - generatorMap C K) +
        diamondNorm (generatorMap C K - generatorMap D K) := by
  have he : generatorMap B L - generatorMap D K =
      (generatorMap B L - generatorMap C K) +
        (generatorMap C K - generatorMap D K) := by abel
  rw [he]
  exact diamondNorm_add_le _ _
    (generatorDifference_diamondValues_bddAbove B C L K)
    (generatorDifference_diamondValues_bddAbove C D K K)

/-- Canonical noise continuity plus the actual completion restriction error. -/
theorem canonical_to_localized_error [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) (C : Matrix n n ℂ) :
    diamondNorm (generatorMap (canonicalCompletion hH β L) L - generatorMap C K) ≤
      2 * (1 + C113.ThermalNormBound.g
        (β * C113.ThermalNormBound.energyWidth hH.eigenvalues)) *
      diamondNorm (noiseDifference L K) +
        2 * ‖canonicalCompletion hH β K - C‖ := by
  exact (generator_error_triangle (canonicalCompletion hH β L)
    (canonicalCompletion hH β K) C L K).trans (add_le_add
      (canonicalGenerator_continuity hH hβ L K)
      (generator_same_noise_error (canonicalCompletion hH β K) C K))

/-- Robust comparison with the actual coherent canonical residual exposed.
Replacing this residual by (5/2)delta needs the separate source stability proof. -/
theorem actual_to_localized_error [Nonempty n] {H : Matrix n n ℂ}
    (hH : H.IsHermitian) {β : ℝ} (hβ : 0 < β)
    (B C : Matrix n n ℂ) (L : k → Matrix n n ℂ) (K : l → Matrix n n ℂ) :
    diamondNorm (generatorMap B L - generatorMap C K) ≤
      diamondNorm (generatorMap B L - generatorMap (canonicalCompletion hH β L) L) +
      2 * (1 + C113.ThermalNormBound.g
        (β * C113.ThermalNormBound.energyWidth hH.eigenvalues)) *
      diamondNorm (noiseDifference L K) +
        2 * ‖canonicalCompletion hH β K - C‖ := by
  have he : generatorMap B L - generatorMap C K =
      (generatorMap B L - generatorMap (canonicalCompletion hH β L) L) +
      (generatorMap (canonicalCompletion hH β L) L - generatorMap C K) := by abel
  rw [he]
  have ht := diamondNorm_add_le
    (generatorMap B L - generatorMap (canonicalCompletion hH β L) L)
    (generatorMap (canonicalCompletion hH β L) L - generatorMap C K)
    (generatorDifference_diamondValues_bddAbove B (canonicalCompletion hH β L) L L)
    (generatorDifference_diamondValues_bddAbove (canonicalCompletion hH β L) C L K)
  exact ht.trans (by
    have hb := canonical_to_localized_error hH hβ L K C
    linarith)

end C113.SchattenOne
