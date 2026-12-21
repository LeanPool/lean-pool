/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

/-
Copyright 2026 Yuchen Liao
SPDX-License-Identifier: Apache-2.0
The spectral kernel was adapted from the public Liao snapshot pinned at
f8bbc66a5d513a59247c13ac9effc37bc0d7af61; see
docs/airy-line-uniqueness/UPSTREAM-APACHE-2.0.txt.
-/
module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AirySpectralTimeSymmetries

/-! # Airy fredholm time symmetries -/

@[expose] public section

open MeasureTheory
open scoped Matrix

namespace PathLaws

/-- Reflection of the weighted Fredholm series supplies the flip in DOV
L:reverseW. The count PGF specializes the fixed column weight to its
label-dependent mask. The checked Kimi Low draft reduces this identity to
`physicalAirySpectralDeterminant_time_reflection` for Liao's kernel. -/
theorem physicalAiryFredholm_time_reflection {k : ℕ}
    (t : Fin k → ℝ) (w : Fin k × ℝ → ℝ) :
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → Fin k × ℝ, (Matrix.of fun i j =>
        physicalAirySpectralKernel ((-t (z j).1) - (-t (z i).1))
          (z i).2 (z j).2 * w (z j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod volume)) =
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → Fin k × ℝ, (Matrix.of fun i j =>
        physicalAirySpectralKernel (t (z j).1 - t (z i).1)
          (z i).2 (z j).2 * w (z j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod volume)) := by
  -- Compare each Fredholm coefficient pointwise in its tuple integral.
  refine tsum_congr fun m => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards with z
  -- Both matrices have the same diagonal factor from the column weights.
  calc
    (Matrix.of fun i j =>
      physicalAirySpectralKernel ((-t (z j).1) - (-t (z i).1))
        (z i).2 (z j).2 * w (z j)).det =
      ((Matrix.of fun i j =>
        physicalAirySpectralKernel ((-t (z j).1) - (-t (z i).1))
          (z i).2 (z j).2) * Matrix.diagonal (fun j => w (z j))).det := by
        congr 1
        ext i j
        simp [Matrix.mul_diagonal]
    _ = ((Matrix.of fun i j =>
        physicalAirySpectralKernel (t (z j).1 - t (z i).1)
          (z i).2 (z j).2) * Matrix.diagonal (fun j => w (z j))).det := by
        rw [Matrix.det_mul, Matrix.det_mul,
          physicalAirySpectralDeterminant_time_reflection]
    _ = (Matrix.of fun i j =>
        physicalAirySpectralKernel (t (z j).1 - t (z i).1)
          (z i).2 (z j).2 * w (z j)).det := by
        congr 1
        ext i j
        simp [Matrix.mul_diagonal]

/-- The weighted Fredholm series is invariant under common clock translation.
The PGF mask is a specialization of the fixed column weight. The clock
differences cancel as in Liao's `RecenteringAiryStationarity.extendedKernel_translate`,
giving the stationarity step used in DOV L:reverseW. -/
theorem physicalAiryFredholm_clock_translation {k : ℕ}
    (t : Fin k → ℝ) (c : ℝ) (w : Fin k × ℝ → ℝ) :
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → Fin k × ℝ, (Matrix.of fun i j =>
        physicalAirySpectralKernel ((t (z j).1 + c) - (t (z i).1 + c))
          (z i).2 (z j).2 * w (z j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod volume)) =
    (∑' m : ℕ, (-1 : ℝ)^m / m.factorial *
      ∫ z : Fin m → Fin k × ℝ, (Matrix.of fun i j =>
        physicalAirySpectralKernel (t (z j).1 - t (z i).1)
          (z i).2 (z j).2 * w (z j)).det
        ∂(Measure.pi fun _ => (Measure.count : Measure (Fin k)).prod volume)) := by
  -- Compare each Fredholm coefficient pointwise in its tuple integral.
  refine tsum_congr fun m => ?_
  congr 1
  refine integral_congr_ae ?_
  filter_upwards with z
  -- The common shift cancels from the two clock arguments in every entry.
  congr 1
  ext i j
  ring_nf

end PathLaws
