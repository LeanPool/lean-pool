/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C149.C149.ActualPlaneRankTransport

/-!
Abstract uniqueness of orthogonal projectors from their
actual matrix ranges. It does not supply any physical range equality.
-/

@[expose] public section


noncomputable section
open Matrix

namespace C149.DRE43LocalProjectionUniqueness
open C149.HelperPlaneWhitening

variable {k : Type*} [Fintype k] [DecidableEq k]

theorem idempotent_fixes_range (A B : Matrix k k ℂ)
    (hA : A * A = A) (hBA : matRange B ≤ matRange A) : A * B = B := by
  apply Matrix.toEuclideanLin.injective
  apply LinearMap.ext
  intro x
  obtain ⟨y, hy⟩ := hBA (LinearMap.mem_range_self B.toEuclideanLin x)
  have hfix : A.toEuclideanLin (A.toEuclideanLin y) = A.toEuclideanLin y := by
    simpa only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
      LinearMap.comp_apply] using congrArg (fun M => M.toEuclideanLin y) hA
  calc
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
        LinearMap.comp_apply]
    _ = A.toEuclideanLin (A.toEuclideanLin y) := by rw [hy]
    _ = B.toEuclideanLin x := by rw [hfix, hy]

theorem orthogonal_projector_eq_of_range (A B : Matrix k k ℂ)
    (hAh : A.IsHermitian) (hBh : B.IsHermitian)
    (hA : A * A = A) (hB : B * B = B)
    (hr : matRange A = matRange B) : A = B := by
  have hAB : A * B = B := idempotent_fixes_range A B hA hr.symm.le
  have hBA : B * A = A := idempotent_fixes_range B A hB hr.le
  have hABstar := congrArg Matrix.conjTranspose hAB
  have hBA' : B * A = B := by
    simpa only [Matrix.conjTranspose_mul, hAh.eq, hBh.eq] using hABstar
  exact hBA.symm.trans hBA'

end C149.DRE43LocalProjectionUniqueness
