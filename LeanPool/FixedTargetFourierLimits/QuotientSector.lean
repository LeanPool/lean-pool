/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FixedTargetFourierLimits.CyclicQuotient
public import LeanPool.FixedTargetFourierLimits.GeneratorSector

/-! Quotient Sector for the selected C153 scope. -/

@[expose] public section

noncomputable section
open Matrix

namespace C153.QuotientSector

open C153.CyclicQuotient C153.Cemetery C153.GeneratorSector

/-- Every genuine tilted eigenpair at an `n`-th root of unity obeys the
rate-independent sector bound of the actual `n × q` state quotient generator.
The Fourier lift is nonzero, and no irreducibility or rate cap is assumed. -/
theorem tilted_root_of_unity_sector {q R n : ℕ} [NeZero n]
    (m : C153.FiniteSampleCH.Model q R) (z lam : ℂ) (hz : z ^ n = 1)
    (v : Fin q → ℂ) (hv : v ≠ 0)
    (heig : (m.tilted z).mulVec v = lam • v) :
    |lam.im| ≤ (Fintype.card (ZMod n × Fin q) + 1 : ℝ) * (-lam.re) := by
  classical
  let G : Matrix (ZMod n × Fin q) (ZMod n × Fin q) ℝ :=
    quotientGeneratorReal m
  have hcast : quotientGenerator m = complexify G := by
    ext i j
    exact quotientGenerator_real_cast m i j
  obtain ⟨w, hw, hwe⟩ :=
    root_of_unity_quotient_eigenpair m z lam hz v hv heig
  have heigG : (complexify G).mulVec w = lam • w := by
    rw [← hcast]
    exact hwe
  have hscalar :
      (Matrix.scalar (ZMod n × Fin q) lam).mulVec w = lam • w := by
    funext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply]
  have hzero :
      (Matrix.scalar (ZMod n × Fin q) lam - complexify G).mulVec w = 0 := by
    rw [Matrix.sub_mulVec, hscalar, heigG]
    exact sub_self _
  have hdet :
      (Matrix.scalar (ZMod n × Fin q) lam - complexify G).det = 0 :=
    Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw, hzero⟩
  have hroot : (complexify G).charpoly.IsRoot lam := by
    change (complexify G).charpoly.eval lam = 0
    rw [Matrix.eval_charpoly]
    exact hdet
  exact characteristic_root_sector G
    (fun i j hij => quotientGeneratorReal_offdiag_nonneg m i j hij)
    (quotientGeneratorReal_column_sum_zero m) lam hroot

/-- Characteristic-root form of the physical quotient sector theorem. This is
the form needed when generator roots arise from spectral mapping. -/
theorem tilted_root_of_unity_charpoly_sector {q R n : ℕ} [NeZero n]
    (m : C153.FiniteSampleCH.Model q R) (z lam : ℂ) (hz : z ^ n = 1)
    (hroot : (m.tilted z).charpoly.IsRoot lam) :
    |lam.im| ≤ (Fintype.card (ZMod n × Fin q) + 1 : ℝ) * (-lam.re) := by
  classical
  have hdet :
      (Matrix.scalar (Fin q) lam - m.tilted z).det = 0 := by
    rw [← Matrix.eval_charpoly]
    exact hroot
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hscalar : (Matrix.scalar (Fin q) lam).mulVec v = lam • v := by
    funext i
    simp [Matrix.scalar_apply, Matrix.mulVec_diagonal, Pi.smul_apply]
  have heig : (m.tilted z).mulVec v = lam • v := by
    rw [Matrix.sub_mulVec, hscalar] at hmul
    exact (sub_eq_zero.mp hmul).symm
  exact tilted_root_of_unity_sector m z lam hz v hv heig


end C153.QuotientSector
