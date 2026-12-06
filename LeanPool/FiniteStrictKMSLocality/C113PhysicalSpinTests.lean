/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113PhysicalSpinLocality
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-! Physical support properties needed by the covariance obstruction. -/

@[expose] public section

namespace C113

theorem spinLocalSubspace_one {n : ℕ} (S : Set (Fin n)) :
    (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) ∈ spinLocalSubspace S := by
  simpa using (pauliWord_mem_spinLocalSubspace (S := S) (p := 0) (fun _ _ ↦ ⟨rfl, rfl⟩))

theorem spinLocalSubspace_conjTranspose {n : ℕ} (S : Set (Fin n))
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) (hM : M ∈ spinLocalSubspace S) :
    M.conjTranspose ∈ spinLocalSubspace S := by
  classical
  obtain ⟨A, rfl⟩ := hM
  refine ⟨A.conjTranspose, ?_⟩
  ext u v
  have hsymm : spinExteriorMatch S v u ↔ spinExteriorMatch S u v :=
    ⟨fun h s hs ↦ (h s hs).symm, fun h s hs ↦ (h s hs).symm⟩
  simp only [spinLocalLift_apply, Matrix.conjTranspose_apply, hsymm]
  split <;> simp

theorem spinForbiddenTailZero_of_local_interval {n a k : ℕ}
    {M : Matrix (SpinConfig n) (SpinConfig n) ℂ}
    (hM : M ∈ spinLocalSubspace (spinInterval n a (a + k))) :
    spinForbiddenTailZero k M := by
  intro Q hQ
  exact (spin_mem_interval_iff_jwCoord _ _ M).mp hM Q (fun h ↦ hQ ⟨a, h⟩)

/-- Coefficient tests for the exact physical width tail. -/
noncomputable def spinForbiddenTest {n : ℕ} (k : ℕ)
    (q : { Q : Finset (Fin (2 * n)) // ¬ JWFitsWidth (jwNaturalIndices n Q) k }) :
    Matrix (SpinConfig n) (SpinConfig n) ℂ →ₗ[ℂ] ℂ :=
  (jwMonomialBasis n).coord q.val

theorem spinForbiddenTailZero_iff_tests {n : ℕ} (k : ℕ)
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ) :
    spinForbiddenTailZero k M ↔ ∀ q, spinForbiddenTest k q M = 0 := by
  constructor
  · intro h q
    exact h q.val q.prop
  · intro h Q hQ
    exact h ⟨Q, hQ⟩

theorem spinForbiddenTest_one {n : ℕ} (k : ℕ)
    (q : { Q : Finset (Fin (2 * n)) // ¬ JWFitsWidth (jwNaturalIndices n Q) k }) :
    spinForbiddenTest k q (1 : Matrix (SpinConfig n) (SpinConfig n) ℂ) = 0 :=
  (spinForbiddenTailZero_iff_tests k 1).mp
    (spinForbiddenTailZero_of_local_interval (spinLocalSubspace_one (spinInterval n 0 (0 + k)))) q

theorem spinForbiddenTest_of_local_interval {n a : ℕ} (k : ℕ)
    (q : { Q : Finset (Fin (2 * n)) // ¬ JWFitsWidth (jwNaturalIndices n Q) k })
    (M : Matrix (SpinConfig n) (SpinConfig n) ℂ)
    (hM : M ∈ spinLocalSubspace (spinInterval n a (a + k))) :
    spinForbiddenTest k q M = 0 :=
  (spinForbiddenTailZero_iff_tests k M).mp (spinForbiddenTailZero_of_local_interval hM) q

end C113

end
