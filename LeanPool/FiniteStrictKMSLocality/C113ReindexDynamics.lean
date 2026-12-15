/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113SpatialForwardBound
public import LeanPool.FiniteStrictKMSLocality.C113ChainGeometry

/-! Exact transport of actual GKSL exponentials across a finite basis
reindexing, for the literal physical-chain untouched-site witness. -/

@[expose] public section

noncomputable section
open Matrix
open scoped C113 ComplexOrder MatrixOrder BigOperators Matrix.Norms.Elementwise
namespace C113.ReindexDynamics
variable {n m k : Type*} [Fintype n] [Fintype m] [Fintype k]

lemma generator_submatrix (e : m ≃ n) (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    C113.generator (B.submatrix e e) (fun a => (L a).submatrix e e)
      (X.submatrix e e) = (C113.generator B L X).submatrix e e := by
  classical
  let φ := C113.ChainGeometry.reindexHom e
  have hs (A : Matrix n n ℂ) : φ Aᴴ = (φ A)ᴴ := rfl
  change C113.generator (φ B) (fun a => φ (L a)) (φ X) = φ (C113.generator B L X)
  simp only [C113.generator, C113.noiseMap, C113.jumpIntensity,
    map_sub, map_add, map_smul, map_mul, map_sum, hs]


/-- Exact exponential transport; no asserted dynamics similarity premise. -/
theorem channel_submatrix (e : m ≃ n) (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (t : ℝ) (X : Matrix n n ℂ) :
    C113.gkslChannel (B.submatrix e e) (fun a => (L a).submatrix e e) t
      (X.submatrix e e) = (C113.gkslChannel B L t X).submatrix e e := by
  let P : Matrix n n ℂ ≃L[ℂ] Matrix m m ℂ :=
    (Matrix.reindexLinearEquiv ℂ ℂ e.symm e.symm).toContinuousLinearEquiv
  let F := P.conjContinuousAlgEquiv
  let A := Matrix n n ℂ →L[ℂ] Matrix n n ℂ
  let D := Matrix m m ℂ →L[ℂ] Matrix m m ℂ
  let : NormedAlgebra ℚ A := NormedAlgebra.restrictScalars ℚ ℂ A
  let : NormedAlgebra ℚ D := NormedAlgebra.restrictScalars ℚ ℂ D
  have hG : F (C113.gkslOperator B L) =
      C113.gkslOperator (B.submatrix e e) (fun a => (L a).submatrix e e) := by
    apply ContinuousLinearMap.ext
    intro Y
    change (C113.generator B L (Y.submatrix e.symm e.symm)).submatrix e e =
      C113.generator (B.submatrix e e) (fun a => (L a).submatrix e e) Y
    rw [← generator_submatrix]
    simp [Matrix.submatrix_submatrix]
  have he : F (C113.gkslChannel B L t) =
      C113.gkslChannel (B.submatrix e e) (fun a => (L a).submatrix e e) t := by
    unfold C113.gkslChannel
    erw [NormedSpace.map_exp F F.continuous, map_smul, hG]
    rfl
  have hv := congrArg (fun G : D => G (P X)) he
  change P (C113.gkslChannel B L t (P.symm (P X))) =
    C113.gkslChannel (B.submatrix e e) (fun a => (L a).submatrix e e) t (P X) at hv
  rw [P.symm_apply_apply] at hv
  exact hv.symm

end C113.ReindexDynamics
