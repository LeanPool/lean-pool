/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113KMSPositivity
public import Mathlib.LinearAlgebra.Matrix.Vec

/-! DRE20 BR12 §5: actual finite GKSL superoperator in KMS/GNS
coordinates, conditional source-faithful Dirichlet PSD, and the conditional
base-plus-modular-bridge scalar sum-kernel. Physical I16 sampler and gap remain
separate. -/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
namespace C113

variable {n : Type*} [Fintype n]

/-- The source's strict-KMS pairing is the Hilbert--Schmidt Gram form after
conjugation by the positive square root of M. -/
theorem kmsPairing_eq_hs_gram {M : Matrix n n ℂ} (hM : M.PosDef)
    (X : Matrix n n ℂ) :
    open scoped Classical in
    kmsPairing M X X =
      Matrix.trace (((CFC.sqrt M * X * CFC.sqrt M)ᴴ) *
        (CFC.sqrt M * X * CFC.sqrt M)) := by
  classical
  let S : Matrix n n ℂ := CFC.sqrt M
  have hS : S.IsHermitian := by
    simpa only [sub_zero] using (CFC.sqrt_nonneg M).isHermitian
  have hSS : S * S = M := CFC.sqrt_mul_sqrt_self M hM.posSemidef.nonneg
  change (Xᴴ * (M * X * M)).trace =
    ((S * X * S)ᴴ * (S * X * S)).trace
  calc
    (Xᴴ * (M * X * M)).trace =
        (Xᴴ * ((S * S) * X * (S * S))).trace := by rw [hSS]
    _ = ((Xᴴ * S * S * X * S) * S).trace := by
      simp only [Matrix.mul_assoc]
    _ = (S * (Xᴴ * S * S * X * S)).trace := Matrix.trace_mul_comm _ _
    _ = ((S * X * S)ᴴ * (S * X * S)).trace := by
      simp only [Matrix.conjTranspose_mul, hS.eq, Matrix.mul_assoc]

/-- Positive definiteness of the actual strict-KMS metric, without assuming
positivity of any Dirichlet operator. -/
theorem kmsPairing_self_pos {M : Matrix n n ℂ} (hM : M.PosDef)
    {X : Matrix n n ℂ} (hX : X ≠ 0) : 0 < kmsPairing M X X := by
  classical
  let S : Matrix n n ℂ := CFC.sqrt M
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr <|
    (CFC.isUnit_sqrt_iff M hM.posSemidef.nonneg).mpr hM.isUnit
  have hSX : S * X * S ≠ 0 := by
    intro hz
    let _ := hS.isUnit.invertible
    have hs := congrArg (fun Z : Matrix n n ℂ ↦ S⁻¹ * Z * S⁻¹) hz
    apply hX
    simpa [Matrix.mul_assoc] using hs
  rw [kmsPairing_eq_hs_gram hM]
  have hnon := (Matrix.posSemidef_conjTranspose_mul_self (S * X * S)).trace_nonneg
  have hne : Matrix.trace ((S * X * S)ᴴ * (S * X * S)) ≠ 0 := by
    intro hz
    exact hSX (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hz)
  exact lt_of_le_of_ne hnon hne.symm

end C113

namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The actual Heisenberg GKSL expression as a linear endomorphism. -/
noncomputable def generatorAdjointLinear (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) :
    Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun := generatorAdjoint B L
  map_add' := by
    intro X Y
    simp only [generatorAdjoint, noiseAdjoint, Matrix.mul_add,
      Matrix.add_mul, Finset.sum_add_distrib, smul_add]
    module
  map_smul' := by
    intro a X
    change generatorAdjoint B L (a • X) = a • generatorAdjoint B L X
    simp only [generatorAdjoint, noiseAdjoint, Matrix.mul_smul,
      Matrix.smul_mul, Finset.smul_sum, smul_add, smul_sub]
    module

end C113

namespace C113
open Module
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- The standard matrix basis in column-major order. -/
noncomputable def matrixVecBasis : Basis (n × n) ℂ (Matrix n n ℂ) :=
  (Matrix.stdBasis ℂ n n).reindex (Equiv.prodComm n n)
omit [DecidableEq n] in theorem matrixVecBasis_repr_eq_vec (X : Matrix n n ℂ) :
    (matrixVecBasis (n := n)).repr X = Matrix.vec X := by
  ext p
  simp [matrixVecBasis, Matrix.vec]
  cases p
  rfl
end C113

namespace C113
open Module
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The actual generator in column-major vectorization. -/
noncomputable def generatorVecCoordinate (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  LinearMap.toMatrix (matrixVecBasis (n := n)) (matrixVecBasis (n := n))
    (generatorAdjointLinear B L)

theorem generatorVecCoordinate_mulVec (B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) (X : Matrix n n ℂ) :
    generatorVecCoordinate B L *ᵥ Matrix.vec X =
      Matrix.vec (generatorAdjoint B L X) := by
  change generatorVecCoordinate B L *ᵥ (matrixVecBasis (n := n)).repr X =
    (matrixVecBasis (n := n)).repr (generatorAdjoint B L X)
  exact (generatorAdjointLinear B L).toMatrix_mulVec_repr
    (matrixVecBasis (n := n)) (matrixVecBasis (n := n)) X

/-- Exact positive KMS coordinate metric associated to faithful M. -/
noncomputable def kmsCoordinateMetric (M : Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ := Mᵀ ⊗ₖ M

omit [DecidableEq n] [Fintype n] in
theorem kmsCoordinateMetric_posDef {M : Matrix n n ℂ} (hM : M.PosDef) :
    (kmsCoordinateMetric M).PosDef := by
  exact hM.transpose.kronecker hM

omit [DecidableEq n] in theorem kmsCoordinateMetric_mulVec (M X : Matrix n n ℂ) :
    kmsCoordinateMetric M *ᵥ Matrix.vec X = Matrix.vec (gamma M X) := by
  simpa only [kmsCoordinateMetric, gamma, Matrix.transpose_transpose] using
    (Matrix.kronecker_mulVec_vec M X Mᵀ)

omit [DecidableEq n] in theorem kmsPairing_eq_metric_dot (M X Y : Matrix n n ℂ) :
    kmsPairing M X Y =
      star (Matrix.vec X) ⬝ᵥ (kmsCoordinateMetric M *ᵥ Matrix.vec Y) := by
  rw [kmsCoordinateMetric_mulVec]
  exact (Matrix.star_vec_dotProduct_vec X (gamma M Y)).symm

end C113

namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The faithful GNS form used by the stationary carré identity, in the
same column-major coordinates as the actual superoperator. -/
noncomputable def gnsCoordinateMetric (ρ : Matrix n n ℂ) :
    Matrix (n × n) (n × n) ℂ := ρᵀ ⊗ₖ (1 : Matrix n n ℂ)

omit [Fintype n] in
theorem gnsCoordinateMetric_posDef {ρ : Matrix n n ℂ} (hρ : ρ.PosDef) :
    (gnsCoordinateMetric ρ).PosDef := by
  unfold gnsCoordinateMetric
  exact hρ.transpose.kronecker Matrix.PosDef.one

theorem gnsCoordinateMetric_mulVec (ρ X : Matrix n n ℂ) :
    gnsCoordinateMetric ρ *ᵥ Matrix.vec X = Matrix.vec (X * ρ) := by
  simpa only [gnsCoordinateMetric, Matrix.one_mul,
    Matrix.transpose_transpose] using
    (Matrix.kronecker_mulVec_vec (1 : Matrix n n ℂ) X ρᵀ)

theorem gnsPairing_eq_metric_dot (ρ X Y : Matrix n n ℂ) :
    Matrix.trace (ρ * (Xᴴ * Y)) =
      star (Matrix.vec X) ⬝ᵥ (gnsCoordinateMetric ρ *ᵥ Matrix.vec Y) := by
  rw [gnsCoordinateMetric_mulVec]
  rw [Matrix.star_vec_dotProduct_vec X (Y * ρ)]
  exact (Matrix.trace_mul_cycle' Xᴴ Y ρ).symm

end C113

namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The actual finite GKSL superoperator is dissipative in its faithful GNS
coordinate metric; no KMS Dirichlet positivity is postulated. -/
theorem generatorVecCoordinate_gns_dissipative
    {B ρ : Matrix n n ℂ} (hB : B.IsHermitian) (hρ : ρ.PosDef)
    (L : k → Matrix n n ℂ) (hstat : generator B L ρ = 0) :
    ∀ v : n × n → ℂ,
      (star v ⬝ᵥ (gnsCoordinateMetric ρ *ᵥ
        (generatorVecCoordinate B L *ᵥ v))).re ≤ 0 := by
  intro v
  let X : Matrix n n ℂ := of fun i j => v (j,i)
  have hv : Matrix.vec X = v := by
    funext ⟨i,j⟩
    rfl
  have hd := generatorAdjoint_gns_dissipative hB hρ L hstat X
  rw [← hv, generatorVecCoordinate_mulVec,
    ← gnsPairing_eq_metric_dot] at *
  exact hd

/-- The source's actual KMS symmetry in the exact finite coordinates, stated
as the sesquilinear weighted-adjoint relation. -/
theorem generatorVecCoordinate_kms_adjoint_form
    {M B : Matrix n n ℂ} (hM : M.PosDef) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ)
    (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (hSyl : B * M + M * B =
      (Complex.I / 2) • (jumpIntensity L * M - M * jumpIntensity L))
    (v w : n × n → ℂ) :
    star w ⬝ᵥ (kmsCoordinateMetric M *ᵥ
      (generatorVecCoordinate B L *ᵥ v)) =
    star (generatorVecCoordinate B L *ᵥ w) ⬝ᵥ
      (kmsCoordinateMetric M *ᵥ v) := by
  let X : Matrix n n ℂ := of fun i j => v (j,i)
  let Y : Matrix n n ℂ := of fun i j => w (j,i)
  have hv : Matrix.vec X = v := by funext ⟨i,j⟩; rfl
  have hw : Matrix.vec Y = w := by funext ⟨i,j⟩; rfl
  have hs := generatorAdjoint_kms_symmetric hM.isHermitian hB L hL hSyl X Y
  rw [kmsPairing_eq_metric_dot, kmsPairing_eq_metric_dot,
    ← generatorVecCoordinate_mulVec B L X,
    ← generatorVecCoordinate_mulVec B L Y] at hs
  simpa only [hv, hw] using hs

end C113

namespace C113
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem weighted_adjoint_of_form {P G : Matrix ι ι ℂ}
    (hform : ∀ v w : ι → ℂ,
      star w ⬝ᵥ (P *ᵥ (G *ᵥ v)) =
        star (G *ᵥ w) ⬝ᵥ (P *ᵥ v)) :
    P * G = Gᴴ * P := by
  classical
  ext i j
  have h := hform (Pi.single j (1 : ℂ)) (Pi.single i (1 : ℂ))
  simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, Pi.single_apply] using h

end C113

namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- Exact weighted matrix symmetry of the physical-coordinate generator,
derived from the retained modular-jump and Sylvester conditions. -/
theorem generatorVecCoordinate_kms_weighted_adjoint
    {M B : Matrix n n ℂ} (hM : M.PosDef) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ)
    (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (hSyl : B * M + M * B =
      (Complex.I / 2) • (jumpIntensity L * M - M * jumpIntensity L)) :
    kmsCoordinateMetric M * generatorVecCoordinate B L =
      (generatorVecCoordinate B L)ᴴ * kmsCoordinateMetric M := by
  exact weighted_adjoint_of_form
    (generatorVecCoordinate_kms_adjoint_form hM hB L hL hSyl)

end C113

namespace C113
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugating a generator self-adjoint in a positive metric by its metric
square root yields an ordinary Hermitian matrix. -/
theorem hermitian_similarity_of_weighted_adjoint
    {P G : Matrix ι ι ℂ} (hP : P.PosDef)
    (hAdj : P * G = Gᴴ * P) :
    (CFC.sqrt P * G * (CFC.sqrt P)⁻¹).IsHermitian := by
  let S : Matrix ι ι ℂ := CFC.sqrt P
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr <|
    (CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).mpr hP.isUnit
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hPG : (P * G).IsHermitian := by
    change (P * G)ᴴ = P * G
    rw [Matrix.conjTranspose_mul, hP.isHermitian.eq]
    exact hAdj.symm
  have hconj : ((S⁻¹)ᴴ * (P * G) * S⁻¹).IsHermitian :=
    isHermitian_conjTranspose_mul_mul S⁻¹ hPG
  have hrewrite : (S⁻¹)ᴴ * (P * G) * S⁻¹ = S * G * S⁻¹ := by
    rw [hS.isHermitian.inv.eq, ← hSS]
    let _ := hS.isUnit.invertible
    simp [Matrix.mul_assoc]
  rw [hrewrite] at hconj
  exact hconj

end C113

namespace C113
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A Hermitian generator in a faithful metric inherits nonpositive spectrum
from dissipativity in another faithful metric. -/
theorem weighted_similarity_neg_posSemidef
    {P Q G : Matrix ι ι ℂ} (hP : P.PosDef) (hQ : Q.PosDef)
    (hAdj : P * G = Gᴴ * P)
    (hdiss : ∀ v : ι → ℂ,
      (star v ⬝ᵥ (Q *ᵥ (G *ᵥ v))).re ≤ 0) :
    (-(CFC.sqrt P * G * (CFC.sqrt P)⁻¹)).PosSemidef := by
  let S : Matrix ι ι ℂ := CFC.sqrt P
  let T : Matrix ι ι ℂ := S⁻¹
  let H : Matrix ι ι ℂ := S * G * T
  let Q' : Matrix ι ι ℂ := Tᴴ * Q * T
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr <|
    (CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).mpr hP.isUnit
  have hH : H.IsHermitian := hermitian_similarity_of_weighted_adjoint hP hAdj
  have hQ' : Q'.PosDef := hQ.conjTranspose_mul_mul_same hS.inv.mulVec_injective
  let _ := hS.isUnit.invertible
  have hTS : T * S = 1 := by simp [T]
  have hprod : Q' * H = Tᴴ * (Q * G) * T := by
    dsimp [Q', H]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc T S (G * T), hTS]
    simp only [one_mul]
  have hdissH : ∀ u : ι → ℂ,
      (star u ⬝ᵥ (Q' *ᵥ (H *ᵥ u))).re ≤ 0 := by
    intro u
    have hquad : star u ⬝ᵥ (Q' *ᵥ (H *ᵥ u)) =
        star (T *ᵥ u) ⬝ᵥ (Q *ᵥ (G *ᵥ (T *ᵥ u))) := by
      rw [Matrix.mulVec_mulVec, hprod]
      simp only [Matrix.mulVec_mulVec, Matrix.star_mulVec,
        Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      simp only [Matrix.mul_assoc]
    rw [hquad]
    exact hdiss (T *ᵥ u)
  change (-H).PosSemidef
  exact neg_posSemidef_of_hermitian_weighted_dissipative hH hQ' hdissH

end C113

namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The actual strict-KMS Dirichlet coordinate matrix, obtained by
hermitizing the full Heisenberg superoperator with the exact positive
Kronecker metric of faithful M. -/
noncomputable def kmsDirichletCoordinate (M B : Matrix n n ℂ)
    (L : k → Matrix n n ℂ) : Matrix (n × n) (n × n) ℂ :=
  -(CFC.sqrt (kmsCoordinateMetric M) * generatorVecCoordinate B L *
      (CFC.sqrt (kmsCoordinateMetric M))⁻¹)

/-- Actual strict-KMS Dirichlet PSD follows from modular-jump/Sylvester
symmetry and faithful stationary GNS dissipativity. Neither PSD nor a gap
is an input. -/
theorem kmsDirichletCoordinate_posSemidef
    {M B ρ : Matrix n n ℂ} (hM : M.PosDef) (hB : B.IsHermitian)
    (hρ : ρ.PosDef) (L : k → Matrix n n ℂ)
    (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (hSyl : B * M + M * B =
      (Complex.I / 2) • (jumpIntensity L * M - M * jumpIntensity L))
    (hstat : generator B L ρ = 0) :
    (kmsDirichletCoordinate M B L).PosSemidef := by
  exact weighted_similarity_neg_posSemidef
    (kmsCoordinateMetric_posDef hM) (gnsCoordinateMetric_posDef hρ)
    (generatorVecCoordinate_kms_weighted_adjoint hM hB L hL hSyl)
    (generatorVecCoordinate_gns_dissipative hB hρ L hstat)

/-- Source contract: a faithful modular matrix, modular jumps and their
Hermitian canonical completion are sufficient for PSD of the actual strict-
KMS Dirichlet matrix. Stationarity and faithfulness of M² are derived. -/
theorem kmsDirichletCoordinate_posSemidef_of_modular_completion
    {M B : Matrix n n ℂ} (hM : M.PosDef) (hB : B.IsHermitian)
    (L : k → Matrix n n ℂ)
    (hL : ∀ a, M * (L a)ᴴ = L a * M)
    (hSyl : B * M + M * B =
      (Complex.I / 2) • (jumpIntensity L * M - M * jumpIntensity L)) :
    (kmsDirichletCoordinate M B L).PosSemidef := by
  have hρ : (M * M).PosDef := by
    simpa only [hM.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self M hM.mulVec_injective
  exact kmsDirichletCoordinate_posSemidef hM hB hρ L hL hSyl
    (generator_stationary hM.isHermitian hB L hL hSyl)

end C113

namespace C113.WeakBridge
open C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b] [Nonempty b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- The constructed source bridge has an actual PSD strict-KMS Dirichlet
matrix, together with the retained positive sector-projection energy.
The Sylvester equation is returned, so no KMS positivity premise is hidden. -/
theorem exists_completed_bridge_kms_dirichlet_psd_energy_pos
    {A B : BulkOp} (hA : A.PosDef) (hB : B.PosDef)
    {r : ℝ} (hr : r ≠ 0) :
    ∃ C : SpinOp, C.IsHermitian ∧
      (C * sectorDiagonal A B + sectorDiagonal A B * C =
        (Complex.I / 2) •
          (C113.jumpIntensity (fun _ : Unit ↦ bridge A B r) * sectorDiagonal A B -
           sectorDiagonal A B * C113.jumpIntensity (fun _ : Unit ↦ bridge A B r))) ∧
      (C113.kmsDirichletCoordinate (sectorDiagonal A B) C
        (fun _ : Unit ↦ bridge A B r)).PosSemidef ∧
      0 < -Matrix.trace (sectorDiagonal A B * plusProjectionᴴ *
        sectorDiagonal A B * C113.generatorAdjoint C
          (fun _ : Unit ↦ bridge A B r) plusProjection) := by
  let M : SpinOp := sectorDiagonal A B
  have hM : M.PosDef := sectorDiagonal_posDef hA hB
  obtain ⟨C, hC, hSyl⟩ :=
    C113.exists_hermitian_sylvester_of_posDef hM
      (C113.jumpIntensity (fun _ : Unit ↦ bridge A B r))
      (C113.jumpIntensity_hermitian (fun _ : Unit ↦ bridge A B r))
  have hmod : ∀ a : Unit, M * (bridge A B r)ᴴ = bridge A B r * M :=
    fun _ => bridge_modular hA hB r
  have hPSD := C113.kmsDirichletCoordinate_posSemidef_of_modular_completion
    hM hC (fun _ : Unit ↦ bridge A B r) hmod hSyl
  have hEnergy := (completed_bridge_kms_energy_pos hA hB hr hC hSyl).2.2
  exact ⟨C, hC, hSyl, hPSD, hEnergy⟩

end C113.WeakBridge

namespace C113
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Kernel transport through the exact positive square-root similarity. -/
theorem sqrt_similarity_kernel_iff
    {P G : Matrix ι ι ℂ} (hP : P.PosDef) (v : ι → ℂ) :
    (-(CFC.sqrt P * G * (CFC.sqrt P)⁻¹)) *ᵥ
      (CFC.sqrt P *ᵥ v) = 0 ↔ G *ᵥ v = 0 := by
  let S : Matrix ι ι ℂ := CFC.sqrt P
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr <|
    (CFC.isUnit_sqrt_iff P hP.posSemidef.nonneg).mpr hP.isUnit
  let _ := hS.isUnit.invertible
  have hcancel : S⁻¹ * S = 1 := by simp
  have hcalc : (-(S * G * S⁻¹)) *ᵥ (S *ᵥ v) = -(S *ᵥ (G *ᵥ v)) := by
    rw [Matrix.neg_mulVec, Matrix.mulVec_mulVec]
    simp [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, hcancel]
  rw [hcalc]
  constructor
  · intro hz
    have hs : S *ᵥ (G *ᵥ v) = 0 := neg_eq_zero.mp hz
    exact hS.mulVec_injective (by simpa only [Matrix.mulVec_zero] using hs)
  · intro hz
    simp [hz]

end C113

namespace C113
variable {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k]

/-- The actual strict-KMS Dirichlet kernel equals the fixed-observable kernel
of the full finite GKSL adjoint after faithful coordinate transport. -/
theorem kmsDirichletCoordinate_kernel_iff
    {M : Matrix n n ℂ} (hM : M.PosDef)
    (B : Matrix n n ℂ) (L : k → Matrix n n ℂ)
    (X : Matrix n n ℂ) :
    kmsDirichletCoordinate M B L *ᵥ
      (CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec X) = 0 ↔
        generatorAdjoint B L X = 0 := by
  change (-(CFC.sqrt (kmsCoordinateMetric M) * generatorVecCoordinate B L *
    (CFC.sqrt (kmsCoordinateMetric M))⁻¹)) *ᵥ
      (CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec X) = 0 ↔
        generatorAdjoint B L X = 0
  rw [sqrt_similarity_kernel_iff (kmsCoordinateMetric_posDef hM)]
  rw [generatorVecCoordinate_mulVec]
  exact Matrix.vec_eq_zero_iff

/-- Two actual strict-KMS Dirichlet matrices sharing a faithful modular
matrix have kernel-of-sum equal to the intersection of their actual fixed
observable kernels. Each PSD premise is derived from its own modular jumps
and Hermitian Sylvester completion; none is assumed. -/
theorem kmsDirichletCoordinate_sum_kernel_iff
    {M B₀ B₁ : Matrix n n ℂ} (hM : M.PosDef)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    {k₁ : Type*} [Fintype k₁]
    (L₀ : k → Matrix n n ℂ) (L₁ : k₁ → Matrix n n ℂ)
    (hL₀ : ∀ a, M * (L₀ a)ᴴ = L₀ a * M)
    (hL₁ : ∀ a, M * (L₁ a)ᴴ = L₁ a * M)
    (hSyl₀ : B₀ * M + M * B₀ =
      (Complex.I / 2) • (jumpIntensity L₀ * M - M * jumpIntensity L₀))
    (hSyl₁ : B₁ * M + M * B₁ =
      (Complex.I / 2) • (jumpIntensity L₁ * M - M * jumpIntensity L₁))
    (X : Matrix n n ℂ) :
    (kmsDirichletCoordinate M B₀ L₀ + kmsDirichletCoordinate M B₁ L₁) *ᵥ
      (CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec X) = 0 ↔
      generatorAdjoint B₀ L₀ X = 0 ∧ generatorAdjoint B₁ L₁ X = 0 := by
  have hPSD₀ := kmsDirichletCoordinate_posSemidef_of_modular_completion
    hM hB₀ L₀ hL₀ hSyl₀
  have hPSD₁ := kmsDirichletCoordinate_posSemidef_of_modular_completion
    hM hB₁ L₁ hL₁ hSyl₁
  rw [posSemidef_sum_kernel_iff hPSD₀ hPSD₁]
  rw [kmsDirichletCoordinate_kernel_iff hM B₀ L₀ X,
    kmsDirichletCoordinate_kernel_iff hM B₁ L₁ X]

end C113

namespace C113.WeakBridge
open C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b] [Nonempty b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ

/-- Conditional source §5 endpoint: once retained I16 sector primitivity,
base modular-jump compatibility and exact canonical Sylvester completion are
supplied, the actual base-plus-constructed-bridge strict-KMS Dirichlet kernel
is scalar. The sum PSD and kernel intersection are proved, not premises.
This does not prove the Ising sampler, positive gap or mixing rate. -/
theorem base_bridge_kms_sum_kernel_scalar
    {BPlus BMinus lPlus lMinus A B : BulkOp}
    (hBPlus : BPlus.IsHermitian) (hBMinus : BMinus.IsHermitian)
    (hA : A.PosDef) (hB : B.PosDef) {r : ℝ} (hr : r ≠ 0)
    (hCAR : lPlus * lPlusᴴ + lPlusᴴ * lPlus = (2 : ℂ) • (1 : BulkOp))
    (hI16Plus : ∀ X : BulkOp,
      C113.generatorAdjoint BPlus (fun _ : Unit ↦ lPlus) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp))
    (hI16Minus : ∀ X : BulkOp,
      C113.generatorAdjoint BMinus (fun _ : Unit ↦ lMinus) X = 0 →
        ∃ z : ℂ, X = z • (1 : BulkOp))
    (hModBase : ∀ a : Bool,
      sectorDiagonal A B * (conditionalJumps lPlus lMinus a)ᴴ =
        conditionalJumps lPlus lMinus a * sectorDiagonal A B)
    (hSylBase : sectorDiagonal BPlus BMinus * sectorDiagonal A B +
      sectorDiagonal A B * sectorDiagonal BPlus BMinus =
      (Complex.I / 2) •
        (C113.jumpIntensity (conditionalJumps lPlus lMinus) * sectorDiagonal A B -
         sectorDiagonal A B * C113.jumpIntensity (conditionalJumps lPlus lMinus)))
    {C : SpinOp} (hC : C.IsHermitian)
    (hSylBridge : C * sectorDiagonal A B + sectorDiagonal A B * C =
      (Complex.I / 2) •
        (C113.jumpIntensity (fun _ : Unit ↦ bridge A B r) * sectorDiagonal A B -
         sectorDiagonal A B * C113.jumpIntensity (fun _ : Unit ↦ bridge A B r)))
    (X : SpinOp)
    (hKernel :
      (C113.kmsDirichletCoordinate (sectorDiagonal A B)
        (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) +
       C113.kmsDirichletCoordinate (sectorDiagonal A B) C
        (fun _ : Unit ↦ bridge A B r)) *ᵥ
        (CFC.sqrt (C113.kmsCoordinateMetric (sectorDiagonal A B)) *ᵥ Matrix.vec X) = 0) :
    ∃ z : ℂ, X = z • (1 : SpinOp) := by
  let M : SpinOp := sectorDiagonal A B
  have hM : M.PosDef := sectorDiagonal_posDef hA hB
  have hρ : (M * M).PosDef := by
    simpa only [hM.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self M hM.mulVec_injective
  have hModBridge : ∀ a : Unit, M * (bridge A B r)ᴴ = bridge A B r * M :=
    fun _ => bridge_modular hA hB r
  have hBoth := (C113.kmsDirichletCoordinate_sum_kernel_iff
    hM (sectorDiagonal_hermitian hBPlus hBMinus) hC
    (conditionalJumps lPlus lMinus) (fun _ : Unit ↦ bridge A B r)
    hModBase hModBridge hSylBase hSylBridge X).mp hKernel
  have hstatBase := C113.generator_stationary hM.isHermitian
    (sectorDiagonal_hermitian hBPlus hBMinus)
    (conditionalJumps lPlus lMinus) hModBase hSylBase
  have hstatBridge := C113.generator_stationary hM.isHermitian hC
    (fun _ : Unit ↦ bridge A B r) hModBridge hSylBridge
  exact joint_base_bridge_fixed_scalar hBPlus hBMinus hρ hstatBase hCAR
    hI16Plus hI16Minus hA hB hr hC hρ hstatBridge X hBoth.1 hBoth.2

end C113.WeakBridge
