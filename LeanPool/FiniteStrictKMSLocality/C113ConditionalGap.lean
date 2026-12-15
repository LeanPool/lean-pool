/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.FiniteStrictKMSLocality.C113ActualKMSBinding

/-! C113 Conditional Gap for the selected C113 scope. -/

@[expose] public section

open Matrix
open scoped MatrixOrder ComplexOrder
namespace C113
variable {ι : Type*} [Fintype ι]
private theorem orthog_scalar_zero (w : ι → ℂ) (z : ℂ)
    (horth : star w ⬝ᵥ (z • w) = 0) : z • w = 0 := by
  by_cases hw : w = 0
  · simp [hw]
  have hq : star w ⬝ᵥ w ≠ 0 := by
    intro h
    exact hw (dotProduct_star_self_eq_zero.mp h)
  have hz : z = 0 := by
    have h : z * (star w ⬝ᵥ w) = 0 := by
      calc
        z * (star w ⬝ᵥ w) = star w ⬝ᵥ (z • w) := by
          simp [dotProduct, Finset.mul_sum, mul_comm, mul_assoc]
        _ = 0 := horth
    exact (mul_eq_zero.mp h).resolve_right hq
  simp [hz]
end C113

namespace C113
variable {ι : Type*} [Fintype ι]

/-- The genuine Euclidean-coordinate Rayleigh gap, with the `ℓ²` unit sphere
used by the source's finite KMS Hermitization. -/
theorem exists_positive_euclidean_unit_sector_gap
    (D : Matrix ι ι ℂ) (hD : D.PosSemidef) (w : ι → ℂ)
    (hker : ∀ v : ι → ℂ, star w ⬝ᵥ v = 0 → D *ᵥ v = 0 → v = 0) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : EuclideanSpace ℂ ι,
      ‖v‖ = 1 →
      star w ⬝ᵥ (EuclideanSpace.equiv ι ℂ v) = 0 →
      g ≤ (star (EuclideanSpace.equiv ι ℂ v) ⬝ᵥ
        (D *ᵥ (EuclideanSpace.equiv ι ℂ v))).re := by
  let e : EuclideanSpace ℂ ι ≃L[ℂ] ι → ℂ := EuclideanSpace.equiv ι ℂ
  let s : Set (EuclideanSpace ℂ ι) := Metric.sphere 0 1 ∩
    {v | star w ⬝ᵥ e v = 0}
  let q : EuclideanSpace ℂ ι → ℝ :=
    fun v => (star (e v) ⬝ᵥ (D *ᵥ e v)).re
  have horthcontPi : Continuous (fun v : ι → ℂ => star w ⬝ᵥ v) := by
    simp only [dotProduct]
    fun_prop
  have horthcont : Continuous (fun v : EuclideanSpace ℂ ι => star w ⬝ᵥ e v) :=
    horthcontPi.comp e.continuous
  have horthclosed : IsClosed {v : EuclideanSpace ℂ ι | star w ⬝ᵥ e v = 0} :=
    isClosed_eq horthcont continuous_const
  have hscompact : IsCompact s :=
    (isCompact_sphere (0 : EuclideanSpace ℂ ι) 1).inter_right horthclosed
  have hqcontPi : Continuous (fun v : ι → ℂ => (star v ⬝ᵥ (D *ᵥ v)).re) := by
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hqcont : Continuous q := hqcontPi.comp e.continuous
  have hpos : ∀ v ∈ s, 0 < q v := by
    intro v hv
    have hvnorm : ‖v‖ = 1 := by simpa [s, Metric.mem_sphere] using hv.1
    have hvne : v ≠ 0 := by
      intro hz
      simp [hz] at hvnorm
    have hevne : e v ≠ 0 := by
      intro he
      apply hvne
      apply e.injective
      simpa using he
    have hqne : star (e v) ⬝ᵥ (D *ᵥ e v) ≠ 0 := by
      intro hzero
      exact hevne (hker (e v) hv.2 (hD.dotProduct_mulVec_zero_iff.mp hzero))
    exact (Complex.lt_def.mp (lt_of_le_of_ne
      (hD.dotProduct_mulVec_nonneg (e v)) hqne.symm)).1
  by_cases hsne : s.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := hscompact.exists_isMinOn hsne hqcont.continuousOn
    refine ⟨q v₀, hpos v₀ hv₀, ?_⟩
    intro v hvnorm hvorth
    exact hmin ⟨by simpa [Metric.mem_sphere] using hvnorm, hvorth⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro v hvnorm hvorth
    exfalso
    exact hsne ⟨v, ⟨by simpa [Metric.mem_sphere] using hvnorm, hvorth⟩⟩

end C113

namespace C113
variable {n k k₁ : Type*} [Fintype n] [DecidableEq n] [Fintype k] [Fintype k₁]
theorem exists_actual_kms_euclidean_unit_gap_of_joint_fixed_scalar
    {M B₀ B₁ : Matrix n n ℂ} (hM : M.PosDef)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (L₀ : k → Matrix n n ℂ) (L₁ : k₁ → Matrix n n ℂ)
    (hL₀ : ∀ a, M * (L₀ a)ᴴ = L₀ a * M)
    (hL₁ : ∀ a, M * (L₁ a)ᴴ = L₁ a * M)
    (hSyl₀ : B₀ * M + M * B₀ =
      (Complex.I / 2) • (jumpIntensity L₀ * M - M * jumpIntensity L₀))
    (hSyl₁ : B₁ * M + M * B₁ =
      (Complex.I / 2) • (jumpIntensity L₁ * M - M * jumpIntensity L₁))
    (hscalar : ∀ X : Matrix n n ℂ,
      generatorAdjoint B₀ L₀ X = 0 → generatorAdjoint B₁ L₁ X = 0 →
      ∃ z : ℂ, X = z • (1 : Matrix n n ℂ)) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : EuclideanSpace ℂ (n × n),
      ‖v‖ = 1 →
      star (CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec (1 : Matrix n n ℂ)) ⬝ᵥ
        (EuclideanSpace.equiv (n × n) ℂ v) = 0 →
      g ≤ (star (EuclideanSpace.equiv (n × n) ℂ v) ⬝ᵥ
        ((kmsDirichletCoordinate M B₀ L₀ +
            kmsDirichletCoordinate M B₁ L₁) *ᵥ (EuclideanSpace.equiv (n × n) ℂ v))).re := by
  let P := kmsCoordinateMetric M
  let S := CFC.sqrt P
  let D := kmsDirichletCoordinate M B₀ L₀ + kmsDirichletCoordinate M B₁ L₁
  let w := S *ᵥ Matrix.vec (1 : Matrix n n ℂ)
  have hPSD₀ := kmsDirichletCoordinate_posSemidef_of_modular_completion
    hM hB₀ L₀ hL₀ hSyl₀
  have hPSD₁ := kmsDirichletCoordinate_posSemidef_of_modular_completion
    hM hB₁ L₁ hL₁ hSyl₁
  have hD : D.PosSemidef := hPSD₀.add hPSD₁
  have hS₀ : S.PosSemidef := (CFC.sqrt_nonneg P).posSemidef
  have hS : S.PosDef := hS₀.posDef_iff_isUnit.mpr <|
    (CFC.isUnit_sqrt_iff P (kmsCoordinateMetric_posDef hM).posSemidef.nonneg).mpr
      (kmsCoordinateMetric_posDef hM).isUnit
  let _ := hS.isUnit.invertible
  have hker : ∀ v : (n × n) → ℂ, star w ⬝ᵥ v = 0 → D *ᵥ v = 0 → v = 0 := by
    intro v hvorth hvker
    obtain ⟨X, hX⟩ := (Matrix.vec_bijective (m := n) (n := n) (R := ℂ)).surjective
      (S⁻¹ *ᵥ v)
    have hv : S *ᵥ Matrix.vec X = v := by
      rw [hX, Matrix.mulVec_mulVec]
      simp
    have hkernelX : D *ᵥ (S *ᵥ Matrix.vec X) = 0 := by simpa only [hv] using hvker
    have hboth := (kmsDirichletCoordinate_sum_kernel_iff hM hB₀ hB₁
      L₀ L₁ hL₀ hL₁ hSyl₀ hSyl₁ X).mp hkernelX
    obtain ⟨z, hz⟩ := hscalar X hboth.1 hboth.2
    have hvscalar : v = z • w := by
      rw [← hv, hz, Matrix.vec_smul, Matrix.mulVec_smul]
    rw [hvscalar] at hvorth
    rw [hvscalar]
    exact orthog_scalar_zero w z hvorth
  simpa only [P, S, D, w] using exists_positive_euclidean_unit_sector_gap D hD w hker

end C113

namespace C113.WeakBridge
open C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b] [Nonempty b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ
theorem exists_base_bridge_conditional_kms_euclidean_unit_gap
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
         sectorDiagonal A B * C113.jumpIntensity (fun _ : Unit ↦ bridge A B r))) :
    ∃ g : ℝ, 0 < g ∧ ∀ v : EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b)),
      ‖v‖ = 1 →
      star (CFC.sqrt (C113.kmsCoordinateMetric (sectorDiagonal A B)) *ᵥ
        Matrix.vec (1 : SpinOp)) ⬝ᵥ (EuclideanSpace.equiv _ ℂ v) = 0 →
      g ≤ (star (EuclideanSpace.equiv _ ℂ v) ⬝ᵥ
        ((C113.kmsDirichletCoordinate (sectorDiagonal A B)
            (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) +
          C113.kmsDirichletCoordinate (sectorDiagonal A B) C
            (fun _ : Unit ↦ bridge A B r)) *ᵥ (EuclideanSpace.equiv _ ℂ v))).re := by
  let M : SpinOp := sectorDiagonal A B
  have hM : M.PosDef := sectorDiagonal_posDef hA hB
  have hρ : (M * M).PosDef := by
    simpa only [hM.isHermitian.eq] using
      Matrix.PosDef.conjTranspose_mul_self M hM.mulVec_injective
  have hModBridge : ∀ a : Unit, M * (bridge A B r)ᴴ = bridge A B r * M :=
    fun _ => bridge_modular hA hB r
  have hstatBase := C113.generator_stationary hM.isHermitian
    (sectorDiagonal_hermitian hBPlus hBMinus)
    (conditionalJumps lPlus lMinus) hModBase hSylBase
  have hstatBridge := C113.generator_stationary hM.isHermitian hC
    (fun _ : Unit ↦ bridge A B r) hModBridge hSylBridge
  have hscalar : ∀ X : SpinOp,
      C113.generatorAdjoint (sectorDiagonal BPlus BMinus)
        (conditionalJumps lPlus lMinus) X = 0 →
      C113.generatorAdjoint C (fun _ : Unit ↦ bridge A B r) X = 0 →
      ∃ z : ℂ, X = z • (1 : SpinOp) := by
    intro X hbase hbridge
    exact joint_base_bridge_fixed_scalar hBPlus hBMinus hρ hstatBase hCAR
      hI16Plus hI16Minus hA hB hr hC hρ hstatBridge X hbase hbridge
  exact C113.exists_actual_kms_euclidean_unit_gap_of_joint_fixed_scalar hM
    (sectorDiagonal_hermitian hBPlus hBMinus) hC
    (conditionalJumps lPlus lMinus) (fun _ : Unit ↦ bridge A B r)
    hModBase hModBridge hSylBase hSylBridge hscalar

end C113.WeakBridge

namespace C113.WeakBridge
open C113.ConditionalSectors
variable {b : Type*} [Fintype b] [DecidableEq b] [Nonempty b]
local notation "BulkOp" => Matrix b b ℂ
local notation "SpinOp" => Matrix (b ⊕ b) (b ⊕ b) ℂ
theorem exists_completed_bridge_with_conditional_kms_euclidean_unit_gap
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
         sectorDiagonal A B * C113.jumpIntensity (conditionalJumps lPlus lMinus))) :
    ∃ C : SpinOp, C.IsHermitian ∧
      (C * sectorDiagonal A B + sectorDiagonal A B * C =
        (Complex.I / 2) •
          (C113.jumpIntensity (fun _ : Unit ↦ bridge A B r) * sectorDiagonal A B -
           sectorDiagonal A B * C113.jumpIntensity (fun _ : Unit ↦ bridge A B r))) ∧
      ∃ g : ℝ, 0 < g ∧ ∀ v : EuclideanSpace ℂ ((b ⊕ b) × (b ⊕ b)),
        ‖v‖ = 1 →
        star (CFC.sqrt (C113.kmsCoordinateMetric (sectorDiagonal A B)) *ᵥ
          Matrix.vec (1 : SpinOp)) ⬝ᵥ (EuclideanSpace.equiv _ ℂ v) = 0 →
        g ≤ (star (EuclideanSpace.equiv _ ℂ v) ⬝ᵥ
          ((C113.kmsDirichletCoordinate (sectorDiagonal A B)
              (sectorDiagonal BPlus BMinus) (conditionalJumps lPlus lMinus) +
            C113.kmsDirichletCoordinate (sectorDiagonal A B) C
              (fun _ : Unit ↦ bridge A B r)) *ᵥ (EuclideanSpace.equiv _ ℂ v))).re := by
  obtain ⟨C, hC, hSyl, _, _⟩ :=
    exists_completed_bridge_kms_dirichlet_psd_energy_pos hA hB hr
  exact ⟨C, hC, hSyl,
    exists_base_bridge_conditional_kms_euclidean_unit_gap hBPlus hBMinus hA hB hr
      hCAR hI16Plus hI16Minus hModBase hSylBase hC hSyl⟩

end C113.WeakBridge

namespace C113
variable {n : Type*} [Fintype n]
/-- The Euclidean length of a hermitized coordinate is exactly the source
strict-KMS pairing norm, with no dimension or temperature normalization loss. -/
theorem kms_hermitized_euclidean_norm_sq
    {M : Matrix n n ℂ} (hM : M.PosDef) (X : Matrix n n ℂ) :
    open scoped Classical in
    ‖(EuclideanSpace.equiv (n × n) ℂ).symm
      (CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec X)‖ ^ 2 =
      (kmsPairing M X X).re := by
  classical
  let P : Matrix (n × n) (n × n) ℂ := kmsCoordinateMetric M
  let S : Matrix (n × n) (n × n) ℂ := CFC.sqrt P
  let U : (n × n) → ℂ := S *ᵥ Matrix.vec X
  let e := EuclideanSpace.equiv (n × n) ℂ
  let y : EuclideanSpace ℂ (n × n) := e.symm U
  have hP : P.PosDef := kmsCoordinateMetric_posDef hM
  have hS : S.IsHermitian := by
    simpa only [sub_zero] using (CFC.sqrt_nonneg P).isHermitian
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  have hEu : ‖y‖ ^ 2 = (star U ⬝ᵥ U).re := by
    calc
      ‖y‖ ^ 2 = (inner ℂ y y).re := by
        simpa using (norm_sq_eq_re_inner (𝕜 := ℂ) y)
      _ = (star U ⬝ᵥ U).re := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        change (U ⬝ᵥ star U).re = (star U ⬝ᵥ U).re
        congr 1
        simp [dotProduct, mul_comm]
  have hq : star U ⬝ᵥ U =
      star (Matrix.vec X) ⬝ᵥ (P *ᵥ Matrix.vec X) := by
    dsimp [U]
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
    rw [← Matrix.dotProduct_mulVec]
    simp only [hS.eq, hSS]
  exact hEu.trans (congrArg Complex.re (hq.trans (kmsPairing_eq_metric_dot M X X).symm))
end C113

namespace C113
variable {n : Type*} [Fintype n] [DecidableEq n]
/-- Euclidean orthogonality to the hermitized identity is exactly the source
strict-KMS orthogonality to the observable identity. -/
theorem kms_hermitized_identity_orthogonality
    {M : Matrix n n ℂ} (hM : M.PosDef) (X : Matrix n n ℂ) :
    star (CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec (1 : Matrix n n ℂ)) ⬝ᵥ
      (CFC.sqrt (kmsCoordinateMetric M) *ᵥ Matrix.vec X) =
      kmsPairing M (1 : Matrix n n ℂ) X := by
  let P : Matrix (n × n) (n × n) ℂ := kmsCoordinateMetric M
  let S : Matrix (n × n) (n × n) ℂ := CFC.sqrt P
  have hP : P.PosDef := kmsCoordinateMetric_posDef hM
  have hS : S.IsHermitian := by
    simpa only [sub_zero] using (CFC.sqrt_nonneg P).isHermitian
  have hSS : S * S = P := CFC.sqrt_mul_sqrt_self P hP.posSemidef.nonneg
  calc
    star (S *ᵥ Matrix.vec (1 : Matrix n n ℂ)) ⬝ᵥ (S *ᵥ Matrix.vec X) =
        star (Matrix.vec (1 : Matrix n n ℂ)) ⬝ᵥ (P *ᵥ Matrix.vec X) := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      rw [← Matrix.dotProduct_mulVec]
      simp only [hS.eq, hSS]
    _ = kmsPairing M (1 : Matrix n n ℂ) X :=
      (kmsPairing_eq_metric_dot M (1 : Matrix n n ℂ) X).symm
end C113
