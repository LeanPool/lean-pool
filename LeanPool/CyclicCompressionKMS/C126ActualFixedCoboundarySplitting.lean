/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.CyclicCompressionKMS.C126FixedAlgebraKrausCommutant
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.Tactic.Abel

/-!
Current supervised status: focused kernel acceptance, before this comment-only
revision's complete cold validation. Actual faithful fixed/coboundary direct sum and constructed
linear fixed representative, with exact faithful trace and finite-dimensional hypotheses.

Original draft wording and failures remain frozen in the case acceptance
evidence. Any remaining historical draft-status comment describes that earlier
development; current exact scope and prerequisites are those stated here.
-/

@[expose] public section

open scoped BigOperators ComplexOrder Kronecker
open Matrix

namespace C126ActualFixedCoboundarySplitting

open C126FaithfulSector C126FixedAlgebraKrausCommutant

variable {n e : Type*}
variable [Fintype n] [Fintype e] [DecidableEq n] [DecidableEq e]

/-- Direct linearity of the actual Stinespring formula. -/
def actualDualLinearMap (W : Matrix (n × e) n ℂ) : Op n →ₗ[ℂ] Op n where
  toFun := dual W
  map_add' := dual_add W
  map_smul' := dual_smul W

omit [DecidableEq n] in
@[simp] theorem actualDualLinearMap_apply
    (W : Matrix (n × e) n ℂ) (X : Op n) :
    actualDualLinearMap W X = dual W X := rfl

omit [DecidableEq n] in
theorem actual_dual_sub (W : Matrix (n × e) n ℂ) (X Y : Op n) :
    dual W (X - Y) = dual W X - dual W Y :=
  (actualDualLinearMap W).map_sub X Y

/-- Adjoint closure and the accepted faithful intertwining give the left
multiplicative-domain law with an arbitrary second observable. -/
theorem actual_dual_left_module
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (A X : Op n) (hA : dual W A = A) :
    dual W (A * X) = A * dual W X := by
  have hstar : lift (e := e) Aᴴ * W = W * Aᴴ :=
    (fixed_iff_intertwining σ hσ W hW hstationary Aᴴ).mp
      (fixed_conjTranspose W A hA)
  have hleft : Wᴴ * lift (e := e) A = A * Wᴴ := by
    have hc := congrArg Matrix.conjTranspose hstar
    simpa only [Matrix.conjTranspose_mul, lift_conjTranspose,
      Matrix.conjTranspose_conjTranspose] using hc
  calc
    dual W (A * X) = Wᴴ * (lift A * lift X) * W := by
      rw [dual, lift_mul]
    _ = (Wᴴ * lift A) * lift X * W := by
      simp only [Matrix.mul_assoc]
    _ = (A * Wᴴ) * lift X * W := by rw [hleft]
    _ = A * dual W X := by simp only [dual, Matrix.mul_assoc]

/-- The actual right module law uses fixed-observable intertwining directly. -/
theorem actual_dual_right_module
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (X A : Op n) (hA : dual W A = A) :
    dual W (X * A) = dual W X * A := by
  have hinter : lift (e := e) A * W = W * A :=
    (fixed_iff_intertwining σ hσ W hW hstationary A).mp hA
  change (Wᴴ * lift (X * A)) * W = ((Wᴴ * lift X) * W) * A
  rw [lift_mul]
  calc
    (Wᴴ * (lift X * lift A)) * W =
        ((Wᴴ * lift X) * lift A) * W :=
      congrArg (fun Q : Matrix n (n × e) ℂ => Q * W)
        (Matrix.mul_assoc Wᴴ (lift X) (lift A)).symm
    _ = (Wᴴ * lift X) * (lift A * W) := Matrix.mul_assoc _ _ _
    _ = (Wᴴ * lift X) * (W * A) :=
      congrArg (fun Q : Matrix (n × e) n ℂ => (Wᴴ * lift X) * Q) hinter
    _ = ((Wᴴ * lift X) * W) * A := (Matrix.mul_assoc _ _ _).symm

/-- The central new step: a fixed actual coboundary has zero faithful weighted
square, hence is zero. No norm, bounded iterate, or Cesaro argument is used. -/
theorem actual_fixed_coboundary_zero
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (X Y : Op n) (hX : dual W X = X) (hXY : X = Y - dual W Y) :
    X = 0 := by
  have hstar : dual W Xᴴ = Xᴴ := fixed_conjTranspose W X hX
  have hmodule : dual W (Xᴴ * Y) = Xᴴ * dual W Y :=
    actual_dual_left_module σ hσ W hW hstationary Xᴴ Y hstar
  apply C126PsdPurificationInterfaces.faithful_weighted_square_zero σ hσ X
  calc
    Matrix.trace (σ * (Xᴴ * X)) =
        Matrix.trace (σ * (Xᴴ * (Y - dual W Y))) :=
      congrArg (fun Q : Op n => Matrix.trace (σ * (Xᴴ * Q))) hXY
    _ = Matrix.trace (σ * (Xᴴ * Y)) -
        Matrix.trace (σ * (Xᴴ * dual W Y)) := by
      rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub]
    _ = Matrix.trace (σ * (Xᴴ * Y)) -
        Matrix.trace (σ * dual W (Xᴴ * Y)) := by rw [hmodule]
    _ = 0 := by rw [hstationary (Xᴴ * Y), sub_self]

/-- The sign convention is I-T. -/
def actualCoboundaryLinearMap (W : Matrix (n × e) n ℂ) : Op n →ₗ[ℂ] Op n :=
  LinearMap.id - actualDualLinearMap W

omit [DecidableEq n] in
@[simp] theorem actualCoboundaryLinearMap_apply
    (W : Matrix (n × e) n ℂ) (X : Op n) :
    actualCoboundaryLinearMap W X = X - dual W X := rfl

/-- The fixed submodule of the actual Heisenberg map, defined as the kernel of its coboundary. -/
def actualFixedSubmodule (W : Matrix (n × e) n ℂ) : Submodule ℂ (Op n) :=
  LinearMap.ker (actualCoboundaryLinearMap W)

/-- The submodule of actual coboundaries, defined as the range of the coboundary map. -/
def actualCoboundarySubmodule (W : Matrix (n × e) n ℂ) : Submodule ℂ (Op n) :=
  LinearMap.range (actualCoboundaryLinearMap W)

omit [DecidableEq n] in
@[simp] theorem mem_actualFixedSubmodule
    (W : Matrix (n × e) n ℂ) (X : Op n) :
    X ∈ actualFixedSubmodule W ↔ dual W X = X := by
  change X - dual W X = 0 ↔ dual W X = X
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm
  · intro h
    exact sub_eq_zero.mpr h.symm

omit [DecidableEq n] in
@[simp] theorem mem_actualCoboundarySubmodule
    (W : Matrix (n × e) n ℂ) (X : Op n) :
    X ∈ actualCoboundarySubmodule W ↔ ∃ Z : Op n, Z - dual W Z = X :=
  Iff.rfl

theorem actual_fixed_coboundary_disjoint
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    Disjoint (actualFixedSubmodule W) (actualCoboundarySubmodule W) := by
  apply Submodule.disjoint_def.mpr
  intro X hX hR
  rcases (mem_actualCoboundarySubmodule W X).mp hR with ⟨Y, hY⟩
  exact actual_fixed_coboundary_zero σ hσ W hW hstationary X Y
    ((mem_actualFixedSubmodule W X).mp hX) hY.symm

/-- Actual fixed space and actual coboundary range are complementary. Rank-
nullity is applied to I-T, with finite dimensionality of the full matrix space. -/
theorem actual_fixed_coboundary_isCompl
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    IsCompl (actualFixedSubmodule W) (actualCoboundarySubmodule W) := by
  have hdim : Module.finrank ℂ (actualFixedSubmodule W) +
      Module.finrank ℂ (actualCoboundarySubmodule W) = Module.finrank ℂ (Op n) := by
    calc
      Module.finrank ℂ (actualFixedSubmodule W) +
          Module.finrank ℂ (actualCoboundarySubmodule W) =
          Module.finrank ℂ (LinearMap.range (actualCoboundaryLinearMap W)) +
          Module.finrank ℂ (LinearMap.ker (actualCoboundaryLinearMap W)) :=
        add_comm _ _
      _ = Module.finrank ℂ (Op n) :=
        LinearMap.finrank_range_add_finrank_ker (actualCoboundaryLinearMap W)
  exact (Submodule.isCompl_iff_disjoint
    (actualFixedSubmodule W) (actualCoboundarySubmodule W) (le_of_eq hdim.symm)).mpr
      (actual_fixed_coboundary_disjoint σ hσ W hW hstationary)

/-- The linear fixed projection is constructed from the proved complement. -/
noncomputable def actualFixedProjection
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) :
    Op n →ₗ[ℂ] Op n :=
  (actualFixedSubmodule W).projection (actualCoboundarySubmodule W)
    (actual_fixed_coboundary_isCompl σ hσ W hW hstationary)

theorem actualFixedProjection_fixed
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    dual W (actualFixedProjection σ hσ W hW hstationary X) =
      actualFixedProjection σ hσ W hW hstationary X := by
  apply (mem_actualFixedSubmodule W _).mp
  exact Submodule.projection_apply_mem
    (actual_fixed_coboundary_isCompl σ hσ W hW hstationary) X

theorem actualFixedProjection_decompose
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    ∃ Z : Op n, X = actualFixedProjection σ hσ W hW hstationary X +
      (Z - dual W Z) := by
  have hR : X - actualFixedProjection σ hσ W hW hstationary X ∈
      actualCoboundarySubmodule W :=
    Submodule.sub_projection_mem
      (actual_fixed_coboundary_isCompl σ hσ W hW hstationary) X
  rcases (mem_actualCoboundarySubmodule W _).mp hR with ⟨Z, hZ⟩
  refine ⟨Z, ?_⟩
  rw [hZ]
  abel

/-- This is exactly the `decompose` field required by the conditional draft. -/
theorem actual_fixed_coboundary_decompose
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    ∃ Y : Op n, dual W Y = Y ∧ ∃ Z : Op n, X = Y + (Z - dual W Z) :=
  ⟨actualFixedProjection σ hσ W hW hstationary X,
    actualFixedProjection_fixed σ hσ W hW hstationary X,
    actualFixedProjection_decompose σ hσ W hW hstationary X⟩

/-- The fixed representative is unique; a coboundary PREIMAGE need not be. -/
theorem actual_fixed_representatives_unique
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (X Y₁ Y₂ Z₁ Z₂ : Op n)
    (hY₁ : dual W Y₁ = Y₁) (hY₂ : dual W Y₂ = Y₂)
    (h₁ : X = Y₁ + (Z₁ - dual W Z₁))
    (h₂ : X = Y₂ + (Z₂ - dual W Z₂)) : Y₁ = Y₂ := by
  have h₁' : Y₁ = X - (Z₁ - dual W Z₁) := by rw [h₁]; abel
  have h₂' : Y₂ = X - (Z₂ - dual W Z₂) := by rw [h₂]; abel
  have hfixed : dual W (Y₁ - Y₂) = Y₁ - Y₂ := by
    rw [actual_dual_sub, hY₁, hY₂]
  have hdiff : Y₁ - Y₂ = (Z₂ - Z₁) - dual W (Z₂ - Z₁) := by
    rw [h₁', h₂', actual_dual_sub]
    abel
  exact sub_eq_zero.mp
    (actual_fixed_coboundary_zero σ hσ W hW hstationary
      (Y₁ - Y₂) (Z₂ - Z₁) hfixed hdiff)

/-- Every matrix has exactly one fixed representative modulo actual
coboundaries. The quantified witness is the fixed matrix, not its preimage Z. -/
theorem actual_fixed_coboundary_existsUnique
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    ∃! Y : Op n, dual W Y = Y ∧ ∃ Z : Op n, X = Y + (Z - dual W Z) := by
  refine ⟨actualFixedProjection σ hσ W hW hstationary X,
    ⟨actualFixedProjection_fixed σ hσ W hW hstationary X,
      actualFixedProjection_decompose σ hσ W hW hstationary X⟩, ?_⟩
  intro Y hY
  rcases hY.2 with ⟨Z, hZ⟩
  rcases actualFixedProjection_decompose σ hσ W hW hstationary X with ⟨Z₀, hZ₀⟩
  exact actual_fixed_representatives_unique σ hσ W hW hstationary
    X Y (actualFixedProjection σ hσ W hW hstationary X) Z Z₀
    hY.1 (actualFixedProjection_fixed σ hσ W hW hstationary X) hZ hZ₀

theorem actualFixedProjection_of_fixed
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z))
    (X : Op n) (hX : dual W X = X) :
    actualFixedProjection σ hσ W hW hstationary X = X := by
  exact Submodule.projection_apply_of_mem_left
    (actual_fixed_coboundary_isCompl σ hσ W hW hstationary)
    ((mem_actualFixedSubmodule W X).mpr hX)

theorem actualFixedProjection_idempotent
    (σ : Op n) (hσ : σ.PosDef)
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (hstationary : ∀ Z : Op n,
      Matrix.trace (σ * dual W Z) = Matrix.trace (σ * Z)) (X : Op n) :
    actualFixedProjection σ hσ W hW hstationary
      (actualFixedProjection σ hσ W hW hstationary X) =
      actualFixedProjection σ hσ W hW hstationary X :=
  actualFixedProjection_of_fixed σ hσ W hW hstationary _
    (actualFixedProjection_fixed σ hσ W hW hstationary X)

end C126ActualFixedCoboundarySplitting

-- Requests for future guarded compilation/audit; none executed in this packet.

-- Complete ordinary owned-result coverage added by root; original requests retained in input/draft.
