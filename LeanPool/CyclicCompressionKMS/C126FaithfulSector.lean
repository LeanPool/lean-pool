/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# C126: faithful stationarity and sector intertwining

A faithful stationary state supplies an invertible square factor for the
Stinespring defect argument. The resulting intertwining also shows that the
restricted dual fixed space is closed under matrix multiplication.
-/

@[expose] public section

open scoped ComplexOrder Kronecker
open Matrix

namespace C126FaithfulSector

variable {n m e k : Type*}

/-- Complex square matrices on an index type. -/
abbrev Op (n : Type*) := Matrix n n ℂ

/-- The condition that a matrix is Hermitian and idempotent. -/
def OrthogonalProjection [Fintype n] (p : Op n) : Prop :=
  pᴴ = p ∧ p * p = p

/-- The condition that the adjoint times the matrix is the identity on its domain. -/
def Isometry [Fintype m] [DecidableEq n] (W : Matrix m n ℂ) : Prop :=
  Wᴴ * W = 1

/-- A positive semidefinite matrix of trace one. -/
def Density [Fintype n] (σ : Op n) : Prop :=
  σ.PosSemidef ∧ Matrix.trace σ = 1

/-- A positive definite matrix of trace one. -/
def FaithfulDensity [Fintype n] (σ : Op n) : Prop :=
  σ.PosDef ∧ Matrix.trace σ = 1

/-- The Schrödinger action associated with a finite Kraus family. -/
def kraus [Fintype n] [Fintype k] (K : k → Op n) (X : Op n) : Op n :=
  ∑ a, K a * X * (K a)ᴴ

/-- The Heisenberg action associated with a finite Kraus family. -/
def dualKraus [Fintype n] [Fintype k] (K : k → Op n) (X : Op n) : Op n :=
  ∑ a, (K a)ᴴ * X * K a

/-- The Kraus completeness condition for trace preservation. -/
def tracePreserving [Fintype n] [Fintype k] [DecidableEq n]
    (K : k → Op n) : Prop := ∑ a, (K a)ᴴ * K a = 1

/-- The extension of an observable by the identity on the environment. -/
def lift [DecidableEq e] (X : Op n) : Op (n × e) :=
  X ⊗ₖ (1 : Op e)

/-- The pullback of a lifted observable through the dilation matrix. -/
def dual [Fintype n] [Fintype e] [DecidableEq e]
    (W : Matrix (n × e) n ℂ) (X : Op n) : Op n :=
  Wᴴ * lift X * W

section SquareArgument

variable [Fintype n] [Fintype m] [DecidableEq n]

/-- A faithful positive density has an invertible square factor. This lemma
uses that explicit factor and proves the faithfulness implication without any
fixed-algebra or sector premise. Trace normalization is unnecessary here. -/
theorem weighted_square_zero (R S : Op n) (hRS : R * S = 1)
    (D : Matrix m n ℂ)
    (hz : Matrix.trace ((R * Rᴴ) * (Dᴴ * D)) = 0) : D = 0 := by
  have hs : Matrix.trace ((D * R)ᴴ * (D * R)) = 0 := by
    calc
      Matrix.trace ((D * R)ᴴ * (D * R)) =
          Matrix.trace ((Rᴴ * (Dᴴ * D)) * R) := by
            simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Matrix.trace (R * (Rᴴ * (Dᴴ * D))) :=
        Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((R * Rᴴ) * (Dᴴ * D)) := by
        rw [Matrix.mul_assoc]
      _ = 0 := hz
  have hDR : D * R = 0 := Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp hs
  calc
    D = D * (R * S) := by rw [hRS, Matrix.mul_one]
    _ = (D * R) * S := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hDR, Matrix.zero_mul]

/-- Faithful stationarity at X†X forces the Stinespring defect to vanish.
Here A is the represented observable L(X); the scalar hypothesis is exactly
stationarity applied to L(X†X)=A†A, not a sector-preservation assumption. -/
theorem faithful_stationary_intertwining
    (W : Matrix m n ℂ) (hW : Isometry W)
    (R S : Op n) (hRS : R * S = 1)
    (A : Op m) (X : Op n)
    (hfixed : Wᴴ * A * W = X)
    (hstationary :
      Matrix.trace ((R * Rᴴ) * (Wᴴ * (Aᴴ * A) * W)) =
      Matrix.trace ((R * Rᴴ) * (Xᴴ * X))) :
    A * W = W * X := by
  have hW' : Wᴴ * W = 1 := hW
  have hfixedStar : Wᴴ * Aᴴ * W = Xᴴ := by
    have h := congrArg Matrix.conjTranspose hfixed
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc] using h
  have hAA : (A * W)ᴴ * (A * W) = Wᴴ * (Aᴴ * A) * W := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hAX : (A * W)ᴴ * (W * X) = Xᴴ * X := by
    calc
      (A * W)ᴴ * (W * X) = (Wᴴ * Aᴴ * W) * X := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Xᴴ * X := by rw [hfixedStar]
  have hXA : (W * X)ᴴ * (A * W) = Xᴴ * X := by
    calc
      (W * X)ᴴ * (A * W) = Xᴴ * (Wᴴ * A * W) := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Xᴴ * X := by rw [hfixed]
  have hXX : (W * X)ᴴ * (W * X) = Xᴴ * X := by
    calc
      (W * X)ᴴ * (W * X) = Xᴴ * (Wᴴ * W) * X := by
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = Xᴴ * X := by rw [hW', Matrix.mul_one]
  have hdefect : (A * W - W * X)ᴴ * (A * W - W * X) =
      Wᴴ * (Aᴴ * A) * W - Xᴴ * X := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hAA, hAX, hXA, hXX]
    simp only [sub_self, sub_zero]
  apply sub_eq_zero.mp
  apply weighted_square_zero R S hRS
  rw [hdefect, Matrix.mul_sub, Matrix.trace_sub, hstationary, sub_self]

/-- Fixed orthogonal projections intertwine with an isometry. Faithfulness
and centrality are unnecessary for this local step. -/
theorem fixed_projection_intertwining
    (W : Matrix m n ℂ) (hW : Isometry W)
    (a : Op m) (p : Op n)
    (ha : OrthogonalProjection a) (hp : OrthogonalProjection p)
    (hfixed : Wᴴ * a * W = p) : a * W = W * p := by
  have hW' : Wᴴ * W = 1 := hW
  have hAA : (a * W)ᴴ * (a * W) = p := by
    calc
      (a * W)ᴴ * (a * W) = Wᴴ * (a * a) * W := by
        simp only [Matrix.conjTranspose_mul, ha.1, Matrix.mul_assoc]
      _ = p := by rw [ha.2, hfixed]
  have hAP : (a * W)ᴴ * (W * p) = p := by
    calc
      (a * W)ᴴ * (W * p) = (Wᴴ * a * W) * p := by
        simp only [Matrix.conjTranspose_mul, ha.1, Matrix.mul_assoc]
      _ = p := by rw [hfixed, hp.2]
  have hPA : (W * p)ᴴ * (a * W) = p := by
    calc
      (W * p)ᴴ * (a * W) = p * (Wᴴ * a * W) := by
        simp only [Matrix.conjTranspose_mul, hp.1, Matrix.mul_assoc]
      _ = p := by rw [hfixed, hp.2]
  have hPP : (W * p)ᴴ * (W * p) = p := by
    calc
      (W * p)ᴴ * (W * p) = p * (Wᴴ * W) * p := by
        simp only [Matrix.conjTranspose_mul, hp.1, Matrix.mul_assoc]
      _ = p := by rw [hW', Matrix.mul_one, hp.2]
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    hAA, hAP, hPA, hPP]
  simp only [sub_self]

/-- This is the physical full-input-space identity. The fixedness premise is
compressed to P; no full-input fixedness or action on transient inputs is
asserted. The output projection a will be Pa⊗I in the application. -/
theorem recurrent_sector_intertwining
    (W : Matrix m n ℂ) (hW : Isometry W)
    (P p : Op n) (a : Op m)
    (hP : OrthogonalProjection P) (hp : OrthogonalProjection p)
    (ha : OrthogonalProjection a) (hPp : P * p = p)
    (hfixed : (W * P)ᴴ * a * (W * P) = p) :
    a * W * P = W * p := by
  have hW' : Wᴴ * W = 1 := hW
  have hAA : (a * (W * P))ᴴ * (a * (W * P)) = p := by
    calc
      (a * (W * P))ᴴ * (a * (W * P)) =
          (W * P)ᴴ * (a * a) * (W * P) := by
            simp only [Matrix.conjTranspose_mul, ha.1, Matrix.mul_assoc]
      _ = p := by rw [ha.2, hfixed]
  have hAP : (a * (W * P))ᴴ * (W * p) = p := by
    calc
      (a * (W * P))ᴴ * (W * p) =
          ((W * P)ᴴ * a * (W * P)) * p := by
            simp only [Matrix.conjTranspose_mul, ha.1, hP.1,
              Matrix.mul_assoc, hPp]
      _ = p := by rw [hfixed, hp.2]
  have hPA : (W * p)ᴴ * (a * (W * P)) = p := by
    have h := congrArg Matrix.conjTranspose hAP
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hp.1] using h
  have hPP : (W * p)ᴴ * (W * p) = p := by
    calc
      (W * p)ᴴ * (W * p) = p * (Wᴴ * W) * p := by
        simp only [Matrix.conjTranspose_mul, hp.1, Matrix.mul_assoc]
      _ = p := by rw [hW', Matrix.mul_one, hp.2]
  have hz : a * (W * P) - W * p = 0 := by
    apply Matrix.conjTranspose_mul_self_eq_zero.mp
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      hAA, hAP, hPA, hPP]
    simp only [sub_self]
  simpa only [Matrix.mul_assoc] using sub_eq_zero.mp hz

end SquareArgument

section FixedAlgebra

variable [Fintype n] [Fintype e] [DecidableEq n] [DecidableEq e]

omit [DecidableEq n] in
theorem lift_mul (X Y : Op n) : lift (e := e) (X * Y) = lift X * lift Y := by
  unfold lift
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [Fintype n] [Fintype e] [DecidableEq n] in
theorem lift_conjTranspose (X : Op n) : (lift (e := e) X)ᴴ = lift Xᴴ := by
  simp only [lift, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

omit [DecidableEq n] in
theorem lift_projection (p : Op n) (hp : OrthogonalProjection p) :
    OrthogonalProjection (lift (e := e) p) := by
  constructor
  · rw [lift_conjTranspose, hp.1]
  · rw [← lift_mul, hp.2]

/-- The stationarity and invertible square-factor premises are explicit.
In the application W is the restricted source-induced Stinespring isometry,
and R R† is a faithful stationary density on the recurrent space. -/
theorem fixed_observable_intertwining
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (R S : Op n) (hRS : R * S = 1)
    (hstationary : ∀ Z : Op n,
      Matrix.trace ((R * Rᴴ) * dual W Z) = Matrix.trace ((R * Rᴴ) * Z))
    (X : Op n) (hfixed : dual W X = X) :
    lift X * W = W * X := by
  apply faithful_stationary_intertwining W hW R S hRS (lift X) X hfixed
  have h := hstationary (Xᴴ * X)
  simpa only [dual, lift_mul, ← lift_conjTranspose] using h

/-- Closure of the restricted dual fixed space under ordinary multiplication,
derived from faithful stationarity rather than stipulated as fixed-algebra
infrastructure. Adjoint closure follows directly from the formula for dual. -/
theorem fixed_product
    (W : Matrix (n × e) n ℂ) (hW : Isometry W)
    (R S : Op n) (hRS : R * S = 1)
    (hstationary : ∀ Z : Op n,
      Matrix.trace ((R * Rᴴ) * dual W Z) = Matrix.trace ((R * Rᴴ) * Z))
    (X Y : Op n) (hX : dual W X = X) (hY : dual W Y = Y) :
    dual W (X * Y) = X * Y := by
  have hY' := fixed_observable_intertwining W hW R S hRS hstationary Y hY
  calc
    dual W (X * Y) = Wᴴ * lift (e := e) X * (lift (e := e) Y * W) := by
      simp only [dual, lift_mul, Matrix.mul_assoc]
    _ = Wᴴ * lift (e := e) X * (W * Y) :=
      congrArg (fun Z : Matrix (n × e) n ℂ => Wᴴ * lift (e := e) X * Z) hY'
    _ = (Wᴴ * lift (e := e) X * W) * Y := by
      exact (Matrix.mul_assoc (Wᴴ * lift (e := e) X) W Y).symm
    _ = X * Y := by rw [show Wᴴ * lift (e := e) X * W = X from hX]

end FixedAlgebra

end C126FaithfulSector

-- Exact owned-theorem ordinary axiom audits.
