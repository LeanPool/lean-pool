/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import Mathlib.Analysis.Calculus.FDeriv.Bilinear
public import Mathlib.Analysis.Matrix.Normed
public import LeanPool.FixedSunPlanetaryKAM.Matrix.Norms
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith

/-!
# Calculus of matrix-valued maps

Mathlib has a product rule for functions into a normed ring, hence for square matrices, but none
for rectangular matrices. This file derives it from
`ContinuousLinearMap.hasFDerivAt_of_bilinear`, applied to the continuous bilinear maps
`KAM.matMulCLM` (matrix product) and `KAM.matMulVecCLM` (matrix times vector). Matrices carry the
row-sum operator norm of `open scoped Matrix.Norms.Operator`, as in `KAM/Matrix/Norms.lean`.

For maps `A : E → Matrix l m ℂ` and `B : E → Matrix m n ℂ` on a complex normed space `E`:

* `HasFDerivAt.matrix_mul`, `DifferentiableAt.matrix_mul`, `DifferentiableOn.matrix_mul` and
  `fderiv_matrix_mul_apply`:
  `D (A B) v = (D A v) B + A (D B v)`;
* `HasFDerivAt.matrix_mulVec` and `fderiv_matrix_mulVec_apply`:
  `D (A u) v = (D A v) u + A (D u v)`;
* `HasFDerivAt.matrix_transpose` and `fderiv_matrix_transpose_apply`: `D (Aᵀ) v = (D A v)ᵀ`
  (without any differentiability hypothesis);
* `HasFDerivAt.matrix_apply` and `fderiv_matrix_apply`: the entries of `D A v` are the derivatives
  of the entries `y ↦ A y i j`;
* `fderiv_matrix_const_mul_apply` and `fderiv_matrix_mul_const_apply`: the same rules for a
  constant factor.

For instance, the product and transpose rules give
`D (Lᵀ Ω₀ L) v = (D L v)ᵀ Ω₀ L + Lᵀ Ω₀ (D L v)`, the derivative of the Lagrangian matrix of
Part 2.

The section "Instances for matrix-valued derivatives" installs `SecondCountableTopology` and
`IsNormableSpace` (global) and `Norm (E →L[ℂ] Matrix l m ℂ)` (scoped to `Matrix.Norms.Operator`),
so that derivative norms of matrix-valued maps can be written (without it they do not synthesize)
and the generic Part 1 results apply to them with the row-sum norm.
-/

@[expose] public noncomputable section

open Matrix
open scoped Matrix.Norms.Operator

namespace KAM

/-! ### The bilinear and linear maps -/

section Maps

variable {l m n : Type*} [Fintype l] [Fintype m] [Fintype n]

/-- Matrix multiplication as a continuous bilinear map, for the row-sum operator norm. -/
def matMulCLM : Matrix l m ℂ →L[ℂ] Matrix m n ℂ →L[ℂ] Matrix l n ℂ :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun A B => A * B) Matrix.add_mul (fun c A B => Matrix.smul_mul c A B)
      Matrix.mul_add (fun c A B => Matrix.mul_smul A c B))
    1 fun A B => by simpa using Matrix.linfty_opNorm_mul A B

@[simp] theorem matMulCLM_apply (A : Matrix l m ℂ) (B : Matrix m n ℂ) :
    matMulCLM A B = A * B := rfl

/-- Matrix-vector multiplication as a continuous bilinear map, for the row-sum operator norm on
matrices and the max norm on vectors. -/
def matMulVecCLM : Matrix l m ℂ →L[ℂ] (m → ℂ) →L[ℂ] (l → ℂ) :=
  LinearMap.mkContinuous₂
    (LinearMap.mk₂ ℂ (fun A v => A *ᵥ v) Matrix.add_mulVec (fun c A v => Matrix.smul_mulVec c A v)
      Matrix.mulVec_add (fun c A v => Matrix.mulVec_smul A c v))
    1 fun A v => by simpa using Matrix.linfty_opNorm_mulVec A v

@[simp] theorem matMulVecCLM_apply (A : Matrix l m ℂ) (v : m → ℂ) :
    matMulVecCLM A v = A *ᵥ v := rfl

/-- The entry `(i, j)` as a continuous linear functional. -/
def matEntryCLM (i : l) (j : m) : Matrix l m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous (Matrix.entryLinearMap ℂ ℂ i j) 1 fun A => by
    simpa using norm_entry_le A i j

/-- Right multiplication by a fixed matrix as a continuous linear map. -/
def matMulRightCLM (B : Matrix m n ℂ) : Matrix l m ℂ →L[ℂ] Matrix l n ℂ :=
  LinearMap.mkContinuous
    { toFun := fun A => A * B
      map_add' := fun A A' => Matrix.add_mul A A' B
      map_smul' := fun c A => Matrix.smul_mul c A B } ‖B‖ fun A => by
    simpa [mul_comm] using Matrix.linfty_opNorm_mul A B

@[simp] theorem matMulRightCLM_apply (B : Matrix m n ℂ) (A : Matrix l m ℂ) :
    matMulRightCLM B A = A * B := rfl

/-- Matrix-vector multiplication by a fixed vector as a continuous linear map in the matrix. -/
def matMulVecRightCLM (v : m → ℂ) : Matrix l m ℂ →L[ℂ] (l → ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun A => A *ᵥ v
      map_add' := fun A A' => Matrix.add_mulVec A A' v
      map_smul' := fun c A => Matrix.smul_mulVec c A v } ‖v‖ fun A => by
    simpa [mul_comm] using Matrix.linfty_opNorm_mulVec A v

@[simp] theorem matMulVecRightCLM_apply (v : m → ℂ) (A : Matrix l m ℂ) :
    matMulVecRightCLM v A = A *ᵥ v := rfl

@[simp] theorem matEntryCLM_apply (i : l) (j : m) (A : Matrix l m ℂ) :
    matEntryCLM i j A = A i j := rfl

/-- Transposition as a continuous linear equivalence of matrix spaces. -/
def matTransposeCLE : Matrix l m ℂ ≃L[ℂ] Matrix m l ℂ :=
  (Matrix.transposeLinearEquiv l m ℂ ℂ).toContinuousLinearEquiv

@[simp] theorem matTransposeCLE_apply (A : Matrix l m ℂ) : matTransposeCLE A = Aᵀ := rfl

/-- Transposition as a continuous linear map of matrix spaces. -/
def matTransposeCLM : Matrix l m ℂ →L[ℂ] Matrix m l ℂ := matTransposeCLE.toContinuousLinearMap

@[simp] theorem matTransposeCLM_apply (A : Matrix l m ℂ) : matTransposeCLM A = Aᵀ := rfl

end Maps


/-! ### Instances for matrix-valued derivatives

In this Mathlib, `fderiv` and `E →L[ℂ] F` only see the default (product) topology on
`Matrix l m ℂ`, while the instances of `open scoped Matrix.Norms.Operator` come with a norm-derived
topology that is equal but not reducibly so. As a result `IsNormableSpace`,
`SecondCountableTopology` and `Norm (E →L[ℂ] Matrix l m ℂ)` do not synthesize, so a statement such
as `‖fderiv ℂ u θ‖ ≤ B` for matrix-valued `u` does not elaborate. The three instances below repair
this. The first two are global (they only describe the topology). The norm is, by definition, the
operator norm of the derivative for the row-sum norm (`Matrix.linftyOpSeminormedAddCommGroup`) on
the matrices, the one of `KAM/Matrix/Norms.lean`; it is a scoped instance of
`Matrix.Norms.Operator`, so `open scoped Matrix.Norms.Operator` activates it and no other matrix
norm scope sees it. Hence `KAM.cauchy_strip`, `KAM.increments`, `KAM.taylor_iteratedFDeriv` and
the other generic results of Part 1 apply to matrix-valued maps with the row-sum norm, and their
conclusions can be stated with `‖fderiv ℂ u θ‖`. A second derivative of a matrix-valued map is
measured as `‖iteratedFDeriv ℂ 2 F x‖` (this elaborates), as in `KAM.taylor_iteratedFDeriv`; the
norm of `fderiv ℂ (fderiv ℂ F) x` has no instance. -/

section Instances

variable {l m : Type*}

/-- The space of matrices is second countable (for the default product topology). -/
instance instSecondCountableTopologyMatrix [Finite l] [Finite m] :
    SecondCountableTopology (Matrix l m ℂ) :=
  inferInstanceAs (SecondCountableTopology (l → m → ℂ))

/-- The topology of the matrix space is normable (it is the one of the row-sum norm). -/
instance instIsNormableSpaceMatrix [Finite l] [Finite m] : IsNormableSpace ℂ (Matrix l m ℂ) :=
  inferInstanceAs (IsNormableSpace ℂ (l → m → ℂ))

/-- The operator norm of a continuous linear map `E →L[ℂ] Matrix l m ℂ` (such as a derivative of
a matrix-valued map), for the row-sum norm on matrices.

This is a plain `def`, not a global instance: it is registered as an instance only inside the scope
`Matrix.Norms.Operator` (the `attribute [scoped instance]` at the end of this file), so that it is
active exactly when the row-sum norm on matrices is, and never under another matrix-norm scope
(for instance `Matrix.Norms.Elementwise`, whose operator norm of a derivative is different). -/
@[instance_reducible] def instNormContinuousLinearMapMatrix [Fintype l] [Fintype m] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] : Norm (E →L[ℂ] Matrix l m ℂ) :=
  letI : SeminormedAddCommGroup (Matrix l m ℂ) := Matrix.linftyOpSeminormedAddCommGroup
  letI : NormedSpace ℂ (Matrix l m ℂ) := Matrix.linftyOpNormedSpace
  ContinuousLinearMap.hasOpNorm

end Instances

/-! ### Product, matrix-vector product, transpose and entries -/

section Rules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {l m n : Type*} [Fintype l]
  [Fintype m] [Fintype n] {x : E}

/-- Product rule for rectangular matrix-valued maps: the derivative of `y ↦ A y * B y` is
`v ↦ (D A v) B + A (D B v)`. -/
theorem _root_.HasFDerivAt.matrix_mul {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ}
    {A' : E →L[ℂ] Matrix l m ℂ} {B' : E →L[ℂ] Matrix m n ℂ} (hA : HasFDerivAt A A' x)
    (hB : HasFDerivAt B B' x) :
    HasFDerivAt (fun y => A y * B y)
      ((matMulCLM (A x)).comp B' + (matMulRightCLM (B x)).comp A') x := by
  refine (matMulCLM.hasFDerivAt_of_bilinear hA hB).congr_fderiv ?_
  ext v : 1
  rfl

omit [Fintype l] [Fintype n] in
theorem _root_.DifferentiableWithinAt.matrix_mul
    [Finite l] [Finite n] {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ}
    {s : Set E} (hA : DifferentiableWithinAt ℂ A s x) (hB : DifferentiableWithinAt ℂ B s x) :
    DifferentiableWithinAt ℂ (fun y => A y * B y) s x := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  exact (matMulCLM.hasFDerivWithinAt_of_bilinear hA.hasFDerivWithinAt hB.hasFDerivWithinAt
    ).differentiableWithinAt

omit [Fintype l] [Fintype n] in
theorem _root_.DifferentiableAt.matrix_mul
    [Finite l] [Finite n] {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ}
    (hA : DifferentiableAt ℂ A x) (hB : DifferentiableAt ℂ B x) :
    DifferentiableAt ℂ (fun y => A y * B y) x := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  exact (hA.hasFDerivAt.matrix_mul hB.hasFDerivAt).differentiableAt

omit [Fintype l] [Fintype n] in
theorem _root_.DifferentiableOn.matrix_mul
    [Finite l] [Finite n] {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ}
    {s : Set E} (hA : DifferentiableOn ℂ A s) (hB : DifferentiableOn ℂ B s) :
    DifferentiableOn ℂ (fun y => A y * B y) s := by
  exact fun y hy => (hA y hy).matrix_mul (hB y hy)

omit [Fintype l] [Fintype n] in
/-- The derivative of a product of matrices, applied to a direction `v`:
`D (A B) v = (D A v) B + A (D B v)`. -/
theorem fderiv_matrix_mul_apply [Finite l] [Finite n] {A : E → Matrix l m ℂ} {B : E → Matrix m n ℂ}
    (hA : DifferentiableAt ℂ A x) (hB : DifferentiableAt ℂ B x) (v : E) :
    fderiv ℂ (fun y => A y * B y) x v = fderiv ℂ A x v * B x + A x * fderiv ℂ B x v := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  rw [(hA.hasFDerivAt.matrix_mul hB.hasFDerivAt).fderiv]
  simp [add_comm]

omit [Fintype l] [Fintype n] in
/-- Left multiplication by a constant matrix: `D (C B) v = C (D B v)`. -/
theorem fderiv_matrix_const_mul_apply
    [Finite l] [Finite n] (C : Matrix l m ℂ) {B : E → Matrix m n ℂ}
    (hB : DifferentiableAt ℂ B x) (v : E) :
    fderiv ℂ (fun y => C * B y) x v = C * fderiv ℂ B x v := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  rw [fderiv_matrix_mul_apply (differentiableAt_const C) hB]
  simp

omit [Fintype l] [Fintype n] in
/-- Right multiplication by a constant matrix: `D (A C) v = (D A v) C`. -/
theorem fderiv_matrix_mul_const_apply
    [Finite l] [Finite n] {A : E → Matrix l m ℂ} (hA : DifferentiableAt ℂ A x)
    (C : Matrix m n ℂ) (v : E) :
    fderiv ℂ (fun y => A y * C) x v = fderiv ℂ A x v * C := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype n := Fintype.ofFinite n
  rw [fderiv_matrix_mul_apply hA (differentiableAt_const C)]
  simp

/-- Product rule for a matrix-valued map times a vector-valued map: the derivative of
`y ↦ A y *ᵥ u y` is `v ↦ (D A v) *ᵥ u + A *ᵥ (D u v)`. -/
theorem _root_.HasFDerivAt.matrix_mulVec {A : E → Matrix l m ℂ} {u : E → m → ℂ}
    {A' : E →L[ℂ] Matrix l m ℂ} {u' : E →L[ℂ] m → ℂ} (hA : HasFDerivAt A A' x)
    (hu : HasFDerivAt u u' x) :
    HasFDerivAt (fun y => A y *ᵥ u y)
      ((matMulVecCLM (A x)).comp u' + (matMulVecRightCLM (u x)).comp A') x := by
  refine (matMulVecCLM.hasFDerivAt_of_bilinear hA hu).congr_fderiv ?_
  ext v : 1
  rfl

omit [Fintype l] in
theorem _root_.DifferentiableWithinAt.matrix_mulVec
    [Finite l] {A : E → Matrix l m ℂ} {u : E → m → ℂ}
    {s : Set E} (hA : DifferentiableWithinAt ℂ A s x) (hu : DifferentiableWithinAt ℂ u s x) :
    DifferentiableWithinAt ℂ (fun y => A y *ᵥ u y) s x := by
  let _ : Fintype l := Fintype.ofFinite l
  exact (matMulVecCLM.hasFDerivWithinAt_of_bilinear hA.hasFDerivWithinAt hu.hasFDerivWithinAt
    ).differentiableWithinAt

omit [Fintype l] in
theorem _root_.DifferentiableAt.matrix_mulVec [Finite l] {A : E → Matrix l m ℂ} {u : E → m → ℂ}
    (hA : DifferentiableAt ℂ A x) (hu : DifferentiableAt ℂ u x) :
    DifferentiableAt ℂ (fun y => A y *ᵥ u y) x := by
  let _ : Fintype l := Fintype.ofFinite l
  exact (hA.hasFDerivAt.matrix_mulVec hu.hasFDerivAt).differentiableAt

omit [Fintype l] in
theorem _root_.DifferentiableOn.matrix_mulVec [Finite l] {A : E → Matrix l m ℂ} {u : E → m → ℂ}
    {s : Set E} (hA : DifferentiableOn ℂ A s) (hu : DifferentiableOn ℂ u s) :
    DifferentiableOn ℂ (fun y => A y *ᵥ u y) s := by
  exact fun y hy => (hA y hy).matrix_mulVec (hu y hy)

omit [Fintype l] in
/-- The derivative of a matrix times a vector, applied to a direction `v`:
`D (A u) v = (D A v) u + A (D u v)`. -/
theorem fderiv_matrix_mulVec_apply [Finite l] {A : E → Matrix l m ℂ} {u : E → m → ℂ}
    (hA : DifferentiableAt ℂ A x) (hu : DifferentiableAt ℂ u x) (v : E) :
    fderiv ℂ (fun y => A y *ᵥ u y) x v = fderiv ℂ A x v *ᵥ u x + A x *ᵥ fderiv ℂ u x v := by
  let _ : Fintype l := Fintype.ofFinite l
  rw [(hA.hasFDerivAt.matrix_mulVec hu.hasFDerivAt).fderiv]
  simp [add_comm]

/-- The transpose of a differentiable matrix-valued map is differentiable, with derivative
`v ↦ (D A v)ᵀ`. -/
theorem _root_.HasFDerivAt.matrix_transpose {A : E → Matrix l m ℂ} {A' : E →L[ℂ] Matrix l m ℂ}
    (hA : HasFDerivAt A A' x) :
    HasFDerivAt (fun y => (A y)ᵀ) ((matTransposeCLM (l := l) (m := m)).comp A') x :=
  (matTransposeCLM (l := l) (m := m)).hasFDerivAt.comp x hA

omit [Fintype l] [Fintype m] in
theorem _root_.DifferentiableWithinAt.matrix_transpose
    [Finite l] [Finite m] {A : E → Matrix l m ℂ} {s : Set E}
    (hA : DifferentiableWithinAt ℂ A s x) : DifferentiableWithinAt ℂ (fun y => (A y)ᵀ) s x := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype m := Fintype.ofFinite m
  exact (matTransposeCLM (l := l) (m := m)).differentiableAt.comp_differentiableWithinAt x hA

omit [Fintype l] [Fintype m] in
theorem _root_.DifferentiableAt.matrix_transpose [Finite l] [Finite m] {A : E → Matrix l m ℂ}
    (hA : DifferentiableAt ℂ A x) : DifferentiableAt ℂ (fun y => (A y)ᵀ) x := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype m := Fintype.ofFinite m
  exact hA.hasFDerivAt.matrix_transpose.differentiableAt

omit [Fintype l] [Fintype m] in
theorem _root_.DifferentiableOn.matrix_transpose
    [Finite l] [Finite m] {A : E → Matrix l m ℂ} {s : Set E}
    (hA : DifferentiableOn ℂ A s) : DifferentiableOn ℂ (fun y => (A y)ᵀ) s := by
  exact fun y hy => (hA y hy).matrix_transpose

omit [Fintype l] [Fintype m] in
/-- `D (Aᵀ) v = (D A v)ᵀ`; no differentiability hypothesis is needed, because transposition is
a continuous linear equivalence. -/
theorem fderiv_matrix_transpose_apply [Finite l] [Finite m] (A : E → Matrix l m ℂ) (x v : E) :
    fderiv ℂ (fun y => (A y)ᵀ) x v = (fderiv ℂ A x v)ᵀ := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype m := Fintype.ofFinite m
  by_cases hA : DifferentiableAt ℂ A x
  · rw [hA.hasFDerivAt.matrix_transpose.fderiv]
    rfl
  · have hAt : ¬ DifferentiableAt ℂ (fun y => (A y)ᵀ) x := fun h => hA (by
      simpa using h.matrix_transpose)
    rw [fderiv_zero_of_not_differentiableAt hA, fderiv_zero_of_not_differentiableAt hAt]
    simp

/-- The `(i, j)` entry of a differentiable matrix-valued map is differentiable, with derivative
`v ↦ (D A v) i j`. -/
theorem _root_.HasFDerivAt.matrix_apply {A : E → Matrix l m ℂ} {A' : E →L[ℂ] Matrix l m ℂ}
    (hA : HasFDerivAt A A' x) (i : l) (j : m) :
    HasFDerivAt (fun y => A y i j) ((matEntryCLM i j).comp A') x :=
  (matEntryCLM i j).hasFDerivAt.comp x hA

omit [Fintype l] [Fintype m] in
theorem _root_.DifferentiableAt.matrix_apply [Finite l] [Finite m] {A : E → Matrix l m ℂ}
    (hA : DifferentiableAt ℂ A x) (i : l) (j : m) :
    DifferentiableAt ℂ (fun y => A y i j) x := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype m := Fintype.ofFinite m
  exact (hA.hasFDerivAt.matrix_apply i j).differentiableAt

omit [Fintype l] [Fintype m] in
/-- The entries of the derivative are the derivatives of the entries:
`(D A v) i j = D (y ↦ A y i j) v`. -/
theorem fderiv_matrix_apply
    [Finite l] [Finite m] {A : E → Matrix l m ℂ} (hA : DifferentiableAt ℂ A x) (i : l) (j : m)
    (v : E) : fderiv ℂ (fun y => A y i j) x v = fderiv ℂ A x v i j := by
  let _ : Fintype l := Fintype.ofFinite l
  let _ : Fintype m := Fintype.ofFinite m
  rw [(hA.hasFDerivAt.matrix_apply i j).fderiv]
  rfl

end Rules

end KAM

/-! The row-sum derivative norm is active exactly under `open scoped Matrix.Norms.Operator`. -/

namespace Matrix.Norms.Operator

attribute [scoped instance] KAM.instNormContinuousLinearMapMatrix

end Matrix.Norms.Operator

end
