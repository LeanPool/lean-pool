/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! # Spectral Pair -/

@[expose] public section
noncomputable section

namespace C182TriadOp

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]

/-- The `c`-eigenspace of the input-side Gram operator `X.adjoint.comp X`. -/
def modeSpace (X : E →L[ℂ] F) (c : ℂ) : Submodule ℂ E :=
  Module.End.eigenspace (X.adjoint.comp X).toLinearMap c

/-- The `c`-eigenspace of the output-side Gram operator `X.comp X.adjoint`. -/
def observationSpace (X : E →L[ℂ] F) (c : ℂ) : Submodule ℂ F :=
  Module.End.eigenspace (X.comp X.adjoint).toLinearMap c

/-- The nonzero eigenvalues of the two Gram operators have literally the
same algebraic eigenspaces up to a linear equivalence. The forward map
is the actual amplitude operator, the inverse its adjoint divided by c.
This preserves geometric multiplicities; no Fredholm theorem is used. -/
def nonzeroFiberEquiv (X : E →L[ℂ] F) {c : ℂ} (hc : c ≠ 0) :
    modeSpace X c ≃ₗ[ℂ] observationSpace X c where
  toFun e := ⟨X e.val, by
    have h : X.adjoint (X e.val) = c • e.val :=
      Module.End.mem_eigenspace_iff.mp e.property
    apply Module.End.mem_eigenspace_iff.mpr
    change X (X.adjoint (X e.val)) = c • X e.val
    rw [h,map_smul]⟩
  invFun f := ⟨c⁻¹ • X.adjoint f.val, by
    have h : X (X.adjoint f.val) = c • f.val :=
      Module.End.mem_eigenspace_iff.mp f.property
    apply Module.End.mem_eigenspace_iff.mpr
    change X.adjoint (X (c⁻¹ • X.adjoint f.val)) = c • (c⁻¹ • X.adjoint f.val)
    calc
      _ = X.adjoint (c⁻¹ • (c • f.val)) := by
        rw [X.map_smul,h]
      _ = X.adjoint f.val := by rw [smul_smul,inv_mul_cancel₀ hc,one_smul]
      _ = _ := by rw [smul_smul,mul_inv_cancel₀ hc,one_smul]⟩
  left_inv e := by
    apply Subtype.ext
    have h : X.adjoint (X e.val) = c • e.val :=
      Module.End.mem_eigenspace_iff.mp e.property
    change c⁻¹ • X.adjoint (X e.val) = e.val
    rw [h,smul_smul,inv_mul_cancel₀ hc,one_smul]
  right_inv f := by
    apply Subtype.ext
    have h : X (X.adjoint f.val) = c • f.val :=
      Module.End.mem_eigenspace_iff.mp f.property
    change X (c⁻¹ • X.adjoint f.val) = f.val
    rw [map_smul,h,smul_smul,inv_mul_cancel₀ hc,one_smul]
  map_add' x y := by
    apply Subtype.ext
    exact X.map_add x.val y.val
  map_smul' a x := by
    apply Subtype.ext
    exact X.map_smul a x.val

end C182TriadOp
