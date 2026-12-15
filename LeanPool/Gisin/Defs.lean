/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/

/- Lean Pool updated the module documentation. -/
module

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Analysis.Complex.Basic

/-!
# Definitions: observables, correlations, the CHSH expression and product states

Two finite-dimensional systems, with orthonormal bases indexed by finite types `m` and `n`. A
vector of the joint system is a function `ψ : m × n → ℂ`, its coefficients in the product basis.
-/

@[expose] public section

open Matrix

namespace Gisin

variable {m n : Type*}

/-- The coefficient matrix of a vector of the joint system. -/
def coeff (ψ : m × n → ℂ) : Matrix m n ℂ := Matrix.of fun i j => ψ (i, j)

@[simp] lemma coeff_apply (ψ : m × n → ℂ) (i : m) (j : n) : coeff ψ i j = ψ (i, j) := rfl

variable [Fintype m] [Fintype n]

/-- A `±1`-valued observable: a Hermitian involution. These are the operators `2P - 1` for an
orthogonal projection `P`, i.e. two-outcome projective measurements with outcomes `±1`. -/
def IsObservable [DecidableEq m] (A : Matrix m m ℂ) : Prop :=
  A.IsHermitian ∧ A * A = 1

/-- The correlation `⟨ψ, (A ⊗ B) ψ⟩` of an observable `A` of the first system and an observable `B`
of the second. -/
noncomputable def corr (ψ : m × n → ℂ) (A : Matrix m m ℂ) (B : Matrix n n ℂ) : ℂ :=
  star ψ ⬝ᵥ (Matrix.kronecker A B *ᵥ ψ)

/-- The CHSH expression `⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ - ⟨A₁B₁⟩` (Brunner et al., *Rev. Mod. Phys.*
86, 419 (2014), eq. (4)), as a real number. -/
noncomputable def chsh (ψ : m × n → ℂ) (A₀ A₁ : Matrix m m ℂ) (B₀ B₁ : Matrix n n ℂ) : ℝ :=
  (corr ψ A₀ B₀ + corr ψ A₀ B₁ + corr ψ A₁ B₀ - corr ψ A₁ B₁).re

/-- `ψ` is a product vector `a ⊗ b`. -/
def IsProduct (ψ : m × n → ℂ) : Prop :=
  ∃ (a : m → ℂ) (b : n → ℂ), ∀ i j, ψ (i, j) = a i * b j

end Gisin
