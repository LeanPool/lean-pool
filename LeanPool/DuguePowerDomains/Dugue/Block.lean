/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
module
public import LeanPool.DuguePowerDomains.Dugue.Repair
public import LeanPool.DuguePowerDomains.Dugue.Cone

/-! Lean Pool module documentation for Dugué power domains. -/

@[expose] public section

noncomputable section
open MvPowerSeries Set
namespace Dugue

/-- A finite collection of variables, with normalized coefficients forming an
additive-to-multiplicative family over the entire parameter space. -/
structure Block (d : ℕ) (σ : Type) where
  /-- Coefficient series indexed by the parameter space. -/
  a : (Fin d → ℝ) → MvPowerSeries σ ℝ
  zero : a 0 = 1
  add : ∀ q t, a (q+t) = a q * a t
  mass : ∀ q, HasSum (fun k => coeff k (a q)) 1
  pos : ∀ q, 0 < coeff 0 (a q)
  cont : ∀ k, Continuous (fun q => coeff k (a q))
  major : ∀ K : Set (Fin d → ℝ), IsCompact K →
    ∃ G : MvPowerSeries σ ℝ, CoeffNonneg G ∧ EntireCoeffs G ∧
      ∀ q ∈ K, ∀ k, |coeff k (a q)| ≤ coeff k G

variable {d : ℕ} {σ : Type}

/-- Internal component of the Dugué power-domain formalization. -/
def Block.pass (F : Block d σ) := {q | CoeffNonneg (F.a q)}

/-- Internal component of the Dugué power-domain formalization. -/
def FinitePass (U : Set (Fin d → ℝ)) : Prop :=
  ∃ (σ : Type) (_ : Fintype σ) (F : Block d σ), U = F.pass

end Dugue
