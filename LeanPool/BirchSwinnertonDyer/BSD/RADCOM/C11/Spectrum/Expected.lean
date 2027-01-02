/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Spectrum.SVal
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.GVal.Law

/-! # Expected moment condition for spectral values -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C11

open MeasureTheory

variable {I : Type} [Fintype I]

/-- The quaternionic column with all entries equal to 1. -/
def ones : QCol I :=
  QMat.ofMatrix (Matrix.of fun _ _ => 1)

@[simp] theorem ones_apply (i : I) (k : Unit) : ones i k = 1 := rfl

namespace SVal
-- To find Borel instances on SVal through the nested products.

/-- The sum over indices of the grade components of a spectral value. -/
def total (x : SVal I) : GVal := ∑ i, x.2 i

/-- The mass of the integer channel `ε`, evaluated on the all-ones column. -/
def mass (ε : I → ℤ) (x : SVal I) : ℝ :=
  (x.1 (Channel.ofInt ε)).quad ones

theorem continuous_total : Continuous (total (I := I)) := by
  unfold total
  fun_prop

theorem continuous_mass (ε : I → ℤ) : Continuous (mass ε) := by
  have h : Continuous (fun x : SVal I => x.1 (Channel.ofInt ε)) := by
    fun_prop
  have g := HMat.continuous_quad.comp (h.prodMk (continuous_const (y := ones)))
  exact g

@[fun_prop] theorem measurable_total : Measurable (total (I := I)) :=
  continuous_total.measurable

@[fun_prop] theorem measurable_mass (ε : I → ℤ) : Measurable (mass ε) :=
  (continuous_mass ε).measurable

end SVal

namespace Spectrum

/-- For every sign vector `ε`, the law `μ` of total grade and mass satisfies the moment claim with
parameters `β` and `|I| * β⁻¹`. -/
def Expected (β : ℝ) (μ : Measure (SVal I)) : Prop :=
  ∀ ε : I → ℤ, (∀ i, ε i ^ 2 = 1) →
    MomentClaim β (Fintype.card I * β⁻¹) μ SVal.total (SVal.mass ε)

end Spectrum
end OAI.NumberTheory.BSD.RADCOM.C11
