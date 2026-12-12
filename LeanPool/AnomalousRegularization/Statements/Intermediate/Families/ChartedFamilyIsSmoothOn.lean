/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.
module

public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.ChartedFamilySlowFlux
public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.ChartedFamilyIndex
public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.FamilyDomain
public import LeanPool.AnomalousRegularization.Statements.Intermediate.Families.JetSup
public import Mathlib.Analysis.Real.Sqrt

/-! The analytic (independent) envelope of a charted family, uniform over its declared domains.
With `N_{r,q}` the supremum over all pieces and contexts of the essential time supremum over
`dom p c` and all fast phases of `‖D_Y^r D_z^q a♭(t, Y/E, z)‖`, the envelope bounds, for one
positive matrix `b` and one constant `C` fixed before the data,
`√(π_u/π_v) ∑_γ ‖C_γ‖ ∑_{d=2}^{D_γ} ∑_{|I|=d-1} ∑_{r≤Ks} ∑_{q≤Ls} E^r N_{r,q}(a♭_{γ,d,I}) ≤ C
b_{vu}`
(the sum runs over the finitely many reserved orders `(r,q)`; `E^r` converts the dimensional
slow derivative to the normalized one, one factor `E^{-1}` per dimensional slow derivative). The
sum over identities, orders and words precedes the comparison, and each identity enters once. The
fields are required `C^{Ks+Ls}` in `(X,z)` near every point of the domain, so the jets are true
derivatives. -/

@[expose] public noncomputable section

open Homogenization AVRegularity.Sobolev
open scoped ENNReal

namespace AVRegularity

namespace ChartedFamily

variable {ι : Type*} {h : ι → Type*} [∀ i, NormedAddCommGroup (h i)] [∀ i, NormedSpace ℝ (h i)]
  {D : ℕ} {P : Type*} {Ctx : P → Type*}

/-- Every independent field is `C^n` in `(X,z)` near each point of its domain (`X = Y/E`). -/
def IsSmoothOn (F : ChartedFamily ι h D P Ctx) (dom : F.Domain) (E : ℝ) (n : ι → ℕ) : Prop :=
  ∀ p c v u (γ : F.Γ v u) d I, ∀ tY ∈ dom p c, ∀ z : Vec 2,
    ContDiffAt ℝ (n v : ℕ) (fun w : Vec 2 × Vec 2 => F.flux p c v u γ d I tY.1 w.1 w.2)
      (E⁻¹ • tY.2, z)

end ChartedFamily

end AVRegularity
