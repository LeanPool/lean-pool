/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.ST.QGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Full phase groups
-/

@[expose] public noncomputable section

open scoped Quaternion
open MeasureTheory

namespace OAI.NumberTheory.BSD.RADCOM.QGroup

open scoped RealInnerProductSpace

/-- A phase group with full quaternionic span in the strong finite-sums sense; includes
the Haar covariance and two elementary properties in frequent use. -/
structure Full (G : QGroup) : Prop where
  neg_one_mem : (-1 : ℍ) ∈ G
  integral_coe : (∫ g : G, (g : ℍ) ∂G.haar) = 0
  cov (x : ℍ) : (∫ g : G, ⟪(g : ℍ), x⟫ • (g : ℍ) ∂G.haar) = (4⁻¹ : ℝ) • x
  sum (x : ℍ) : ∃ n : ℕ, 0 < n ∧ ∃ g : Fin n → G, ∑ i, (g i : ℍ) = x

end OAI.NumberTheory.BSD.RADCOM.QGroup
