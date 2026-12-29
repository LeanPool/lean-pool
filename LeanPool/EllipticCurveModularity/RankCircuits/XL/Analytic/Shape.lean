/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.X

/-! # Shape lemmas for the analytic construction -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

namespace FieldChart
open UpperHalfPlane LaurentSeries OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve

/-- A weak modular function of some positive level. -/
def Works (f : ℍ → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ Weak N 0 f

/-- The field element whose q-expansion is that of f, for a weak
modular function f. -/
def shape (f : ℍ → ℂ) : X :=
  Classical.epsilon fun x =>
    ∃ N : ℕ, ∃ _ : NeZero N, Weak N 0 f ∧ qxp x = widen N (expansion N f)

end FieldChart
end OAI.NumberTheory.RankCircuits.XL.Analytic
