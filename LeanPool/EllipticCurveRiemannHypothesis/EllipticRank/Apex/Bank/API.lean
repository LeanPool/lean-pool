/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Apex.Weave.Book
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Spectrum.Arena

/-! # Bank API -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Sheet

variable {S : Scene} {K : Type} [Field K] [NumberField K] {B : Config.Costs S K}
variable {p : Nat.Primes} {v : FinEmb K p}

open scoped Classical in
/-- On every configuration with arbitrary prior tests, a quadratic
readout prices nearly as high as a full readout, when certified by
a well-scored slot substitution earning nearly the full cap. -/
structure Bank (A : Arena B v) : Prop where
  earn
    {C : Frame S} {F : Fleet} {I G : Type} [Fintype I]
    {J : Stencil C F G} {L : Desk C I G} (good : J.Good) (fit : J.Fits L)
    {α : Type} [Finite α] [Nonempty α] {c : Config S K α} {ts} (g : Valid c ts)
    {f : I → α → Cp p} (held : ∀ i, c.Holds (S.core 0) (f i))
    (unit : ∀ i k, ‖f i k‖ ≤ 1) :
    A.cost c (ts + Full L f) + J.credit ≤ A.cost c (ts + Ask J L f) + L.cap

end OAI.NumberTheory.EllipticRank.Apex
