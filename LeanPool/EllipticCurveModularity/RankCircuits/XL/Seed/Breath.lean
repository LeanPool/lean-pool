/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Etch
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Defect
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Soft

/-! # Stable open subgroups of tokens -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField

open scoped Classical in
/-- A congruence group with clear H¹ and no kernel for our
archimedean marking. -/
structure Breath (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) where
  /-- The additive subgroup of tokens. -/
  U : AddSubgroup (Token K)
  stable : tokens.Stable U
  calm : ∀ x ∈ U, Calm S x.raw
  open_ball : ∃ r > 0, ∀ x : Token K, Soft S r (x.raw - 1) → x ∈ U
  rises (Q : Subgroup (Deck K)) : (tokens.sub stable).Clear Q
  faithful : ∀ x : Scroll K, x.1 ∈ U → divAdd x.1 = 0 → etch x = 0 → x = 0

variable {K : Type} [Field K] [NumberField K]
variable {S : Finset Nat.Primes}

open scoped Classical in
/-- The action of the deck group restricted to the stable subgroup `b.U`. -/
def Breath.action (b : Breath K S) : Dance (Deck K) b.U :=
  tokens.sub b.stable

open scoped Classical in
/-- Every element `x` of `b.U` has `x.raw - 1` satisfying `Soft S r`. -/
def Breath.Thin (b : Breath K S) (r : ℝ) : Prop :=
  ∀ x ∈ b.U, Soft S r (x.raw - 1)

end OAI.NumberTheory.RankCircuits.XL.Seed
