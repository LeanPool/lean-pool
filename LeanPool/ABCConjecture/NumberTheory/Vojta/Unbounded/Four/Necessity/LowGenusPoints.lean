/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.Necessity.ExcessStatement
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.Four.Necessity.Dyadic

/-!
# Common setup for the two low genera

For genus zero:
* `t` parametrizes the curve, seeking to put as many marks as possible at
  0,∞; `S` is the set of marks not handled this way. `x` will be 1/(t−1)
  with `O` at t=1.
* The "opposition" `j` will be identity.

For genus one:
* `t` = 1 does nothing; `S` is all marks. `x` is the x-coordinate in
  a Weierstrass model with `O` at infinity.
* `j` will negate the y-coordinate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Unbounded.Four.Necessity

open Filter

variable {F : Type} [Field F] [Algebra K F]

/-- The coordinate, place, and approximation data used to construct the necessary low-genus
points. -/
structure Setup (f : Fin 4 → F) (c : ℝ) where
  /-- The designated pole of the chosen coordinate function. -/
  O : Place F
  /-- The nonzero parameter evaluated at the chosen sequence of places. -/
  t : F
  t_ne : t ≠ 0
  /-- The coordinate function with poles bounded by twice the designated place. -/
  x : F
  poles_x : poles x ≤ Finsupp.single O 2
  /-- The finite set of auxiliary marked places. -/
  S : Finset (Place F)
  origin : S.Nonempty → O ∈ S
  cover : marks f ⊆ marks ![1, t] ∪ S
  cost : c * S.card ≤ deg (lineDiv f)
  -- Opposition
  /-- The action on places corresponding to the function-field symmetry. -/
  j : Place F ≃ Place F
  /-- The automorphism of the function field that fixes the chosen parameter and coordinate. -/
  σ : F ≃ₐ[K] F
  σt : σ t = t
  σx : σ x = x
  ord_j (Q) (z) : (j Q).ord z = Q.ord (σ z)
  res_j (Q) (z) : (j Q).res z = Q.res (σ z)
  pair (Q) : ∃ z, divs z = Finsupp.single Q 1 + Finsupp.single (j Q) 1 - Finsupp.single O 2
  -- The high-contact points
  /-- The places at which the residue of the parameter is a specified iterated power. -/
  P : ℕ → Place F
  /-- The natural number whose iterated powers prescribe the parameter values. -/
  a : ℕ
  power (n) : (P n).res t = (a : K) ^ ((2 : ℕ) ^ n)
  fast : Fast (fun n => (P n).res x)
  fixed : ∃ (E : Num) (_ : FiniteDimensional ℚ E) (T : Set F),
    IntermediateField.adjoin K T = ⊤ ∧ ∀ n, ∀ z ∈ T, (P n).res z ∈ E ∧ (j (P n)).res z ∈ E

end OAI.NumberTheory.Vojta.Unbounded.Four.Necessity
