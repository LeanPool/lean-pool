/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.Effective.Params
public import LeanPool.ABCConjecture.Transport.BoxSpec
public import LeanPool.ABCConjecture.Transport.Defs
public import LeanPool.ABCConjecture.Decoder.PacketStrong

/-! # Network for Fold -/

@[expose] public section

namespace OAI.NumberTheory.ABC.Effective.Fold

open ABC Decoder Transport Real

noncomputable section

variable (p : Params)

/-- Two stages of transports compatible modulo auxiliary primes. -/
structure Network (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ) where
  /-- Logarithmic box scale of the input masks. -/
  start : ℝ
  /-- Logarithmic box scale of the masks at the intermediate stage. -/
  hub : ℝ
  /-- Common coordinate set used by both stages of the folded network. -/
  D : Type
  [fin : Fintype D]
  [dec : DecidableEq D]
  [nonempty : Nonempty D]
  size : log (Fintype.card D) ≤ p.H ^ 3
  size_minus : log (Fintype.card (Box p.s start)) ≤ p.σ.B
  size_plus : log (Fintype.card (Box p.s hub)) ≤ p.σ.cmask * p.σ.B
  /-- Input mask at each coordinate of the folded network. -/
  minus : D → Box p.s start
  /-- Intermediate mask at each coordinate of the folded network. -/
  plus : D → Box p.s hub
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  /-- First-stage transport from the input masks to the intermediate masks. -/
  via : Matrix D D ℤ
  /-- Second-stage transport for a given label and signed row. -/
  leg : p.Label → Fin p.σ.n → Matrix D D ℤ
  via_good (i : p.Label) :
    Good P (fun x => (minus x).val) (fun x => (plus x).val)
      via (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.lam * p.σ.B))
  leg_good (i j) :
    Good P (fun x => (plus x).val) (fun x => (plus x).val * central p.s (y i j))
      (leg i j) (p.σ.zeta * p.height i / (8 * p.σ.n)) (exp (-p.σ.kappa * p.σ.B))
  leg_cong (ℓ : p.primes) (j) : red ℓ (leg (some ℓ) j) = red ℓ (leg none j)

attribute [instance] Network.fin Network.dec Network.nonempty

end

/-- Folding proposition, rational rank-two variant. -/
def SimultaneousTransport : Prop :=
  ∀ (p : Params) (P : PacketSys (G p.s ℤ)) (y : p.Label → Fin p.σ.n → ℤ),
    P.Strong p.σ.a p.q →
    (∀ j, |(y none j : ℝ)| ≤ exp (3 * p.H / p.k)) →
    (∀ ℓ j, |(y (some ℓ) j : ℝ)| ≤ exp (p.X ^ 6)) →
    (∀ (ℓ : p.primes) j, (ℓ.val : ℤ) ^ p.s ∣ y none j - y (some ℓ) j) →
    Nonempty (Network p P y)

end OAI.NumberTheory.ABC.Effective.Fold
