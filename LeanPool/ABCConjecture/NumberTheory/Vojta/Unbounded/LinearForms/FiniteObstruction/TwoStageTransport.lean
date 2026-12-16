/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Transport
public import LeanPool.ABCConjecture.NumberTheory.Vojta.Unbounded.LinearForms.AlgebraicTransport.Basic
public import LeanPool.ABCConjecture.Scale

/-!
# Network of two-stage transports

`Network` stores the transports and estimates needed to make
`TransportPrice.Data` for given probes. The first transport expands from
initial to hub mask law. Each second transport realizes one central
shift on the hub mask law. Importantly the first transport is shared
exactly between all labels (and also between all channels).
-/

@[expose] public section

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC OAI.NumberTheory.ABC.Decoder NumberField HorizontalPacket
open AlgebraicTransport Real Filter
open OAI.NumberTheory.ABC.Transport (EvenFibers)

variable {d s : ℕ} [NeZero d] [NeZero s] {K : Type} [Field K]

/-- Two-stage transport data at the given sizes and target shifts.
`q` is the interpolation parameter. -/
structure Network (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (P : Families d s) (q : ℕ) where
  /-- The common finite index set of the two transport matrices. -/
  D : Type
  [fin : Fintype D]
  [side : Nonempty D]
  /-- The index type of the starting coordinates. -/
  Minus : Type
  /-- The index type of the intermediate coordinates. -/
  Plus : Type
  [finMinus : Fintype Minus]
  [finPlus : Fintype Plus]
  [sideMinus : Nonempty Minus]
  [sidePlus : Nonempty Plus]
  /-- Assign each matrix index to its starting coordinate. -/
  minus : D → Minus
  /-- Assign each matrix index to its intermediate coordinate. -/
  plus : D → Plus
  minus_even : EvenFibers minus
  plus_even : EvenFibers plus
  minus_log : log (Fintype.card Minus) ≤ σ.B
  plus_log : log (Fintype.card Plus) ≤ σ.cmask * σ.B
  /-- The integral group elements of the starting coordinates. -/
  start : Minus → G d (𝓞 K)
  /-- The integral group elements of the intermediate coordinates. -/
  hub : Plus → G d (𝓞 K)
  /-- The transport matrix from the starting coordinates to the intermediate coordinates. -/
  via : Matrix D D (𝓞 K)
  /-- The transport matrices for the labeled output steps. -/
  leg : Fin σ.N → Fin σ.n → Matrix D D (𝓞 K)
  /-- The upper transport cost on the first stage. -/
  feeStart : ℝ
  /-- The upper transport cost at the intermediate stage for each label. -/
  feeHub : Fin σ.N → ℝ
  via_good : Good K P (start ∘ minus) (hub ∘ plus) via feeStart (exp (-σ.lam * σ.B))
  leg_good (i j) : Good K P (hub ∘ plus) (fun x => hub (plus x) * central d (y i j))
    (leg i j) (feeHub i) (exp (-σ.kappa * σ.B))
  cheap (i) : feeHub i + feeStart ≤ σ.zeta * σ.gamma / 4 * q * H i

attribute [instance] Network.fin Network.side Network.finMinus Network.finPlus
  Network.sideMinus Network.sidePlus

/-- Networks of polynomial size at all large `q`, for all strong packets. -/
def Connected (σ : Scale) (H : Fin σ.N → ℝ)
    (y : Fin σ.N → Fin σ.n → 𝓞 K) (shape : Shape d s) : Prop :=
  ∃ e : ℕ, ∀ᶠ q : ℕ in atTop, ∀ P : Families d s, P.Strong shape σ.a q →
    ∃ n : Network σ H y P q, Fintype.card n.D ≤ q ^ e

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
