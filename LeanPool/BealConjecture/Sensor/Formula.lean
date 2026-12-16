/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Sensor.Read
public import LeanPool.BealConjecture.Sensor.Baseline
public import LeanPool.BealConjecture.PowerPrice.Cost

/-! # Formula in the Sensor development -/

@[expose] public section
noncomputable section


namespace OAI.NumberTheory.Beal.WindowPrice

open Cone OAI.NumberTheory.Transcendence.Arith Asymptotic Sensor Filter

variable {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N)

namespace Mux

open scoped Classical in
/-- The amount subtracted from (baseline plus protocol price). Per
sensor this is proportional to the slope plus a geometrically weighted average. -/
def correction (v : FinPlace K) (κ : ℝ) (β : D → Fin (N + 1) → ℝ) : ℝ :=
  ∑ i, P.weight i * ((∑ j, prob (P.base i) j * β i j) + (P.win i).slope v κ)

open scoped Classical in
/-- The underlying data for the sensor construction, given by `Asymptotic.mk L.u fun k =>
  (P.rig e h T live (b k)).cost (L.lab k).toPriceAt σ (z k)`. -/
def raw {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
    {v : FinPlace K} {κ : ℝ} (h T : ℝ) (live : Bool)
    (L : ScaledModel v κ) (b : L.I → ℝ) (e : K →+* F) (σ : F →+* L.B)
    (z : L.I → ∀ i, P.Term i → L.B) : Asymptotic L.u :=
  Asymptotic.mk L.u fun k => (P.rig e h T live (b k)).cost (L.lab k).toPriceAt σ (z k)

open scoped Classical in
/-- Compute the raw cost to within ε for all sufficiently large T,
uniformly in the laboratory.

The seed parameter `b` need only agree with the zoom up to a
positive factor. `z` gives the sensor variables; any realizations at the
specified valuations will do.
-/
def Formula : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) {h : ℝ}, 0 < h →
    ∀ (δ : D → ℝ) (β : D → Fin (N+1) → ℝ) {ε : ℝ}, 0 < ε →
      ∀ᶠ T in atTop, ∀ (live : Bool)
        (L : ScaledModel v κ) (b : L.I → ℝ), (∃ g > 0, ∀ k, L.b k = g * b k) →
        ∀ {F : Type} [Field F] [CharZero F] [IsAlgClosed F]
          (e : K →+* F) (σ : F →+* L.B), σ.comp e = L.emb →
          ∀ (z : L.I → ∀ i, P.Term i → L.B),
            (∀ k i t, (L.lab k).av (z k i t) = Real.exp (-(P.score h T δ β i t / L.b k))) →
              |P.raw h T live L b e σ z - P.baseline h T L b -
                const L.u ((if live then P.cost L δ else 0) - P.correction v κ β)| ≤
                const L.u ε

open scoped Classical in
/-- Uniform bound on protocol price. -/
def Bounded : Prop :=
  ∀ (v : FinPlace K) (κ : ℝ) (δ : D → ℝ), ∃ M : ℝ, ∀ L : ScaledModel v κ, |P.cost L δ| ≤ M

end Mux

open scoped Classical in
/-- The sensor formula predicate in the sensor construction. -/
def SensorFormula : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] {X : Type} [Finite X] [Nonempty X] {A : Env X}
    {J D : Type} [Fintype J] [Fintype D] {N : ℕ} (P : Mux K A J D N),
    P.Formula ∧ P.Bounded

end OAI.NumberTheory.Beal.WindowPrice
