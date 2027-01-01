/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.PriceGeometry.Compact

/-! # Interface for the price geometry results -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price

open OAI.NumberTheory.Transcendence.Tensor
open Filter Topology

open WireGeometry

open scoped Classical in
/-- Geometry inputs on spectral prices. -/
class Geometry : Prop where
  laws {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) : WireLaws p.d
  cat {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {t : ℝ} (ht : t ∈ Set.Icc 0 1) {a b m : S}
    (h : Between p.d a b m t) (z : S) :
    p.d m z ^ 2 ≤ (1-t)*p.d a z^2 + t*p.d b z^2 - t*(1-t)*p.d a b^2
  insert_many {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {W : Finset S → ℝ}
    (p : Price W v) {I : Type}
    (a b : I → S) (t : I → ℝ) (ht : ∀ i, t i ∈ Set.Icc 0 1) :
    ∃ W' : Finset (S ⊕ I) → ℝ, ∃ q : Price W' v, q.Extends Sum.inl p ∧
      ∀ i, Between q.d (.inl (a i)) (.inl (b i)) (.inr i) (t i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price
