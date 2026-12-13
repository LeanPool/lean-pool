/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.ExtendedRiemannHypothesis.TensorRate.Basic

/-!
# Copy cost, triangle, and dilations

Corollary 4.1, Lemma 4.3, and the prose on translations/dilations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate

open OAI.NumberTheory.Transcendence

open Tensor
open Schanuel TensorPrice

open scoped Classical in
/-- Corollary 4.1, allowing repeated sites.
In the entropy display we sum also the mass-zero terms,
using Lean's real log and our real-price convention. -/
def CopyLaw : Prop :=
  ∀ {K S X J A : Type} [Field K]
    [Finite X] [Fintype J] [Nonempty J] [Finite A] [Nonempty A]
    (p : Rates K S) (L : Layout S X) (t : J → X → K) (a : A → S),
    (∀ i, Reads L t (a i)) →
    let h := p (Raw.of L (∑ j, t j)).obj
    (∀ {B : Type} [Finite B] (b : B → S),
      p (stamp L t b).obj ≤ h + (p.width (Sum.elim a b) - p.width a) * bits J) ∧
    (∀ w : J → ℝ, (∀ j, 0 ≤ w j) → (∀ j, 0 < w j → t j ≠ 0) →
      ∑ j, w j = 1 →
      p.width a * (-(∑ j, w j * Real.logb 2 (w j))) +
        ∑ j, w j * p (Raw.of L (t j)).obj ≤ h)

open scoped Classical in
/-- Lemma 4.3. -/
def TriangleWidthLaw : Prop :=
  ∀ {K S : Type} [Field K] (p : Rates K S) (a : Fin 3 → S),
    2 * p.width a ≤ p.d (a 0) (a 1) + p.d (a 1) (a 2) + p.d (a 2) (a 0)

open Filter Topology

open scoped Classical in
/-- The limit at infinity. We also record persistence of comparisons
that hold at every placement in the flat. -/
def DilationLaw : Prop :=
  ∀ {K E : Type} [Field K] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : Rates K E), p.d = dist →
    (∀ (v : E) (x : Obj K E), p (Obj.map (· + v) x) = p x) ∧
    (∀ x : Obj K E, MonotoneOn (fun r : ℝ => p (Obj.map (r • ·) x) / r) (Set.Ioi 0)) ∧
    ∃ q : Rates K E, q.d = dist ∧ ConeRates (q : Obj K E → ℝ) ∧
      (∀ x, ∀ r : ℝ, 0 < r → p (Obj.map (r • ·) x) / r ≤ q x) ∧
      (∀ x, p x ≤ q x) ∧
      (∀ x, Tendsto (fun r : ℝ => p (Obj.map (r • ·) x) / r) atTop (𝓝 (q x))) ∧
      (∀ {I : Type} (x y : Obj K I),
        (∀ f : I → E, p (Obj.map f x) ≤ p (Obj.map f y)) →
        ∀ f : I → E, q (Obj.map f x) ≤ q (Obj.map f y))

end OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
