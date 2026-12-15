/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Gauss.Lift
public import LeanPool.BealConjecture.Mean.Regular

/-!
## Intermediate product formula apparatus

A Gauss system satisfying the product formula inequality for constant tensors.
-/


@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss
open Cone OAI.NumberTheory.ExtendedRiemannHypothesis OAI.NumberTheory.Transcendence.Tensor
  OAI.NumberTheory.Transcendence.Arith

variable {A B K : Type} [Field A] [Field B] [Field K] [NumberField K]

/-- ℓ¹ archimedean bound for an ordinary tensor. -/
def Arch {X : Type} [Fintype X] (i : K →+* A) (T : X → A)
    (M : (K →+* ℂ) → ℝ) :=
  ∀ σ : A →+* ℂ, ∑ x, ‖σ (T x)‖ ≤ Real.exp (M (σ.comp i))

/-- Comparison on integral constant tensors. -/
def Dominates (a : Arena A B) (p : PriceAt B) (b : Arena A B) (q : PriceAt B) :=
  ∀ {X : Type} [Finite X] (L : Layout Plane X) {T : X → A},
    (∀ x, IsIntegral ℤ (T x)) →
    q.price.real L (b.emb ∘ T) ≤ p.price.real L (a.emb ∘ T)

open scoped BigOperators

/-- The core data for the Gauss price model, with `cold_good`, `h`, `hn` among its fields. -/
structure Core {i : K →+* A} (S : System i) : Prop where
  cold_good : Good S.arena S.cold
  good {v t} (s : S.Ω v t) : Good S.arena (S.lab s)
  dom {v t} (s : S.Ω v t) : Dominates S.arena S.cold S.arena (S.lab s)
  hom {X : Type} [Finite X] (L : Layout Plane X) {T : X → A}
      (h : ∀ x, IsIntegral ℤ (T x)) {g : ℝ} (hg : 0 < g) :
    (S.cold.scale hg).price.real L (S.arena.emb ∘ T) =
    S.cold.price.real L (S.arena.emb ∘ T)
  regular (v t) : ∃ _ : TopologicalSpace (S.Ω v t), CompactSpace (S.Ω v t) ∧
    (S.mean v t).Regular ∧
    ∀ {X : Type} [Finite X] (L : Layout Plane X) (T),
      Continuous (fun s : S.Ω v t => (S.lab s).price.real L T)
  pf {X : Type} [Fintype X] (L : Layout Plane X) {T : X → A}
     (hn : T ≠ 0) (hi : ∀ x, IsIntegral ℤ (T x)) {M} (h : Arch i T M)
     (V : Finset (FinPlace K)) {t} (ht : 0 < t) :
    ∑ v ∈ V, v.place.weight * S.mean v t (fun s =>
      S.cold.price.real L (S.arena.emb ∘ T) - (S.lab s).price.real L (S.arena.emb ∘ T)) ≤
      t * 𝔼 σ, M σ

end OAI.NumberTheory.Beal.Gauss
