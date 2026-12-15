/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module

public import LeanPool.BealConjecture.Cone.Leg
public import LeanPool.BealConjecture.Cone.Environment
public import LeanPool.ExtendedRiemannHypothesis.Price.View.Defs
public import LeanPool.BealConjecture.Gauss.System
public import LeanPool.BealConjecture.Gauss.Integral

/-! # Trial in the Gauss development -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Beal.Gauss

open OAI.NumberTheory.Transcendence.Arith Cone OAI.NumberTheory.ExtendedRiemannHypothesis
open scoped BigOperators

structure Trial (A ν X : Type) [Field A] where
  env : Env X
  tap : View Plane X
  S : Type
  idx : S → Type
  [finS : Fintype S]
  [finIdx : ∀ s, Finite (idx s)]
  site : S → Plane
  coeff : ∀ s, idx s → X → MvPolynomial ν A
  sep : ∀ x y, (∀ a, tap.rel a x y) → x = y
  unit : ∀ s, ∃ k, ∀ x, coeff s k x = 1
  integral : ∀ s k x, coeff s k x ∈ intPoly ν A

namespace Trial

attribute [instance] finS finIdx

variable {A B K ν X : Type} [Field A] [Field B] [Field K]
variable (T : Trial A ν X)

instance (s : T.S) : Nonempty (T.idx s) := (T.unit s).nonempty

def scale (g : ℝ) : Trial A ν X :=
  { T with
    site := fun s => g • T.site s
    tap := T.tap.map (g • ·)
    sep := fun x y h => T.sep x y (fun a => h (g • a) a rfl) }

def dim : ℝ := Real.log (Nat.card X) + ∑ s, Real.log (Nat.card (T.idx s))

/-- An archimedean bound on geometric mean over assignments and sign copies,
uniform on a torus; can vary with embedding of the base field. -/
def Arch [Fintype X] (i : K →+* A)
    (radius : (K →+* ℂ) → ν → ℝ) (M : (K →+* ℂ) → ℝ)
    {J : Type} [Fintype J] (sign : J → ν → Bool) : Prop :=
  ∀ (σ : A →+* ℂ) (z : ν → ℂ),
    (∀ v, ‖z v‖ = Real.exp (radius (σ.comp i) v)) →
    ∃ b : J → X → ℝ,
      (∀ j x (k : ∀ s, T.idx s),
        (∏ s, ‖MvPolynomial.eval₂Hom σ
          (fun v => if sign j v then -z v else z v) (T.coeff s (k s) x)‖) ≤ Real.exp (b j x)) ∧
      (𝔼 j, 𝔼 x, b j x) ≤ M (σ.comp i)

variable [Finite ν] (a : Arena A B) (p : PriceAt B) (w : ν → ℝ) (s : T.S)

def leg : Leg p.lab X :=
  Leg.span _ (fun k x => a.eval w (T.coeff s k x)) (by
    obtain ⟨k,hk⟩ := T.unit s
    apply Submodule.subset_span
    exact ⟨k, funext fun x => by dsimp only; rw [hk, map_one]; rfl⟩)

theorem gen_leg : (T.leg a p w s).Gen (fun k x => a.eval w (T.coeff s k x)) := rfl

end Trial
end OAI.NumberTheory.Beal.Gauss
