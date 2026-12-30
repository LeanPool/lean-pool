/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Classic.Atlas
public import LeanPool.EllipticCurveModularity.Transcendence.MixedTate.Modular.Newform

/-! Weak and strong modularity specifications for Euler data. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Classic

open CongruenceSubgroup UpperHalfPlane

/-- q-series, width one. -/
def Score (f : ℍ → ℂ) (a : ℕ → ℂ) : Prop :=
  ∀ z : ℍ, HasSum (fun n ↦ a n * (Function.Periodic.qParam 1 z) ^ n) (f z)

/-- The sequence `a` is the `Score` of a weight-two modular form of full level `N`. -/
def Records (N : ℕ) (a : ℕ → ℂ) : Prop :=
  ∃ f : ModularForm Γ(N) 2, Score f a

namespace Atlas

/-- Some-level modularity of some cutoff. -/
def WeakMod (A : Atlas) : Prop :=
  ∃ B N : ℕ, 0 < N ∧ Records N (fun n => A.cut B n)

open OAI.NumberTheory.Transcendence.MixedTate.Modular (fricke)

/-- Modularity proper, some level information. -/
structure StrongAt (A : Atlas) (N : ℕ) : Prop where
  pos : 0 < N
  good (q) : A.good q ↔ N.factorization q.val = 0
  bad (q) : ¬A.good q → (A.trace q ≠ 0 ↔ N.factorization q.val = 1)
  cusp : ∃ f : CuspForm (Gamma0 N) 2, Score f (fun n => A.coeff n) ∧
    (fricke N f = f ∨ fricke N f = -(f : ℍ → ℂ))

/-- The Euler data `A` is strongly modular at some level `N`. -/
def Strong (A : Atlas) : Prop := ∃ N, A.StrongAt N

end Atlas
end OAI.NumberTheory.RankCircuits.XL.Classic
