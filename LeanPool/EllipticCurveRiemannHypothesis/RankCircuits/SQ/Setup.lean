/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Rectangle.Port
public import LeanPool.EllipticCurveModularity.RankCircuits.Analytic.PNT

/-! # Scale gaps of a setup -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Square

open scoped Classical in
/-- Data shared across setups. A ratio-prime trio. -/
structure Fixture (z : Station) where
  /-- The first of the three distinct auxiliary primes of the station. -/
  p₀ : HPrime
  /-- The second of the three distinct auxiliary primes of the station. -/
  p₁ : HPrime
  /-- The third of the three distinct auxiliary primes of the station. -/
  p₂ : HPrime
  has₀ : z.Has p₀
  has₁ : z.Has p₁
  has₂ : z.Has p₂
  ne₀ : p₀ ≠ z.q
  ne₁ : p₁ ≠ z.q
  ne₂ : p₂ ≠ z.q
  ne₀₁ : p₀ ≠ p₁
  ne₀₂ : p₀ ≠ p₂
  ne₁₂ : p₁ ≠ p₂
  num₀ : p₀.num ≼ 1
  num₁ : p₁.num ≼ 1
  num₂ : p₂.num ≼ 1
  small : z.q.num ≼ 1
  ram (p : HPrime) : z.k.Ram p → p.num ≼ 1
  diff (p : HPrime) : p ≠ z.q → z.k.diff p ≼ 1
  effective : PNT.Effective

open scoped Classical in
attribute [trop_trigger HPrime.num] Fixture.num₀ Fixture.num₁ Fixture.num₂

open scoped Classical in
/-- SQ setup.

* Ω strong invariance
* R remote frequency
* J global rigidity
* T global length
* W expansion width
* f transfer
* g sweep end precision
-/
structure Setup (z : Station) extends Fixture z where
  /-- The scale `g` of the setup, the lowest in the chain `gaps`. -/
  g : Scale
  /-- The scale `f` of the setup, lying between `g` and `W`. -/
  f : Scale
  /-- The scale `W` of the setup, lying between `f` and `T`. -/
  W : Scale
  /-- The scale `T` of the setup, lying between `W` and `J`. -/
  T : Scale
  /-- The scale `J` of the setup, lying between `T` and `R`. -/
  J : Scale
  /-- The scale `R` of the setup, which bounds the range of primes covered by `cover`. -/
  R : Scale
  /-- The scale `Ω` of the setup, lying above `R` and below `z.u`. -/
  Ω : Scale
  gaps : ⊥ < g ∧ g < f ∧ f < W ∧ W < T ∧ T < J ∧ J < R ∧ R < Ω ∧ Ω < z.u
  logR : g.Mod (hlog R.v)
  logn : g.Mod (hlog z.n)
  logdg : g.Mod (hlog z.k.dg)
  cover (p : HPrime) : R.v ≤ p.num^2 → p.num ≤ R.v^2 → z.Has p

namespace Setup

open scoped Classical in
attribute [trop_trigger hlog] logR

variable {z : Station} (k : Setup z)

open scoped Classical in
@[trop_trigger Scale.v] theorem gaps_T :
    (1 ≺ k.T.v) ∧ ⊥ < k.T ∧ k.T < z.u := by
  trop [k.gaps]

open scoped Classical in
@[trop_trigger Scale.v] theorem gaps_f :
    (1 ≺ k.f.v) ∧ ⊥ < k.f ∧ k.f < k.T ∧ k.T < z.u := by
  trop [k.gaps]

open scoped Classical in
@[trop_trigger Scale.v] theorem gaps_R :
    (1 ≺ k.R.v) ∧ ⊥ < k.T ∧ k.T < k.R ∧ k.R < z.u := by
  trop [k.gaps]

open scoped Classical in
@[trop_trigger Scale.v] theorem gaps_g :
    (1 ≺ k.g.v) ∧ ⊥ < k.g ∧ k.g < k.f ∧ k.f < k.T ∧ k.T < z.u := by
  trop [k.gaps]

open scoped Classical in
@[trop_trigger Scale.v] theorem gaps_W :
    (1 ≺ k.W.v) ∧ ⊥ < k.f ∧ k.f < k.W ∧ k.W < k.T ∧ k.T < z.u := by
  trop [k.gaps]

open scoped Classical in
@[trop_trigger Scale.v] theorem gaps_J :
    (1 ≺ k.J.v) ∧ ⊥ < k.T ∧ k.T < k.J ∧ k.J < k.R ∧ k.R < z.u := by
  trop [k.gaps]

open scoped Classical in
@[trop_trigger Scale.v] theorem gaps_Ω :
    (1 ≺ k.Ω.v) ∧ ⊥ < k.T ∧ k.T < k.R ∧ k.R < k.Ω ∧ k.Ω < z.u := by
  trop [k.gaps]

end Setup

end OAI.NumberTheory.RankCircuits.SQ
