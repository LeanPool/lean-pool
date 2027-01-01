/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Down.Swell

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Por.Oath
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.NSA.Whisk
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete

/-! # Eligibility conditions and reading statements -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo

open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)

variable
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

open Filter
open scoped Whisk

namespace Oath
variable (o : Oath F) {p : Nat.Primes}

/-- `x` is positive and comparable to `y` at the scale `q`. -/
@[trop_unfold] def stretch (q x y : ℝˢ) := 0 < x ∧ x ≼ₐ[q] y ∧ y ≼ₐ[q] x

/-- The parameters of a grove, a rectangle and a slot satisfy the size and fit conditions at scale
`q`. -/
def Eligible (z : Archive) (r : Grove) (q ξ : ℝˢ) (i : ℤ) (w h x : ℝˢ) (a : Slot) :=
  (stretch q r.a 1 ∧ r.a < r.b ∧ r.b ≤ 2*r.a) ∧ stretch q r.ell ξ ∧
    stretch q w 1 ∧ stretch q h 1 ∧ x ≼ₐ[q] 1 ∧
    (a.a = r.a*r.p.num^i ∧ a.b = r.b*r.p.num^i ∧ stretch q a.t 1) ∧
    (r.pane w h).Fits z.main a

/-- One of two readings crosses the threshold. -/
def Ask (F : Cab z) (p : Nat.Primes) (i : ℤ) (ω q : ℝˢ) :=
  ∀ α β w h x a c,
    let r : Grove := ⟨p,α,β⟩
    Eligible z r q 1 i w h x a →
      c ≼ₐ[q] 1 →
      (c ≤ₐ[q] (pointer F (r.pane w h) a x).val ∨
        ∃ j, let s := play r j; s.ell = r.ell ∧ ω⁻¹ ≤ s.a ∧ s.a ≤ ω ∧ s.t = s.a*s.ell ∧
          (probe F (r.pane w h) s x).val ≤ₐ[q] c)

lemma ask_whisk (i : ℤ) (ω : ℝˢ) (k : Ask F p i ω 2) :
    ∀ᶠ q in Swell, Ask F p i ω q := by
  have : ⊥ < z.main.G := by trop
  dsimp only [Ask,play,Eligible,stretch,Grove.ell,Grove.pane,Grove.p]
  iterate 6 apply swPair
  apply swIntro
  intro f
  whisk
  exact fun i => k _ _ _ _ _ _ _

include o in
lemma ask (hp : p ∉ z.E.bad) (i : ℤ) {ω : ℝˢ} (pω : 0 < ω) (hi : 1 ≺ ω) :
    ∀ᶠ q in Swell, Ask F p i ω q := by
  apply ask_whisk
  rintro α β w h x a c r₀ ⟨zone,ell,W,H,l,ha,f⟩ k
  have S : Stage F 1 1 ⟨p,α,β⟩ := ⟨⟨by trop only,by trop only⟩,o.bright,hp,zone,ell⟩
  exact o.large S W H l k pω hi ha f

/-- The quantity `2 * x^2 - 4 * |x|^3`. -/
def lower (x : ℝˢ) := 2*x^2 - 4*|x|^3

/-- Pointer lower bound. -/
def Reads (F : Cab z) (p : Nat.Primes) (i : ℤ) (ξ q : ℝˢ) :=
  ∀ α β w h x a,
    let r : Grove := ⟨p,α,β⟩
    Eligible z r q ξ i w h x a →
      lower x ≤ₐ[q] (pointer F (r.pane w h) a x).val

lemma reads_whisk {i} (k : Reads F p i ξ 2) :
    ∀ᶠ ε in Slow, Reads F p i ξ ε⁻¹ := by
  apply via_swell
  simp only [inv_inv]
  have : ⊥ < z.main.G := by trop
  dsimp only [Reads,lower,Eligible,stretch,Grove.ell,Grove.pane,Grove.p]
  iterate 5 apply swPair
  apply swIntro
  intro f
  whisk
  exact fun i => k _ _ _ _ _ _

lemma Eligible.stretch {i w h x a} (e : Eligible z r 2 ξ i w h x a) (tiny : ξ ≺ 1) :
    Eligible z r ξ⁻¹ 1 i w h x a := by
  rcases e with ⟨⟨A,b,d⟩,L,W,H,l,⟨m,n,T⟩,f⟩
  exact ⟨⟨by trop only [A],b,d⟩,by trop only [L,tiny],by trop only [W],by trop only [H],
    by trop only [l],⟨m,n,by trop only [T]⟩,f⟩

end Oath
end OAI.NumberTheory.RankCircuits.Por
