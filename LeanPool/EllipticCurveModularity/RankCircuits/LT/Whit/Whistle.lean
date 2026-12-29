/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Whit.Lyric
public import LeanPool.EllipticCurveModularity.RankCircuits.LT.Outer.GoodOne

/-! # Hypothesis on band and goodness of rational eigensystems -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT

open Filter Topology
open XL.Auto GL2
open Nat (Primes)

/-- Hypotheses giving the band condition and goodness for eigensystems occurring over `ℚ`. -/
class Whistle : Prop where
  band {S : Set Primes}
    {ω : (Ade ℚ)ˣ →* ℂ} {t : Primes → ℂ} {W}
    (hs : S ∈ cofinite)
    (occ : Occurs S ω (fun p _ => t p)) (pads : Pads (K := ℚ) S W) :
    Outer.Band t S
  goodOne {S : Set Primes}
    {ω : (Ade ℚ)ˣ →* ℂ} {t : Primes → ℂ} {W}
    (hs : S ∈ cofinite)
    (occ : Occurs S ω (fun p _ => t p)) (pads : Pads (K := ℚ) S W)
    (square : ω ^ 2 = 1)
    (odd : ∀ v : Spot ℚ none, ω (v.place.postU (-1)) = -1)
    (values : ∀ p ∈ S, ∀ v : Spot ℚ (some p), ω v.P = Outer.tri p) :
    Outer.GoodOne t S

end OAI.NumberTheory.RankCircuits.LT
