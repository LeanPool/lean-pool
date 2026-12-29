/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Globe
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Candles
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Inflame
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Globe.Consequences
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Passive.Consequences

/-! # Consequences of `Candles` -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open UpperHalfPlane FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped LaurentSeries Manifold

variable {p : Primes} {w : V p} {K : Subfield ℂ} {N : ℕ}

lemma OverField.rep_prime (h : OverField K w)
    (hN : 3 ≤ N) (hw : At N w) (hk : p.val • w = 0) :
    ∃ x, Rep p.val w x ∧ Horiz (full N) p.val x ∧
      x ∈ based K ∧ Light x ∧ shine x = 1 := by
  simpa only [pow_one] using Candles.rep (k := 1) hN hw (by rwa [pow_one]) h

lemma OverField.rep_fiber (h : OverField K w)
    (hN : 3 ≤ N) (hK : HasRoots K N)
    (hw : At N w) {k : ℕ} (hk : (p.val ^ k : ℕ) • w = 0) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (fiber N K) (p.val ^ k) x := by
  obtain ⟨x,hx,hx',hk',-⟩ := Candles.rep hN hw hk h
  exact ⟨x,hx,hx'.to_fiber hN hK hk'⟩

end OAI.NumberTheory.RankCircuits.XL.Analytic
