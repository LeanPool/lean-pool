/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Analytic.Globe

/-! # Representatives and roots of horizontal classes -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Analytic

open Auto North
open Nat (Primes)

open UpperHalfPlane FieldChart
open OAI.NumberTheory.Transcendence.MixedTate.Elliptic.MCurve
open scoped LaurentSeries Manifold

/-- Fixed under q-coefficient Galois action over K. -/
def OverField {p : Primes} (K : Subfield ℂ) (w : V p) : Prop :=
  ∀ σ : Gal(ℂ/ℚ), (∀ c ∈ K, σ c = c) → Duo.diag cyclHat (resC σ) • w = w

/-- Analytic nth root, with its series. -/
structure GlowRoot (N : ℕ) [NeZero N] (n : ℕ) (x : X)
    (s : ℂ⸨X⸩) (F : ℍ → ℂ) : Prop where
  holo : MDiff F
  root : F ^ n = face x
  reads : Reads N x (s ^ n)
  sum (τ : ℍ) : s.HasSumAt (q N τ) (F τ)
  skew (γ : SG) (hγ : γ ∈ CongruenceSubgroup.Gamma N)
      (h : γ 0 1 = 0) (τ : ℍ) : F (γ • τ) = F τ

/-- Hypotheses providing representatives, roots and a small cube-root field element for horizontal
classes. -/
class Candles : Prop extends Globe, Passive where
  rep {p : Primes} {K : Subfield ℂ} {w : V p} {N k : ℕ}
     (hN : 3 ≤ N)
     (hw : At N w) (hk : (p.val ^ k : ℕ) • w = 0) (h : OverField K w) :
    ∃ x, Rep (p.val ^ k) w x ∧ Horiz (full N) (p.val ^ k) x ∧
      x ∈ based K ∧ Light x ∧ shine x = 1
  root {N} [NeZero N] (hN : 3 ≤ N) {n} (hn : n ≠ 0) {x}
     (hx : Horiz (full N) n x) (hl : Light x) :
    ∃ s F, GlowRoot N n x s F
  wick {K} (hK : HasRoots K 3) :
    ∃ x, Light x ∧ x ∈ fiber 3 K ∧ x ≠ 0 ∧ far x < 1

variable {p : Primes} {w : V p} {K : Subfield ℂ} {N : ℕ}

end OAI.NumberTheory.RankCircuits.XL.Analytic
