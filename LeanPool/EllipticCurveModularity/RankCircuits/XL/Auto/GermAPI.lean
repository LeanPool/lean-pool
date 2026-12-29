/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Auto.Transport

/-!
# Target for the loop module

This file records goals, not proofs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Auto

open Nat (Primes)
open Filter
open scoped Topology

open scoped OnePoint

/-- Needed facts on parabolic characters. -/
class Germs : Prop where
  par_ext (p : Primes) {N : ℕ} (h : N ≠ 0)
    {f g : QG → Divs p} (hf : Par N f) (hg : Par N g) (e : GermEq f g) :
    ∀ x ∈ GammaQ N, f x = g x
  par_finite (p : Primes) {N : ℕ} (h : N ≠ 0)
    {f : QG → Divs p} (hf : Par N f) :
    ∃ n : ℕ, ∀ x ∈ GammaQ N, (p.val ^ n : ℕ) • f x = 0
  symbol_par {W : Type} [AddCommGroup W] {N : ℕ} {s : Symb W}
    (h : Fixed (Level.full N) s) (k : KA) :
    Par N (fun γ => s (ig k) ∞ (γ • ∞))
  bridge {p : Primes} {t : Primes → ℤ_[p]} (d : Diagnostic p t)
    {V : Type} [AddCommGroup V] [DistribMulAction QG V]
    [Module ℤ_[p] V] [SMulCommClass QG ℤ_[p] V]
    {loop : V → (QG → Divs p) → Prop} (h : LoopLaw p loop) :
    SymH.IsBridge p t loop (SymH.bridge p t loop)

end OAI.NumberTheory.RankCircuits.XL.Auto
