/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Trio
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Gal.GRep
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Mirror
public import LeanPool.EllipticCurveModularity.RankCircuits.XL.Seed.Leaf

/-! # Complex lifts and regularity of quotients of completed L-functions -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed

open North Gal Filter Topology DirSeries
open scoped Matrix

open scoped Classical in
/-- `R` is a unitary complex lift of the adequate representation `r`, with the same kernel and
prescribed determinant. -/
structure Tiara (r : GRes trio) (R : GQ →* Mat ℂ) : Prop where
  adequate : r.Adequate
  ker (g : GQ) : R g = 1 ↔ r.rho g = 1
  det (g : GQ) : (R g).det = ω ↑(cycl₁ trio g)
  unitarity (g : GQ) : R g * (R g)ᴴ = 1

open scoped Classical in
/-- For almost all primes `q`, `E (q,k)` is `ν q ^ k` times the trace of `R` on the `k`-th power of
Frobenius. -/
def Plays (E : Echo) (R : GQ →* Mat ℂ) {m : ℕ} (ν : DirichletCharacter ℂ m) : Prop :=
  ∀ᶠ q : Nat.Primes in cofinite, ∀ k : ℕ+,
    E (q,k) = ν q ^ k.val * (R (loc q (frob q)) ^ k.val).trace

open scoped Classical in
/-- Near `s`, `A` equals `B` times a function analytic at `s`. -/
def Regular (A B : ℂ → ℂ) (s : ℂ) : Prop :=
  ∃ f : ℂ → ℂ, AnalyticAt ℂ f s ∧ ∀ᶠ z in 𝓝 s, A z = f z * B z

open scoped Classical in
/-- Meromorphic functional equation to holomorphy, for adequate
octahedral lifts and twists. Interface for XL seed. Proof obligation. -/
class Might : Prop where
  extend {r R} (tiara : Tiara r R)
    {m : ℕ} (m_pos : 0 < m) {ν : DirichletCharacter ℂ m}
    {E : Echo} (nice : E ∈ Echo.organic) (plays : Plays E R ν)
    {N μ A B} (reflected : Reflect E 1 N μ A B)
    (s : ℂ) (right : 1/2 ≤ s.re) :
    Regular A B s

end OAI.NumberTheory.RankCircuits.XL.Seed
