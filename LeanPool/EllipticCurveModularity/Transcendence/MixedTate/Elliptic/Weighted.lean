/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.Transcendence.MixedTate.Elliptic.Upper
public import LeanPool.EllipticCurveModularity.Transcendence.MixedTate.Elliptic.LambertData

/-!
# Weight-normalized elliptic functions

`weierX`, `weierY` are ℘ and its derivative normalized with powers
of 2πi, so they admit the arithmetic Lambert series expansions.

Interface with modular q-expansions, joint holomorphicity.
-/

@[expose] public section
noncomputable section

open UpperHalfPlane CongruenceSubgroup PeriodPair
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.MixedTate.Elliptic

local notation "ω" => tatePeriod

/-- The Weierstrass `℘` function of the lattice `(τ, 1)`, divided by `ω ^ 2`. -/
def weierX (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).weierstrassP t / ω ^ 2

/-- The derivative of `℘` for the lattice `(τ, 1)`, divided by `ω ^ 3`. -/
def weierY (τ : ℍ) (t : ℂ) : ℂ := (stdPair τ).derivWeierstrassP t / ω ^ 3

/-- Multiplication in the upper half-plane (for positive M). -/
def times (M : ℕ) (τ : ℍ) : ℍ := ofComplex (M * (τ : ℂ))

lemma coe_times {M : ℕ} (hM : 0 < M) (τ : ℍ) :
    (times M τ : ℂ) = M * (τ : ℂ) := by
  rw [times, ofComplex_apply_of_im_pos]
  simpa using mul_pos (Nat.cast_pos.mpr hM) τ.im_pos

/-- Analytic input. -/
class Weighted : Prop where
  analytic_X {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierX (ofComplex p.1) p.2) ((τ : ℂ), t)
  analytic_Y {τ : ℍ} {t : ℂ} (ht : t ∉ lat τ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => weierY (ofComplex p.1) p.2) ((τ : ℂ), t)
  lambert : ∃ L : LambertData,
    ∀ (τ : ℍ) (t q u v : ℂ),
      Complex.exp (ω * (τ : ℂ)) = q → Complex.exp (ω * t) = u → u * v = q →
      LambertDomain q u → LambertDomain q v →
      t ∉ lat τ ∧ weierX τ t = L.X q u v ∧ weierY τ t = L.Y q u v

end OAI.NumberTheory.Transcendence.MixedTate.Elliptic
