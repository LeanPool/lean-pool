/-
Copyright (c) 2026 Will (Ziang) Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Will (Ziang) Li
-/
-- Adapted from No Wandering Domains by Ziang Li and Yusheng Luo via
-- Kaarel Kurik’s Mandelbrot formalization.
-- Lean Pool changes include module paths and compatibility repairs.
module

public import LeanPool.MandelbrotLocalConnectivity.Dependencies.NoWanderingDomains.Analysis.Sobolev.Wirtinger
public import TauCeti.Analysis.Complex.Pompeiu.Basic

/-!
# The Cauchy transform and the conjugate Wirtinger derivative

The upstream convention writes the Cauchy kernel as `−1 / (π (ζ - z))`.
The comparison with Tau Ceti's `1 / (π (z - ζ))` normalization gives the
Cauchy–Pompeiu formula and both inverse identities for compactly supported
`C¹` functions.
-/

@[expose] public section

open MeasureTheory Complex
open scoped Real

namespace NoWanderingDomains

variable {ω : ℂ → ℂ} {z : ℂ}

/-- The **Cauchy transform** `Pω(z) = -(1/π) ∫ ω(ζ)/(ζ - z) dA(ζ)`. -/
noncomputable def cauchyTransform (ω : ℂ → ℂ) (z : ℂ) : ℂ :=
  -(1 / (π : ℂ)) * ∫ ζ, ω ζ / (ζ - z)

private lemma cauchyTransform_eq_tauCeti (f : ℂ → ℂ) :
    cauchyTransform f = TauCeti.cauchyTransform f := by
  funext z
  rw [cauchyTransform, TauCeti.cauchyTransform_apply, one_div, smul_eq_mul]
  have h : (∫ ζ, (z - ζ)⁻¹ • f ζ) = -(∫ ζ, f ζ / (ζ - z)) := by
    rw [← integral_neg]
    congr 1 with ζ
    rw [← neg_sub ζ z, inv_neg, smul_eq_mul, div_eq_mul_inv, mul_comm (f ζ), neg_mul]
  rw [h, mul_neg, neg_mul]

private lemma dzbar_eq_tauCeti (f : ℂ → ℂ) (z : ℂ) :
    dzbar f z = TauCeti.conjWirtingerDeriv f z 1 := by
  simp only [dzbar, TauCeti.conjWirtingerDeriv_apply, smul_eq_mul, mul_one, one_div]

/-- **Cauchy–Pompeiu formula.** For a `C¹` function of compact support the Cauchy
transform inverts `∂Bar`: `P(∂Barω) = ω`. Equivalently the area integral
`∫ (∂Barω)(ζ)/(ζ - z) dA(ζ) = -π · ω(z)`. -/
theorem cauchyTransform_dzbar (hω : ContDiff ℝ 1 ω) (hωc : HasCompactSupport ω) (z : ℂ) :
    cauchyTransform (fun ζ => dzbar ω ζ) z = ω z := by
  rw [cauchyTransform_eq_tauCeti]
  simp only [dzbar_eq_tauCeti]
  exact hωc.cauchyTransform_conjWirtingerDeriv hω z

/-- The Cauchy transform commutes with the conjugate Wirtinger derivative on
compactly supported `C¹` functions. -/
theorem dzbar_cauchyTransform_eq (hω : ContDiff ℝ 1 ω) (hωc : HasCompactSupport ω) (z : ℂ) :
    dzbar (cauchyTransform ω) z = cauchyTransform (fun ζ => dzbar ω ζ) z := by
  rw [dzbar_eq_tauCeti, cauchyTransform_eq_tauCeti,
    hωc.conjWirtingerDeriv_cauchyTransform hω, cauchyTransform_dzbar hω hωc]

/-- **The Cauchy transform solves `∂Bar`.** For a `C¹` function of compact support,
`∂Bar(Pω) = ω` — the composition of `dzbar_cauchyTransform_eq` (`∂BarP = P∂Bar`) and
`cauchyTransform_dzbar` (Cauchy–Pompeiu, `P∂Barω = ω`). -/
theorem dzbar_cauchyTransform (hω : ContDiff ℝ 1 ω) (hωc : HasCompactSupport ω) (z : ℂ) :
    dzbar (cauchyTransform ω) z = ω z :=
  (dzbar_cauchyTransform_eq hω hωc z).trans (cauchyTransform_dzbar hω hωc z)

end NoWanderingDomains
