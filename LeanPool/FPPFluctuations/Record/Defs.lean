/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Defs.Model

/-!
# Records, the ψ₁ scale and trial scales

Source: `paper/growth.tex` §3 (l.176–200: the ψ₁ scale `q(s)` of `T_s − s`, the envelope `R(t)` with
exponent
`ρ = 1/100`, records) and the referee repair R2-1 (trial scales: `A ≥ L^ρ` and `q(u) ≤ (u/L)^ρ A` on
`[1, L]`, so that the
cell and tube estimates are proved at every ratio `s/L ≤ 1` with `R(L)` replaced by a trial `A`).
-/

@[expose] public section

noncomputable section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory

namespace FPPFluctuations.Record

universe u

/-- The ψ₁ (exponential Orlicz) norm `inf {a > 0 : E exp(|Y|/a) ≤ 2}`. -/
def psiNorm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) : ℝ :=
  sInf {a : ℝ | 0 < a ∧ ∫⁻ ω, ENNReal.ofReal (Real.exp (|Y ω| / a)) ∂P ≤ 2}

/-- `q(s)`, the ψ₁ norm of `T_s − s`. -/
def qScale (X : Setting.{u} 1) (s : ℝ) : ℝ := psiNorm X.P fun ω => X.TRV s ω - s

/-- The envelope exponent `ρ = 1/100`. -/
def rhoExp : ℝ := 1 / 100

/-- The envelope `R(t) = t^ρ max(1, sup_{1 ≤ u ≤ t} q(u)/u^ρ)`. -/
def envelope (X : Setting.{u} 1) (t : ℝ) : ℝ :=
  t ^ rhoExp * max 1 (⨆ u : Set.Icc (1 : ℝ) t, qScale X u / (u : ℝ) ^ rhoExp)

/-- `L` is a record: `q(L) = R(L)`. -/
def IsRecord (X : Setting.{u} 1) (L : ℝ) : Prop := 1 ≤ L ∧ qScale X L = envelope X L

/-- `Q_s = (s/L)^ρ A`, the scale `(s/L)^ρ R(L)` with `R(L)` replaced by a trial `A`. -/
def trialQ (L A s : ℝ) : ℝ := (s / L) ^ rhoExp * A

/-- `W_s = (s Q_s)^{1/2}`. -/
def trialW (L A s : ℝ) : ℝ := Real.sqrt (s * trialQ L A s)

/-- R2-1 trial scale: `A ≥ L^ρ` and `q(u) ≤ (u/L)^ρ A` on `[1, L]`. -/
def TrialScale (X : Setting.{u} 1) (L A : ℝ) : Prop :=
  1 ≤ L ∧ L ^ rhoExp ≤ A ∧ ∀ u, 1 ≤ u → u ≤ L → qScale X u ≤ trialQ L A u

end FPPFluctuations.Record
