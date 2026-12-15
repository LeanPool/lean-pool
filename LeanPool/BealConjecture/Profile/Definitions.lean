/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import LeanPool.BealConjecture.ScaledModel.Series
public import LeanPool.BealConjecture.Cut
public import LeanPool.BealConjecture.Profile.Covers
public import LeanPool.BealConjecture.Profile.Energy
public import LeanPool.BealConjecture.Profile.Raster
public import LeanPool.BealConjecture.ProbeCalculus.Pack

/-! # Profile definitions -/

public section
noncomputable section

namespace OAI.NumberTheory.Beal.ScaledModel
open OAI.NumberTheory.Transcendence.Arith Cone ProbeCalculus Profile Filter MeasureTheory

variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ)

/-- Radial profile probe (for `Radial a f`). Includes windows and profiles with tails. -/
def win (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series I (fun j => S.X (Z.R j)) :=
  Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r)))

lemma win_def (I : Sector) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Z.win I S a f = Probe.pack Z.u (fun i => (Z.lab i).raster I S a (fun r => f (Z.b i * r))) := by
  rw [win]

/-- Radial profile on a subsector, just floor elsewhere. -/
@[expose] def view (c : Cut) (S : Shape) (a : ℝ) (f : ℝ → ℝ) :
    Probe Z.series c.I (fun j => S.X (Z.R j)) :=
  (Z.win c.J S a f).focus _ (up a)

end OAI.NumberTheory.Beal.ScaledModel
