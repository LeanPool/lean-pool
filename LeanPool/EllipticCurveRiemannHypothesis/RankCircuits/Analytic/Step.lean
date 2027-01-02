/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.DeskTheory.Harvest
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.Local
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.Calibration
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.WAPI
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.DES.Response
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Analytic.Gaussian
import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Split
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.W.Rules

/-! # The analytic step -/

public section

namespace OAI.NumberTheory.RankCircuits.Analytic

open DeskTheory

theorem analyticStep :
    ∀ (F : Type) [Field F] [NumberField F]
      (S : Scene) (P : Setup F S),
      Laws P → Harvest P → Rebates P → Gaussian P ∧ Destruction P := by
  intro F _ _ S P laws harvest rebates
  obtain ⟨p, _, v, ρ, h⟩ := pad_exists_split F 0
  exact ⟨GScan.gaussian_of_place P ⟨p,v⟩ ρ h, DES.destruction P⟩

end OAI.NumberTheory.RankCircuits.Analytic
