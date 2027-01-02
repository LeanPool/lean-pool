/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Base
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Geo.Envelope

/-! # Internal housing environment -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Geo

open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq

/-- Input to Geo. -/
def Large (L : ℝˢ) : Prop := 0 < L ∧ 1 ≺ₐ[Ej 4] L ∧ hlog L ≺ (n : ℝˢ)

theorem large_Ej (j : ℕ) (h : 4 < j) : Large (Ej j) := by
  refine ⟨by trop, Ej_gap h, ?_⟩
  trop

/-- The internal housing environment given by `envelope n L` with `n = N0`. -/
@[internal] def env (L : ℝˢ) : ★(Housing.Env) := ★[n := N0](envelope n L)

theorem env_ballast (L : ℝˢ) : ★[e := env L](e.d) = ballast := by unfold ballast; standardize; rfl
theorem env_s (L : ℝˢ) : ★[e := env L](e.s) = hexp (- (N0 : ℝˢ)^40) := by standardize; rfl
theorem env_zmin (L : ℝˢ) : ★[e := env L](e.zmin) = hexp L := by standardize; rfl
theorem env_M (L : ℝˢ) : ★[e := env L](e.M) = hexp (L^20) := by standardize; rfl
theorem env_eps (L : ℝˢ) : ★[e := env L](e.eps) = hexp (-L^30) := by standardize; rfl

end OAI.NumberTheory.EllipticRank.Geo
