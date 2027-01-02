/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Star.Base.Bursa
import LeanPool.EllipticCurveRiemannHypothesis.HeckeWeil.Flats.Proof

/-! # Euclidean spaces admit prices -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.Star

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Modular

/-- Modular prices with Euclidean distance. From OAI.NumberTheory.HeckeWeil Flats (TensorPrice),
via the clipped ticket bridge. -/
theorem euclidean (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] :
    ∃ p : MPrice E, ∀ x y, p.d x y = dist x y := by
  let := OAI.NumberTheory.HeckeWeil.Flats.api
  obtain ⟨p,h⟩ := OAI.NumberTheory.HeckeWeil.Flats.API.exists_price (Module.finrank ℝ E)
  let f := (stdOrthonormalBasis ℝ E).repr
  refine ⟨BursaMod.mprice (p.pull f), ?_⟩
  intro x y
  rw [BursaMod.dist, p.d_pull, h, f.isometry.dist_eq]

end OAI.NumberTheory.EllipticRank.Star
