/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Block.Bundle
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Pas.Axis.Interpolate

/-! # Interpolation for bundled block matrices -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Matrix

variable {S I R : Type*} [Ring R] [Fintype I]

lemma strand_icast [DecidableEq I] (P : Matrix S S ℤ) :
    strand I (icast R P) = Matrix.comp _ _ _ _ _ (icast (Matrix I I R) P) := by
  rw [strand_comp]
  rfl

/-- Choose `F s n` e.g. Keys.mat of spectral value at spectator s with
integer argument scaled by n. -/
lemma Port.interpolate_bundle [Fintype S]
    {m : ℕ} (x : Port S (Fin m))
    (F : S → ℤ → Matrix I I R) (hF : x.Free F)
    (d : ℕ) (hd : d ≤ m) (hdg : ∀ s, IsMahler (d + 1) (F s)) (t : ℤ) :
    let P := strand I (icast R (x.infM (shiftM m t)))
    let D := strand I (icast R (x.infM (passM m d)))
    (P * bundle (fun s => F s (x.get s))) * D =
      (bundle (fun s => F s ((x.get s : ℤ) + t)) * P) * D := by
  classical
  dsimp only
  rw [strand_icast,strand_icast,bundle_comp,bundle_comp,
    ← comp_mul, ← comp_mul, ← comp_mul, ← comp_mul]
  rw [x.interpolate_diag F hF d hd hdg t]

end OAI.NumberTheory.RankCircuits.Pas
