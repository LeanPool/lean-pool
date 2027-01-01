/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.ReplayEcho
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.ReplayChart
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Collision.Takes
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close

/-! # Richness of a compass -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth

namespace Compass
open Square Igneous Freeze VF ScaleSeq Por Assembly Window SQ Eng

variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

theorem rich (u : Por.Span F ξ ε) : Rich R := by
  intro I E L j χ leg hc hr
  have q i : Bandpass L.d (L.slot i) := fun h => (leg.rank h).2 i
  constructor
  · intro _
    exact ⟨_,R.takes L leg j χ (fun e =>
      R.ticketed _ u _ _ j (q (L.step e).low) (q (L.step e).high) hc hr)⟩
  · intro i
    let T (i) : Phrase := ⟨L.d,L.slot i,j,q i⟩
    exact R.demonstrated u (T (i,true)) (T (i,false)) L.ret leg.prime (leg.pairs i) rfl hc

end Compass
end OAI.NumberTheory.RankCircuits.Collision
