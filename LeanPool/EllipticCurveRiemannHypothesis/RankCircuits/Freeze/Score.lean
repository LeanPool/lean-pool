/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Freeze.Prong
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Place.Complete
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.SQ.Transfer.Close
public import LeanPool.EllipticCurveRiemannHypothesis.RankCircuits.Tunnel.Stand

/-! # Instruments and scores -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open Arena Square HX Crystal.Deck Tunnel Harp Dynamo Hearth VF St

variable {g : Scale} {z : Archive} {s : Slot}

variable [z.Ukulele] [z.Printer] [z.Airtime]
variable [z.Weld] [z.RichHarp]

namespace Cruise.Presto
variable {R : Cruise z} (h : R.Presto)
include h

omit [z.Airtime] [z.Weld] [z.RichHarp] in
theorem instrument (x : Port z.E → ℝ) :
    ∃ v, R.Rings v x := by
  obtain ⟨_,v,_⟩ := h.played
  refine ⟨_,tracks_snap (by trop only [v.time]) ?_⟩
  rw [flash_norm]; trop only [stdLight_bound z.E x]

omit [z.Airtime] [z.Weld] [z.RichHarp] in
theorem tuned (x : Dot z.E → ℤ) :
    R.Rings (tracePole z.E R.C.gamma (idir x)) (pixelVector z.E x) := by
  obtain ⟨_,v,_⟩ := h.played
  exact v.ready.trace_tracks z.E R.k (by trop only [v.time]) _

end Cruise.Presto

theorem pixelVector_nonzero {E : EC.Env} {x} (n : x ≠ 0) : pixelVector E x ≠ 0 := by
  intro e; apply n
  ext i
  simpa [pixelVector] using congrFun e (.inl i)

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
