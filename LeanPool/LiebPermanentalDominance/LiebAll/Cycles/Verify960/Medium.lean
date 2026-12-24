/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.Envelope
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.Tail

/-! # Medium-band check through order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem check960 : mediumCheck to960 targets960 = true := by
  have hlen : decide (to960.coeffs.length = 70) = true := by decide +kernel
  simp only [mediumCheck, hlen, check960Envelope, check960Tail, Bool.and_true]

end LiebAll.Cycles.Bands
