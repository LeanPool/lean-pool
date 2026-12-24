/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.Envelope
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.Tail

/-! # Medium-band check through order 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem check850 : mediumCheck to850 targets850 = true := by
  have hlen : decide (to850.coeffs.length = 70) = true := by decide +kernel
  simp only [mediumCheck, hlen, check850Envelope, check850Tail, Bool.and_true]

end LiebAll.Cycles.Bands
