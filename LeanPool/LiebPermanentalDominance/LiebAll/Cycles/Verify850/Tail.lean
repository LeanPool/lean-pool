/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.TailTerms0To239
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.TailTerms240To479
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify850.TailTerms480To709

/-! # Tail check through order 850 -/

public section

namespace LiebAll.Cycles.Bands

theorem check850Tail : tailCheck targets850 to850.top = true := by
  have cost120 : tailCost targets850 850 120 = 232789713059802149 := by
    simpa only [show 0 + 120 = 120 by rfl, tail850_segment_0,
      tailCost, Nat.zero_add, Nat.reduceAdd] using
      tailCost_append targets850 850 0 120
  have cost240 : tailCost targets850 850 240 = 232789713059802389 := by
    simpa only [show 120 + 120 = 240 by rfl, tail850_segment_120,
      cost120, Nat.reduceAdd] using
      tailCost_append targets850 850 120 120
  have cost360 : tailCost targets850 850 360 = 232789713059802629 := by
    simpa only [show 240 + 120 = 360 by rfl, tail850_segment_240,
      cost240, Nat.reduceAdd] using
      tailCost_append targets850 850 240 120
  have cost480 : tailCost targets850 850 480 = 232789713059802869 := by
    simpa only [show 360 + 120 = 480 by rfl, tail850_segment_360,
      cost360, Nat.reduceAdd] using
      tailCost_append targets850 850 360 120
  have cost600 : tailCost targets850 850 600 = 232789713059803109 := by
    simpa only [show 480 + 120 = 600 by rfl, tail850_segment_480,
      cost480, Nat.reduceAdd] using
      tailCost_append targets850 850 480 120
  have cost710 : tailCost targets850 850 710 = 232789713059803329 := by
    simpa only [show 600 + 110 = 710 by rfl, tail850_segment_600,
      cost600, Nat.reduceAdd] using
      tailCost_append targets850 850 600 110
  unfold tailCheck
  rw [show to850.top = 850 by rfl, show 850 - 140 = 710 by rfl, cost710]
  decide +kernel

end LiebAll.Cycles.Bands
