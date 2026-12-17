/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.TailTerms0To239
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.TailTerms240To479
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.TailTerms480To719
public import LeanPool.LiebPermanentalDominance.LiebAll.Cycles.Verify960.TailTerms720To819

/-! # Tail check through order 960 -/

public section

namespace LiebAll.Cycles.Bands

theorem check960Tail : tailCheck targets960 to960.top = true := by
  have cost120 : tailCost targets960 960 120 = 3109765205786243 := by
    simpa only [show 0 + 120 = 120 by rfl, tail960_segment_0,
      tailCost, Nat.zero_add, Nat.reduceAdd] using
      tailCost_append targets960 960 0 120
  have cost240 : tailCost targets960 960 240 = 3109765205786483 := by
    simpa only [show 120 + 120 = 240 by rfl, tail960_segment_120,
      cost120, Nat.reduceAdd] using
      tailCost_append targets960 960 120 120
  have cost360 : tailCost targets960 960 360 = 3109765205786723 := by
    simpa only [show 240 + 120 = 360 by rfl, tail960_segment_240,
      cost240, Nat.reduceAdd] using
      tailCost_append targets960 960 240 120
  have cost480 : tailCost targets960 960 480 = 3109765205786963 := by
    simpa only [show 360 + 120 = 480 by rfl, tail960_segment_360,
      cost360, Nat.reduceAdd] using
      tailCost_append targets960 960 360 120
  have cost600 : tailCost targets960 960 600 = 3109765205787203 := by
    simpa only [show 480 + 120 = 600 by rfl, tail960_segment_480,
      cost480, Nat.reduceAdd] using
      tailCost_append targets960 960 480 120
  have cost720 : tailCost targets960 960 720 = 3109765205787443 := by
    simpa only [show 600 + 120 = 720 by rfl, tail960_segment_600,
      cost600, Nat.reduceAdd] using
      tailCost_append targets960 960 600 120
  have cost820 : tailCost targets960 960 820 = 3109765205787643 := by
    simpa only [show 720 + 100 = 820 by rfl, tail960_segment_720,
      cost720, Nat.reduceAdd] using
      tailCost_append targets960 960 720 100
  unfold tailCheck
  rw [show to960.top = 960 by rfl, show 960 - 140 = 820 by rfl, cost820]
  decide +kernel

end LiebAll.Cycles.Bands
