/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.Choices0To1
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.Choices2To3
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.Choices4To5
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.Choices6To7
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.TwelveChecked.Choices8To9

/-! # Verification of the first three prices at width twelve -/

public section

namespace LiebAll.Rank.Twelve

theorem scan_checked : scan remaining = true := by
  apply scan_of_firstChoices
  exact (@checkOffsets_append (firstChoice remaining) 0 2 8
      width12Choice0To1
      (@checkOffsets_append (firstChoice remaining) 2 2 6
        width12Choice2To3
        (@checkOffsets_append (firstChoice remaining) 4 2 4
          width12Choice4To5
          (@checkOffsets_append (firstChoice remaining) 6 2 2
            width12Choice6To7
            width12Choice8To9))))

end LiebAll.Rank.Twelve
