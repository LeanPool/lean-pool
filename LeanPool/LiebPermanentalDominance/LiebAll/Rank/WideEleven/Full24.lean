/-
Copyright (c) 2026 Dmitriy Kunisky. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dmitriy Kunisky
-/
module

public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WideEleven.Full24.Choices0To1
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WideEleven.Full24.Choices2To3
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WideEleven.Full24.Choices4To5
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WideEleven.Full24.Choices6To7
public import LeanPool.LiebPermanentalDominance.LiebAll.Rank.WideEleven.Full24.Choices8To9

/-! # Full-strip check at width 24 and rank ten -/

public section

namespace LiebAll.Rank

theorem full_10_24 : fullCheck 24 10 10 = true := by
  apply fullCheck_of_firstChoices (by decide) (by decide)
  exact (@checkOffsets_append (firstChoice 24 10 10) 0 2 8
      width24Choice0To1
      (@checkOffsets_append (firstChoice 24 10 10) 2 2 6
        width24Choice2To3
        (@checkOffsets_append (firstChoice 24 10 10) 4 2 4
          width24Choice4To5
          (@checkOffsets_append (firstChoice 24 10 10) 6 2 2
            width24Choice6To7
            width24Choice8To9))))

end LiebAll.Rank
