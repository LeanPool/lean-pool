/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.MohrMascheroni.States

/-!
# The computations for the centre, the next three states

Each file checks three of the nine states of `centerTwo`, to keep the memory of the kernel low.
-/

public section

namespace MohrMascheroni

theorem center_avoids_two : ((centerTwo.drop 3).take 3).all (avoids origin) = true := by
  decide +kernel

end MohrMascheroni
