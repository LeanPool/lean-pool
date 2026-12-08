/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallMuPhi.Checker

/-!
# Kernel replay of a segment of the fixed-point certificate
-/

@[expose] public section

namespace TernaryGoldbach.Prelim.SmallMuPhi

theorem w_72 : walkS 72000 6431867814092512085 1000 = some 6438749327307107183 := by decide +kernel

theorem w_73 : walkS 73000 6438749327307107183 1000 = some 6445466504056148119 := by decide +kernel

theorem w_74 : walkS 74000 6445466504056148119 1000 = some 6452224576218461304 := by decide +kernel

theorem w_75 : walkS 75000 6452224576218461304 1000 = some 6458824552463683005 := by decide +kernel

theorem w_76 : walkS 76000 6458824552463683005 1000 = some 6465300609816709405 := by decide +kernel

theorem w_77 : walkS 77000 6465300609816709405 1000 = some 6471841139871762510 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
