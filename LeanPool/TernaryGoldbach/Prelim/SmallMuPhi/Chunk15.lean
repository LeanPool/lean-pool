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

theorem w_90 : walkS 90000 6543300288098367874 1000 = some 6548840125776438597 := by decide +kernel

theorem w_91 : walkS 91000 6548840125776438597 1000 = some 6554342880406220611 := by decide +kernel

theorem w_92 : walkS 92000 6554342880406220611 1000 = some 6559769985549341371 := by decide +kernel

theorem w_93 : walkS 93000 6559769985549341371 1000 = some 6565107079631088609 := by decide +kernel

theorem w_94 : walkS 94000 6565107079631088609 1000 = some 6570360604802795689 := by decide +kernel

theorem w_95 : walkS 95000 6570360604802795689 1000 = some 6575578320490708140 := by decide +kernel

end TernaryGoldbach.Prelim.SmallMuPhi
