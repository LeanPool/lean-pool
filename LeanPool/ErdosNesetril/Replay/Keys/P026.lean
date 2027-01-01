/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008

public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 6 active vertices and adjacency mask 6015. -/
noncomputable def group6Mask6015 : List PatternKey := [⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6015, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 0, 0, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 0, 1,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015,
    0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 0, 3, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 6015, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6015, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 4, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 6015, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 0, 4, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 5,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 6015, 0, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015,
    0, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 8, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 0, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6015, 0, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 8, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 6015, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 0, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 10, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6015, 0, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 0, 10,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 1, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6015, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 1, 1, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 2,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015,
    1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 3, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 6015, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6015, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0, 0]⟩,
    ⟨6, 6015, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 5,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015,
    1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 6, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6015, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 6, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 1, 6, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 8,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015,
    1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 9, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6015, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 10, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 1, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015,
    1, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 1, 12, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 1,
    12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 3, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6015, 3, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 4, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 3, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 4,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015,
    3, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 5, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6015, 3, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 3, 8, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 3, 9,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 3, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015,
    3, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 3, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 3, 10, #[0, 0,
    1, 0, 0, 0]⟩, ⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 4, 4,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015,
    4, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 4, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 4, 5, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 4, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6015, 4, 5, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 8, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 6015, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6015, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 9,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015,
    4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 4, 10, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 4, 10, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 6015, 4, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 4, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 4,
    10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 5, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 5, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    6015, 5, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 5, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 5, 6,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 6, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015,
    5, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 5, 8, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6015, 5, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 5, 9, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6015, 5, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5,
    10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 5, 10, #[0, 0, 0,
    1, 0, 0]⟩, ⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6015, 5, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 5, 12,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 5, 12, #[0, 0, 0, 1,
    0, 0]⟩, ⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6015, 5, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 8, 8, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0, 0
    ]⟩, ⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 8,
    9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 8, 9, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 8, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6015, 8, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 8, 10, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 8, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 8, 10, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6015, 8, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6015, 8, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015,
    8, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 9, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨
    6, 6015, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 10,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 9, 10, #[0, 0, 0, 0,
    1, 0]⟩, ⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    6015, 9, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 10, 10,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 10, 10, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨
    6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 10,
    12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6015, 10, 12, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0]
    ⟩, ⟨6, 6015, 10, 12, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_6015_valid : ∀ k ∈ group6Mask6015, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6015 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions138 ReplayCompact.Counts6.actionsOK138 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14051. -/
noncomputable def v14051 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 0 ⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14052. -/
noncomputable def v14052 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 1 ⟨6, 6015, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14053. -/
noncomputable def v14053 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 2 ⟨6, 6015, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14054. -/
noncomputable def v14054 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 3 ⟨6, 6015, 0, 0, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14055. -/
noncomputable def v14055 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 4 ⟨6, 6015, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14056. -/
noncomputable def v14056 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 5 ⟨6, 6015, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14057. -/
noncomputable def v14057 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 6 ⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14058. -/
noncomputable def v14058 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 7 ⟨6, 6015, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14059. -/
noncomputable def v14059 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 8 ⟨6, 6015, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14060. -/
noncomputable def v14060 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 9 ⟨6, 6015, 0, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14061. -/
noncomputable def v14061 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 10 ⟨6, 6015, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14062. -/
noncomputable def v14062 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 11 ⟨6, 6015, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14063. -/
noncomputable def v14063 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 12 ⟨6, 6015, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14064. -/
noncomputable def v14064 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 13 ⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14065. -/
noncomputable def v14065 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 14 ⟨6, 6015, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14066. -/
noncomputable def v14066 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 15 ⟨6, 6015, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14067. -/
noncomputable def v14067 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 16 ⟨6, 6015, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14068. -/
noncomputable def v14068 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 17 ⟨6, 6015, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14069. -/
noncomputable def v14069 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 18 ⟨6, 6015, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14070. -/
noncomputable def v14070 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 19 ⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14071. -/
noncomputable def v14071 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 20 ⟨6, 6015, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14072. -/
noncomputable def v14072 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 21 ⟨6, 6015, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14073. -/
noncomputable def v14073 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 22 ⟨6, 6015, 0, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14074. -/
noncomputable def v14074 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 23 ⟨6, 6015, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14075. -/
noncomputable def v14075 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 24 ⟨6, 6015, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14076. -/
noncomputable def v14076 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 25 ⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14077. -/
noncomputable def v14077 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 26 ⟨6, 6015, 0, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14078. -/
noncomputable def v14078 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 27 ⟨6, 6015, 0, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14079. -/
noncomputable def v14079 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 28 ⟨6, 6015, 0, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14080. -/
noncomputable def v14080 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 29 ⟨6, 6015, 0, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14081. -/
noncomputable def v14081 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 30 ⟨6, 6015, 0, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14082. -/
noncomputable def v14082 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 31 ⟨6, 6015, 0, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14083. -/
noncomputable def v14083 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 32 ⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14084. -/
noncomputable def v14084 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 33 ⟨6, 6015, 0, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14085. -/
noncomputable def v14085 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 34 ⟨6, 6015, 0, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14086. -/
noncomputable def v14086 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 35 ⟨6, 6015, 0, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14087. -/
noncomputable def v14087 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 36 ⟨6, 6015, 0, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14088. -/
noncomputable def v14088 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 37 ⟨6, 6015, 0, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14089. -/
noncomputable def v14089 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 38 ⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14090. -/
noncomputable def v14090 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 39 ⟨6, 6015, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14091. -/
noncomputable def v14091 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 40 ⟨6, 6015, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14092. -/
noncomputable def v14092 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 41 ⟨6, 6015, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14093. -/
noncomputable def v14093 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 42 ⟨6, 6015, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14094. -/
noncomputable def v14094 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 43 ⟨6, 6015, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14095. -/
noncomputable def v14095 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 44 ⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14096. -/
noncomputable def v14096 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 45 ⟨6, 6015, 0, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14097. -/
noncomputable def v14097 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 46 ⟨6, 6015, 0, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14098. -/
noncomputable def v14098 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 47 ⟨6, 6015, 0, 10, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14099. -/
noncomputable def v14099 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 48 ⟨6, 6015, 0, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14100. -/
noncomputable def v14100 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 49 ⟨6, 6015, 0, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14101. -/
noncomputable def v14101 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 50 ⟨6, 6015, 0, 10, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14102. -/
noncomputable def v14102 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 51 ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14103. -/
noncomputable def v14103 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 52 ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14104. -/
noncomputable def v14104 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 53 ⟨6, 6015, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14105. -/
noncomputable def v14105 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 54 ⟨6, 6015, 1, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14106. -/
noncomputable def v14106 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 55 ⟨6, 6015, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14107. -/
noncomputable def v14107 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 56 ⟨6, 6015, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14108. -/
noncomputable def v14108 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 57 ⟨6, 6015, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14109. -/
noncomputable def v14109 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 58 ⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14110. -/
noncomputable def v14110 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 59 ⟨6, 6015, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14111. -/
noncomputable def v14111 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 60 ⟨6, 6015, 1, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14112. -/
noncomputable def v14112 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 61 ⟨6, 6015, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14113. -/
noncomputable def v14113 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 62 ⟨6, 6015, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14114. -/
noncomputable def v14114 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 63 ⟨6, 6015, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14115. -/
noncomputable def v14115 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 64 ⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14116. -/
noncomputable def v14116 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 65 ⟨6, 6015, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14117. -/
noncomputable def v14117 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 66 ⟨6, 6015, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14118. -/
noncomputable def v14118 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 67 ⟨6, 6015, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14119. -/
noncomputable def v14119 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 68 ⟨6, 6015, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14120. -/
noncomputable def v14120 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 69 ⟨6, 6015, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14121. -/
noncomputable def v14121 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 70 ⟨6, 6015, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14122. -/
noncomputable def v14122 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 71 ⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14123. -/
noncomputable def v14123 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 72 ⟨6, 6015, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14124. -/
noncomputable def v14124 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 73 ⟨6, 6015, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14125. -/
noncomputable def v14125 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 74 ⟨6, 6015, 1, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14126. -/
noncomputable def v14126 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 75 ⟨6, 6015, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14127. -/
noncomputable def v14127 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 76 ⟨6, 6015, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14128. -/
noncomputable def v14128 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 77 ⟨6, 6015, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14129. -/
noncomputable def v14129 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 78 ⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14130. -/
noncomputable def v14130 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 79 ⟨6, 6015, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14131. -/
noncomputable def v14131 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 80 ⟨6, 6015, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14132. -/
noncomputable def v14132 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 81 ⟨6, 6015, 1, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14133. -/
noncomputable def v14133 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 82 ⟨6, 6015, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14134. -/
noncomputable def v14134 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 83 ⟨6, 6015, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14135. -/
noncomputable def v14135 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 84 ⟨6, 6015, 1, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14136. -/
noncomputable def v14136 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 85 ⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14137. -/
noncomputable def v14137 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 86 ⟨6, 6015, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14138. -/
noncomputable def v14138 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 87 ⟨6, 6015, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14139. -/
noncomputable def v14139 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 88 ⟨6, 6015, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14140. -/
noncomputable def v14140 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 89 ⟨6, 6015, 1, 6, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14141. -/
noncomputable def v14141 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 90 ⟨6, 6015, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14142. -/
noncomputable def v14142 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 91 ⟨6, 6015, 1, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14143. -/
noncomputable def v14143 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 92 ⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14144. -/
noncomputable def v14144 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 93 ⟨6, 6015, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14145. -/
noncomputable def v14145 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 94 ⟨6, 6015, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14146. -/
noncomputable def v14146 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 95 ⟨6, 6015, 1, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14147. -/
noncomputable def v14147 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 96 ⟨6, 6015, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14148. -/
noncomputable def v14148 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 97 ⟨6, 6015, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14149. -/
noncomputable def v14149 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 98 ⟨6, 6015, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14150. -/
noncomputable def v14150 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 99 ⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14151. -/
noncomputable def v14151 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 100 ⟨6, 6015, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14152. -/
noncomputable def v14152 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 101 ⟨6, 6015, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14153. -/
noncomputable def v14153 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 102 ⟨6, 6015, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14154. -/
noncomputable def v14154 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 103 ⟨6, 6015, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14155. -/
noncomputable def v14155 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 104 ⟨6, 6015, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14156. -/
noncomputable def v14156 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 105 ⟨6, 6015, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14157. -/
noncomputable def v14157 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 106 ⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14158. -/
noncomputable def v14158 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 107 ⟨6, 6015, 1, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14159. -/
noncomputable def v14159 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 108 ⟨6, 6015, 1, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14160. -/
noncomputable def v14160 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 109 ⟨6, 6015, 1, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14161. -/
noncomputable def v14161 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 110 ⟨6, 6015, 1, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14162. -/
noncomputable def v14162 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 111 ⟨6, 6015, 1, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14163. -/
noncomputable def v14163 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 112 ⟨6, 6015, 1, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14164. -/
noncomputable def v14164 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 113 ⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14165. -/
noncomputable def v14165 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 114 ⟨6, 6015, 1, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14166. -/
noncomputable def v14166 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 115 ⟨6, 6015, 1, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14167. -/
noncomputable def v14167 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 116 ⟨6, 6015, 1, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14168. -/
noncomputable def v14168 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 117 ⟨6, 6015, 1, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14169. -/
noncomputable def v14169 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 118 ⟨6, 6015, 1, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14170. -/
noncomputable def v14170 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 119 ⟨6, 6015, 1, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14171. -/
noncomputable def v14171 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 120 ⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14172. -/
noncomputable def v14172 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 121 ⟨6, 6015, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14173. -/
noncomputable def v14173 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 122 ⟨6, 6015, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14174. -/
noncomputable def v14174 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 123 ⟨6, 6015, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14175. -/
noncomputable def v14175 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 124 ⟨6, 6015, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14176. -/
noncomputable def v14176 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 125 ⟨6, 6015, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14177. -/
noncomputable def v14177 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 126 ⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14178. -/
noncomputable def v14178 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 127 ⟨6, 6015, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14179. -/
noncomputable def v14179 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 128 ⟨6, 6015, 3, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14180. -/
noncomputable def v14180 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 129 ⟨6, 6015, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14181. -/
noncomputable def v14181 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 130 ⟨6, 6015, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14182. -/
noncomputable def v14182 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 131 ⟨6, 6015, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14183. -/
noncomputable def v14183 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 132 ⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14184. -/
noncomputable def v14184 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 133 ⟨6, 6015, 3, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14185. -/
noncomputable def v14185 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 134 ⟨6, 6015, 3, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14186. -/
noncomputable def v14186 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 135 ⟨6, 6015, 3, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14187. -/
noncomputable def v14187 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 136 ⟨6, 6015, 3, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14188. -/
noncomputable def v14188 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 137 ⟨6, 6015, 3, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14189. -/
noncomputable def v14189 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 138 ⟨6, 6015, 3, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14190. -/
noncomputable def v14190 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 139 ⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14191. -/
noncomputable def v14191 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 140 ⟨6, 6015, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14192. -/
noncomputable def v14192 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 141 ⟨6, 6015, 3, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14193. -/
noncomputable def v14193 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 142 ⟨6, 6015, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14194. -/
noncomputable def v14194 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 143 ⟨6, 6015, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14195. -/
noncomputable def v14195 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 144 ⟨6, 6015, 3, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14196. -/
noncomputable def v14196 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 145 ⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14197. -/
noncomputable def v14197 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 146 ⟨6, 6015, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14198. -/
noncomputable def v14198 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 147 ⟨6, 6015, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14199. -/
noncomputable def v14199 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 148 ⟨6, 6015, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14200. -/
noncomputable def v14200 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 149 ⟨6, 6015, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14201. -/
noncomputable def v14201 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 150 ⟨6, 6015, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14202. -/
noncomputable def v14202 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 151 ⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14203. -/
noncomputable def v14203 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 152 ⟨6, 6015, 3, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14204. -/
noncomputable def v14204 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 153 ⟨6, 6015, 3, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14205. -/
noncomputable def v14205 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 154 ⟨6, 6015, 3, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14206. -/
noncomputable def v14206 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 155 ⟨6, 6015, 3, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14207. -/
noncomputable def v14207 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 156 ⟨6, 6015, 3, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14208. -/
noncomputable def v14208 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 157 ⟨6, 6015, 3, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14209. -/
noncomputable def v14209 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 158 ⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14210. -/
noncomputable def v14210 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 159 ⟨6, 6015, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14211. -/
noncomputable def v14211 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 160 ⟨6, 6015, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14212. -/
noncomputable def v14212 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 161 ⟨6, 6015, 4, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14213. -/
noncomputable def v14213 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 162 ⟨6, 6015, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14214. -/
noncomputable def v14214 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 163 ⟨6, 6015, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14215. -/
noncomputable def v14215 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 164 ⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14216. -/
noncomputable def v14216 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 165 ⟨6, 6015, 4, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14217. -/
noncomputable def v14217 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 166 ⟨6, 6015, 4, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14218. -/
noncomputable def v14218 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 167 ⟨6, 6015, 4, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14219. -/
noncomputable def v14219 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 168 ⟨6, 6015, 4, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14220. -/
noncomputable def v14220 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 169 ⟨6, 6015, 4, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14221. -/
noncomputable def v14221 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 170 ⟨6, 6015, 4, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14222. -/
noncomputable def v14222 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 171 ⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14223. -/
noncomputable def v14223 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 172 ⟨6, 6015, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14224. -/
noncomputable def v14224 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 173 ⟨6, 6015, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14225. -/
noncomputable def v14225 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 174 ⟨6, 6015, 4, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14226. -/
noncomputable def v14226 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 175 ⟨6, 6015, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14227. -/
noncomputable def v14227 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 176 ⟨6, 6015, 4, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14228. -/
noncomputable def v14228 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 177 ⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14229. -/
noncomputable def v14229 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 178 ⟨6, 6015, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14230. -/
noncomputable def v14230 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 179 ⟨6, 6015, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14231. -/
noncomputable def v14231 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 180 ⟨6, 6015, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14232. -/
noncomputable def v14232 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 181 ⟨6, 6015, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14233. -/
noncomputable def v14233 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 182 ⟨6, 6015, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14234. -/
noncomputable def v14234 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 183 ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14235. -/
noncomputable def v14235 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 184 ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14236. -/
noncomputable def v14236 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 185 ⟨6, 6015, 4, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14237. -/
noncomputable def v14237 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 186 ⟨6, 6015, 4, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14238. -/
noncomputable def v14238 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 187 ⟨6, 6015, 4, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14239. -/
noncomputable def v14239 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 188 ⟨6, 6015, 4, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14240. -/
noncomputable def v14240 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 189 ⟨6, 6015, 4, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14241. -/
noncomputable def v14241 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 190 ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14242. -/
noncomputable def v14242 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 191 ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14243. -/
noncomputable def v14243 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 192 ⟨6, 6015, 5, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14244. -/
noncomputable def v14244 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 193 ⟨6, 6015, 5, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14245. -/
noncomputable def v14245 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 194 ⟨6, 6015, 5, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14246. -/
noncomputable def v14246 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 195 ⟨6, 6015, 5, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14247. -/
noncomputable def v14247 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 196 ⟨6, 6015, 5, 5, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14248. -/
noncomputable def v14248 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 197 ⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14249. -/
noncomputable def v14249 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 198 ⟨6, 6015, 5, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14250. -/
noncomputable def v14250 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 199 ⟨6, 6015, 5, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14251. -/
noncomputable def v14251 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 200 ⟨6, 6015, 5, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14252. -/
noncomputable def v14252 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 201 ⟨6, 6015, 5, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14253. -/
noncomputable def v14253 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 202 ⟨6, 6015, 5, 6, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14254. -/
noncomputable def v14254 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 203 ⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14255. -/
noncomputable def v14255 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 204 ⟨6, 6015, 5, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14256. -/
noncomputable def v14256 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 205 ⟨6, 6015, 5, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14257. -/
noncomputable def v14257 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 206 ⟨6, 6015, 5, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14258. -/
noncomputable def v14258 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 207 ⟨6, 6015, 5, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14259. -/
noncomputable def v14259 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 208 ⟨6, 6015, 5, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14260. -/
noncomputable def v14260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 209 ⟨6, 6015, 5, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14261. -/
noncomputable def v14261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 210 ⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14262. -/
noncomputable def v14262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 211 ⟨6, 6015, 5, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14263. -/
noncomputable def v14263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 212 ⟨6, 6015, 5, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14264. -/
noncomputable def v14264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 213 ⟨6, 6015, 5, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14265. -/
noncomputable def v14265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 214 ⟨6, 6015, 5, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14266. -/
noncomputable def v14266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 215 ⟨6, 6015, 5, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14267. -/
noncomputable def v14267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 216 ⟨6, 6015, 5, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14268. -/
noncomputable def v14268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 217 ⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14269. -/
noncomputable def v14269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 218 ⟨6, 6015, 5, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14270. -/
noncomputable def v14270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 219 ⟨6, 6015, 5, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14271. -/
noncomputable def v14271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 220 ⟨6, 6015, 5, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14272. -/
noncomputable def v14272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 221 ⟨6, 6015, 5, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14273. -/
noncomputable def v14273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 222 ⟨6, 6015, 5, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14274. -/
noncomputable def v14274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 223 ⟨6, 6015, 5, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14275. -/
noncomputable def v14275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 224 ⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14276. -/
noncomputable def v14276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 225 ⟨6, 6015, 5, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14277. -/
noncomputable def v14277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 226 ⟨6, 6015, 5, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14278. -/
noncomputable def v14278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 227 ⟨6, 6015, 5, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14279. -/
noncomputable def v14279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 228 ⟨6, 6015, 5, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14280. -/
noncomputable def v14280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 229 ⟨6, 6015, 5, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14281. -/
noncomputable def v14281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 230 ⟨6, 6015, 5, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14282. -/
noncomputable def v14282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 231 ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14283. -/
noncomputable def v14283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 232 ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14284. -/
noncomputable def v14284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 233 ⟨6, 6015, 8, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14285. -/
noncomputable def v14285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 234 ⟨6, 6015, 8, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14286. -/
noncomputable def v14286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 235 ⟨6, 6015, 8, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14287. -/
noncomputable def v14287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 236 ⟨6, 6015, 8, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14288. -/
noncomputable def v14288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 237 ⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14289. -/
noncomputable def v14289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 238 ⟨6, 6015, 8, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14290. -/
noncomputable def v14290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 239 ⟨6, 6015, 8, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14291. -/
noncomputable def v14291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 240 ⟨6, 6015, 8, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14292. -/
noncomputable def v14292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 241 ⟨6, 6015, 8, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14293. -/
noncomputable def v14293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 242 ⟨6, 6015, 8, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14294. -/
noncomputable def v14294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 243 ⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14295. -/
noncomputable def v14295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 244 ⟨6, 6015, 8, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14296. -/
noncomputable def v14296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 245 ⟨6, 6015, 8, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14297. -/
noncomputable def v14297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 246 ⟨6, 6015, 8, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14298. -/
noncomputable def v14298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 247 ⟨6, 6015, 8, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14299. -/
noncomputable def v14299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 248 ⟨6, 6015, 8, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14300. -/
noncomputable def v14300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 249 ⟨6, 6015, 8, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14301. -/
noncomputable def v14301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 250 ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14302. -/
noncomputable def v14302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 251 ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14303. -/
noncomputable def v14303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 252 ⟨6, 6015, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14304. -/
noncomputable def v14304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 253 ⟨6, 6015, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14305. -/
noncomputable def v14305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 254 ⟨6, 6015, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14306. -/
noncomputable def v14306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 255 ⟨6, 6015, 9, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14307. -/
noncomputable def v14307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 256 ⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14308. -/
noncomputable def v14308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 257 ⟨6, 6015, 9, 10, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14309. -/
noncomputable def v14309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 258 ⟨6, 6015, 9, 10, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14310. -/
noncomputable def v14310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 259 ⟨6, 6015, 9, 10, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14311. -/
noncomputable def v14311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 260 ⟨6, 6015, 9, 10, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14312. -/
noncomputable def v14312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 261 ⟨6, 6015, 9, 10, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14313. -/
noncomputable def v14313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 262 ⟨6, 6015, 9, 10, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14314. -/
noncomputable def v14314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 263 ⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14315. -/
noncomputable def v14315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 264 ⟨6, 6015, 10, 10, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14316. -/
noncomputable def v14316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 265 ⟨6, 6015, 10, 10, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14317. -/
noncomputable def v14317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 266 ⟨6, 6015, 10, 10, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14318. -/
noncomputable def v14318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 267 ⟨6, 6015, 10, 10, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14319. -/
noncomputable def v14319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 268 ⟨6, 6015, 10, 10, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14320. -/
noncomputable def v14320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 269 ⟨6, 6015, 10, 10, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14321. -/
noncomputable def v14321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 270 ⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14322. -/
noncomputable def v14322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 271 ⟨6, 6015, 10, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14323. -/
noncomputable def v14323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 272 ⟨6, 6015, 10, 12, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14324. -/
noncomputable def v14324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 273 ⟨6, 6015, 10, 12, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14325. -/
noncomputable def v14325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 274 ⟨6, 6015, 10, 12, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14326. -/
noncomputable def v14326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6015 group6_6015_valid 275 ⟨6, 6015, 10, 12, #[1, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 6142. -/
noncomputable def group6Mask6142 : List PatternKey := [⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6142, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 1, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 6142, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 2,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142,
    1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 4, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 6142, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6142, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 5, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 6,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142,
    1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6142, 1, 8, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6142, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6142, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 9, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6142, 1, 9, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 1,
    12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 1, 12, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 6142, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6142, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 4, 4, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6142, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 4, 8,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6142, 4, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142,
    4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6142, 4, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6142, 4, 9, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6142, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6142, 9, 9, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0, 1]
    ⟩, ⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6142,
    9, 10, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_6142_valid : ∀ k ∈ group6Mask6142, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6142 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions139 ReplayCompact.Counts6.actionsOK139 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14327. -/
noncomputable def v14327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 0 ⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14328. -/
noncomputable def v14328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 1 ⟨6, 6142, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14329. -/
noncomputable def v14329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 2 ⟨6, 6142, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14330. -/
noncomputable def v14330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 3 ⟨6, 6142, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14331. -/
noncomputable def v14331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 4 ⟨6, 6142, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14332. -/
noncomputable def v14332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 5 ⟨6, 6142, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14333. -/
noncomputable def v14333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 6 ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14334. -/
noncomputable def v14334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 7 ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14335. -/
noncomputable def v14335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 8 ⟨6, 6142, 1, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14336. -/
noncomputable def v14336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 9 ⟨6, 6142, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14337. -/
noncomputable def v14337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 10 ⟨6, 6142, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14338. -/
noncomputable def v14338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 11 ⟨6, 6142, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14339. -/
noncomputable def v14339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 12 ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14340. -/
noncomputable def v14340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 13 ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14341. -/
noncomputable def v14341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 14 ⟨6, 6142, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14342. -/
noncomputable def v14342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 15 ⟨6, 6142, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14343. -/
noncomputable def v14343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 16 ⟨6, 6142, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14344. -/
noncomputable def v14344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 17 ⟨6, 6142, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14345. -/
noncomputable def v14345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 18 ⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14346. -/
noncomputable def v14346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 19 ⟨6, 6142, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14347. -/
noncomputable def v14347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 20 ⟨6, 6142, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14348. -/
noncomputable def v14348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 21 ⟨6, 6142, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14349. -/
noncomputable def v14349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 22 ⟨6, 6142, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14350. -/
noncomputable def v14350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 23 ⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14351. -/
noncomputable def v14351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 24 ⟨6, 6142, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14352. -/
noncomputable def v14352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 25 ⟨6, 6142, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14353. -/
noncomputable def v14353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 26 ⟨6, 6142, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14354. -/
noncomputable def v14354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 27 ⟨6, 6142, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14355. -/
noncomputable def v14355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 28 ⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14356. -/
noncomputable def v14356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 29 ⟨6, 6142, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14357. -/
noncomputable def v14357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 30 ⟨6, 6142, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14358. -/
noncomputable def v14358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 31 ⟨6, 6142, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14359. -/
noncomputable def v14359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 32 ⟨6, 6142, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14360. -/
noncomputable def v14360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 33 ⟨6, 6142, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14361. -/
noncomputable def v14361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 34 ⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14362. -/
noncomputable def v14362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 35 ⟨6, 6142, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14363. -/
noncomputable def v14363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 36 ⟨6, 6142, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14364. -/
noncomputable def v14364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 37 ⟨6, 6142, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14365. -/
noncomputable def v14365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 38 ⟨6, 6142, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14366. -/
noncomputable def v14366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 39 ⟨6, 6142, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14367. -/
noncomputable def v14367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 40 ⟨6, 6142, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14368. -/
noncomputable def v14368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 41 ⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14369. -/
noncomputable def v14369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 42 ⟨6, 6142, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14370. -/
noncomputable def v14370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 43 ⟨6, 6142, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14371. -/
noncomputable def v14371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 44 ⟨6, 6142, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14372. -/
noncomputable def v14372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 45 ⟨6, 6142, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14373. -/
noncomputable def v14373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 46 ⟨6, 6142, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14374. -/
noncomputable def v14374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 47 ⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14375. -/
noncomputable def v14375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 48 ⟨6, 6142, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14376. -/
noncomputable def v14376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 49 ⟨6, 6142, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14377. -/
noncomputable def v14377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 50 ⟨6, 6142, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14378. -/
noncomputable def v14378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 51 ⟨6, 6142, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14379. -/
noncomputable def v14379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 52 ⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14380. -/
noncomputable def v14380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 53 ⟨6, 6142, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14381. -/
noncomputable def v14381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 54 ⟨6, 6142, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14382. -/
noncomputable def v14382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 55 ⟨6, 6142, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14383. -/
noncomputable def v14383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 56 ⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14384. -/
noncomputable def v14384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 57 ⟨6, 6142, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14385. -/
noncomputable def v14385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 58 ⟨6, 6142, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14386. -/
noncomputable def v14386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 59 ⟨6, 6142, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14387. -/
noncomputable def v14387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 60 ⟨6, 6142, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14388. -/
noncomputable def v14388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 61 ⟨6, 6142, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14389. -/
noncomputable def v14389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 62 ⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14390. -/
noncomputable def v14390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 63 ⟨6, 6142, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14391. -/
noncomputable def v14391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 64 ⟨6, 6142, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14392. -/
noncomputable def v14392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 65 ⟨6, 6142, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14393. -/
noncomputable def v14393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 66 ⟨6, 6142, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14394. -/
noncomputable def v14394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 67 ⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14395. -/
noncomputable def v14395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 68 ⟨6, 6142, 9, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14396. -/
noncomputable def v14396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 69 ⟨6, 6142, 9, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14397. -/
noncomputable def v14397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 70 ⟨6, 6142, 9, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14398. -/
noncomputable def v14398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6142 group6_6142_valid 71 ⟨6, 6142, 9, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 6143. -/
noncomputable def group6Mask6143 : List PatternKey := [⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6143, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 6143, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 0, 1,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 0, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143,
    0, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 0, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 0, 9, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 0, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6143, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 1, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 1,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6143,
    1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 4, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6143, 1, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 4, #[1,
    0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 5,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6143, 1, 6, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6143,
    1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 8, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    6143, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 12, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    6143, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 1, 12,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 4, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143,
    4, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 4, 8, #[0, 0, 0,
    0, 0, 1]⟩, ⟨6, 6143, 4, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 4, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6143, 4, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 4, 9, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6143, 4, 9, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143, 9, 9,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6143,
    9, 10, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6143, 9, 10, #[0, 0,
    1, 0, 0, 0]⟩, ⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_6143_valid : ∀ k ∈ group6Mask6143, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6143 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions140 ReplayCompact.Counts6.actionsOK140 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14399. -/
noncomputable def v14399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 0 ⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14400. -/
noncomputable def v14400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 1 ⟨6, 6143, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14401. -/
noncomputable def v14401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 2 ⟨6, 6143, 0, 0, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14402. -/
noncomputable def v14402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 3 ⟨6, 6143, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14403. -/
noncomputable def v14403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 4 ⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14404. -/
noncomputable def v14404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 5 ⟨6, 6143, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14405. -/
noncomputable def v14405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 6 ⟨6, 6143, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14406. -/
noncomputable def v14406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 7 ⟨6, 6143, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14407. -/
noncomputable def v14407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 8 ⟨6, 6143, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14408. -/
noncomputable def v14408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 9 ⟨6, 6143, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14409. -/
noncomputable def v14409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 10 ⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14410. -/
noncomputable def v14410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 11 ⟨6, 6143, 0, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14411. -/
noncomputable def v14411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 12 ⟨6, 6143, 0, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14412. -/
noncomputable def v14412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 13 ⟨6, 6143, 0, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14413. -/
noncomputable def v14413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 14 ⟨6, 6143, 0, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14414. -/
noncomputable def v14414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 15 ⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14415. -/
noncomputable def v14415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 16 ⟨6, 6143, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14416. -/
noncomputable def v14416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 17 ⟨6, 6143, 0, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14417. -/
noncomputable def v14417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 18 ⟨6, 6143, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14418. -/
noncomputable def v14418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 19 ⟨6, 6143, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14419. -/
noncomputable def v14419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 20 ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14420. -/
noncomputable def v14420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 21 ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14421. -/
noncomputable def v14421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 22 ⟨6, 6143, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14422. -/
noncomputable def v14422 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 23 ⟨6, 6143, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14423. -/
noncomputable def v14423 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 24 ⟨6, 6143, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14424. -/
noncomputable def v14424 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 25 ⟨6, 6143, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14425. -/
noncomputable def v14425 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 26 ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14426. -/
noncomputable def v14426 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 27 ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14427. -/
noncomputable def v14427 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 28 ⟨6, 6143, 1, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14428. -/
noncomputable def v14428 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 29 ⟨6, 6143, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14429. -/
noncomputable def v14429 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 30 ⟨6, 6143, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14430. -/
noncomputable def v14430 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 31 ⟨6, 6143, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14431. -/
noncomputable def v14431 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 32 ⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14432. -/
noncomputable def v14432 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 33 ⟨6, 6143, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14433. -/
noncomputable def v14433 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 34 ⟨6, 6143, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14434. -/
noncomputable def v14434 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 35 ⟨6, 6143, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14435. -/
noncomputable def v14435 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 36 ⟨6, 6143, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14436. -/
noncomputable def v14436 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 37 ⟨6, 6143, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14437. -/
noncomputable def v14437 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 38 ⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14438. -/
noncomputable def v14438 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 39 ⟨6, 6143, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14439. -/
noncomputable def v14439 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 40 ⟨6, 6143, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14440. -/
noncomputable def v14440 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 41 ⟨6, 6143, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14441. -/
noncomputable def v14441 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 42 ⟨6, 6143, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14442. -/
noncomputable def v14442 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 43 ⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14443. -/
noncomputable def v14443 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 44 ⟨6, 6143, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14444. -/
noncomputable def v14444 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 45 ⟨6, 6143, 1, 6, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14445. -/
noncomputable def v14445 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 46 ⟨6, 6143, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14446. -/
noncomputable def v14446 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 47 ⟨6, 6143, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14447. -/
noncomputable def v14447 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 48 ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14448. -/
noncomputable def v14448 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 49 ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14449. -/
noncomputable def v14449 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 50 ⟨6, 6143, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14450. -/
noncomputable def v14450 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 51 ⟨6, 6143, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14451. -/
noncomputable def v14451 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 52 ⟨6, 6143, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14452. -/
noncomputable def v14452 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 53 ⟨6, 6143, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14453. -/
noncomputable def v14453 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 54 ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14454. -/
noncomputable def v14454 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 55 ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14455. -/
noncomputable def v14455 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 56 ⟨6, 6143, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14456. -/
noncomputable def v14456 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 57 ⟨6, 6143, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14457. -/
noncomputable def v14457 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 58 ⟨6, 6143, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14458. -/
noncomputable def v14458 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 59 ⟨6, 6143, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14459. -/
noncomputable def v14459 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 60 ⟨6, 6143, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14460. -/
noncomputable def v14460 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 61 ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14461. -/
noncomputable def v14461 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 62 ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14462. -/
noncomputable def v14462 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 63 ⟨6, 6143, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14463. -/
noncomputable def v14463 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 64 ⟨6, 6143, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14464. -/
noncomputable def v14464 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 65 ⟨6, 6143, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14465. -/
noncomputable def v14465 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 66 ⟨6, 6143, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14466. -/
noncomputable def v14466 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 67 ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14467. -/
noncomputable def v14467 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 68 ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14468. -/
noncomputable def v14468 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 69 ⟨6, 6143, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14469. -/
noncomputable def v14469 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 70 ⟨6, 6143, 4, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14470. -/
noncomputable def v14470 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 71 ⟨6, 6143, 4, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14471. -/
noncomputable def v14471 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 72 ⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14472. -/
noncomputable def v14472 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 73 ⟨6, 6143, 4, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14473. -/
noncomputable def v14473 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 74 ⟨6, 6143, 4, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14474. -/
noncomputable def v14474 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 75 ⟨6, 6143, 4, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14475. -/
noncomputable def v14475 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 76 ⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14476. -/
noncomputable def v14476 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 77 ⟨6, 6143, 4, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14477. -/
noncomputable def v14477 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 78 ⟨6, 6143, 4, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14478. -/
noncomputable def v14478 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 79 ⟨6, 6143, 4, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14479. -/
noncomputable def v14479 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 80 ⟨6, 6143, 4, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14480. -/
noncomputable def v14480 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 81 ⟨6, 6143, 4, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14481. -/
noncomputable def v14481 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 82 ⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14482. -/
noncomputable def v14482 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 83 ⟨6, 6143, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14483. -/
noncomputable def v14483 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 84 ⟨6, 6143, 9, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14484. -/
noncomputable def v14484 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 85 ⟨6, 6143, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14485. -/
noncomputable def v14485 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 86 ⟨6, 6143, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14486. -/
noncomputable def v14486 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 87 ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14487. -/
noncomputable def v14487 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 88 ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14488. -/
noncomputable def v14488 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 89 ⟨6, 6143, 9, 10, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14489. -/
noncomputable def v14489 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 90 ⟨6, 6143, 9, 10, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14490. -/
noncomputable def v14490 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6143 group6_6143_valid 91 ⟨6, 6143, 9, 10, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 6654. -/
noncomputable def group6Mask6654 : List PatternKey := [⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6654, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 1, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 6654, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 2,
    #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6654, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654,
    1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 4, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    6654, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6654, 1, 5, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 8,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 6654, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654,
    1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 11, #[0, 0,
    1, 0, 0, 0]⟩, ⟨6, 6654, 1, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 1,
    12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6654, 1, 12, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨
    6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6654, 11,
    11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6654, 11, 12, #[0, 0,
    0, 0, 0, 1]⟩, ⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_6654_valid : ∀ k ∈ group6Mask6654, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6654 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions141 ReplayCompact.Counts6.actionsOK141 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14491. -/
noncomputable def v14491 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 0 ⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14492. -/
noncomputable def v14492 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 1 ⟨6, 6654, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14493. -/
noncomputable def v14493 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 2 ⟨6, 6654, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14494. -/
noncomputable def v14494 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 3 ⟨6, 6654, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14495. -/
noncomputable def v14495 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 4 ⟨6, 6654, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14496. -/
noncomputable def v14496 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 5 ⟨6, 6654, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14497. -/
noncomputable def v14497 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 6 ⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14498. -/
noncomputable def v14498 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 7 ⟨6, 6654, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14499. -/
noncomputable def v14499 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 8 ⟨6, 6654, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14500. -/
noncomputable def v14500 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 9 ⟨6, 6654, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14501. -/
noncomputable def v14501 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 10 ⟨6, 6654, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14502. -/
noncomputable def v14502 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 11 ⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14503. -/
noncomputable def v14503 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 12 ⟨6, 6654, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14504. -/
noncomputable def v14504 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 13 ⟨6, 6654, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14505. -/
noncomputable def v14505 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 14 ⟨6, 6654, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14506. -/
noncomputable def v14506 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 15 ⟨6, 6654, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14507. -/
noncomputable def v14507 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 16 ⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14508. -/
noncomputable def v14508 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 17 ⟨6, 6654, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14509. -/
noncomputable def v14509 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 18 ⟨6, 6654, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14510. -/
noncomputable def v14510 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 19 ⟨6, 6654, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14511. -/
noncomputable def v14511 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 20 ⟨6, 6654, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14512. -/
noncomputable def v14512 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 21 ⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14513. -/
noncomputable def v14513 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 22 ⟨6, 6654, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14514. -/
noncomputable def v14514 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 23 ⟨6, 6654, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14515. -/
noncomputable def v14515 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 24 ⟨6, 6654, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14516. -/
noncomputable def v14516 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 25 ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14517. -/
noncomputable def v14517 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 26 ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14518. -/
noncomputable def v14518 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 27 ⟨6, 6654, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14519. -/
noncomputable def v14519 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 28 ⟨6, 6654, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14520. -/
noncomputable def v14520 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 29 ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14521. -/
noncomputable def v14521 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 30 ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14522. -/
noncomputable def v14522 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 31 ⟨6, 6654, 1, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14523. -/
noncomputable def v14523 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 32 ⟨6, 6654, 1, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14524. -/
noncomputable def v14524 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 33 ⟨6, 6654, 1, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14525. -/
noncomputable def v14525 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 34 ⟨6, 6654, 1, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14526. -/
noncomputable def v14526 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 35 ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14527. -/
noncomputable def v14527 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 36 ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14528. -/
noncomputable def v14528 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 37 ⟨6, 6654, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14529. -/
noncomputable def v14529 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 38 ⟨6, 6654, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14530. -/
noncomputable def v14530 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 39 ⟨6, 6654, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14531. -/
noncomputable def v14531 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 40 ⟨6, 6654, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14532. -/
noncomputable def v14532 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 41 ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14533. -/
noncomputable def v14533 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 42 ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14534. -/
noncomputable def v14534 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 43 ⟨6, 6654, 11, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14535. -/
noncomputable def v14535 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 44 ⟨6, 6654, 11, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14536. -/
noncomputable def v14536 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 45 ⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14537. -/
noncomputable def v14537 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 46 ⟨6, 6654, 11, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14538. -/
noncomputable def v14538 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6654 group6_6654_valid 47 ⟨6, 6654, 11, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 6655. -/
noncomputable def group6Mask6655 : List PatternKey := [⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6655, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 0, 1, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 0, 1, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 0, 1,
    #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 0, 11, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 0, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6,
    6655, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 1, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 2,
    #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩, ⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655,
    1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 4, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    6655, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 5, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 6655, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 6655, 1, 6,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩, ⟨6, 6655, 1, 8, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655,
    1, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 11, #[0, 0,
    0, 0, 1, 0]⟩, ⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 6655, 1, 11, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 6655, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 1,
    12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 1, 12, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 6655, 1, 12, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    6655, 11, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 11,
    11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 6655, 11, 12, #[0, 0,
    0, 0, 0, 0]⟩, ⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]⟩
    ]
theorem group6_6655_valid : ∀ k ∈ group6Mask6655, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (6655 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions142 ReplayCompact.Counts6.actionsOK142 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14539. -/
noncomputable def v14539 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 0 ⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14540. -/
noncomputable def v14540 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 1 ⟨6, 6655, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14541. -/
noncomputable def v14541 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 2 ⟨6, 6655, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14542. -/
noncomputable def v14542 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 3 ⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14543. -/
noncomputable def v14543 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 4 ⟨6, 6655, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14544. -/
noncomputable def v14544 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 5 ⟨6, 6655, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14545. -/
noncomputable def v14545 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 6 ⟨6, 6655, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14546. -/
noncomputable def v14546 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 7 ⟨6, 6655, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14547. -/
noncomputable def v14547 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 8 ⟨6, 6655, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14548. -/
noncomputable def v14548 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 9 ⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14549. -/
noncomputable def v14549 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 10 ⟨6, 6655, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14550. -/
noncomputable def v14550 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 11 ⟨6, 6655, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14551. -/
noncomputable def v14551 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 12 ⟨6, 6655, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14552. -/
noncomputable def v14552 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 13 ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14553. -/
noncomputable def v14553 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 14 ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14554. -/
noncomputable def v14554 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 15 ⟨6, 6655, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14555. -/
noncomputable def v14555 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 16 ⟨6, 6655, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14556. -/
noncomputable def v14556 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 17 ⟨6, 6655, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14557. -/
noncomputable def v14557 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 18 ⟨6, 6655, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14558. -/
noncomputable def v14558 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 19 ⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14559. -/
noncomputable def v14559 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 20 ⟨6, 6655, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14560. -/
noncomputable def v14560 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 21 ⟨6, 6655, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14561. -/
noncomputable def v14561 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 22 ⟨6, 6655, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14562. -/
noncomputable def v14562 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 23 ⟨6, 6655, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14563. -/
noncomputable def v14563 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 24 ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14564. -/
noncomputable def v14564 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 25 ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14565. -/
noncomputable def v14565 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 26 ⟨6, 6655, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14566. -/
noncomputable def v14566 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 27 ⟨6, 6655, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14567. -/
noncomputable def v14567 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 28 ⟨6, 6655, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14568. -/
noncomputable def v14568 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 29 ⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14569. -/
noncomputable def v14569 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 30 ⟨6, 6655, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14570. -/
noncomputable def v14570 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 31 ⟨6, 6655, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14571. -/
noncomputable def v14571 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 32 ⟨6, 6655, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14572. -/
noncomputable def v14572 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 33 ⟨6, 6655, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14573. -/
noncomputable def v14573 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 34 ⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14574. -/
noncomputable def v14574 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 35 ⟨6, 6655, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14575. -/
noncomputable def v14575 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 36 ⟨6, 6655, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14576. -/
noncomputable def v14576 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 37 ⟨6, 6655, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14577. -/
noncomputable def v14577 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 38 ⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14578. -/
noncomputable def v14578 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 39 ⟨6, 6655, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14579. -/
noncomputable def v14579 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 40 ⟨6, 6655, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14580. -/
noncomputable def v14580 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 41 ⟨6, 6655, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14581. -/
noncomputable def v14581 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 42 ⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14582. -/
noncomputable def v14582 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 43 ⟨6, 6655, 1, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14583. -/
noncomputable def v14583 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 44 ⟨6, 6655, 1, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14584. -/
noncomputable def v14584 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 45 ⟨6, 6655, 1, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14585. -/
noncomputable def v14585 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 46 ⟨6, 6655, 1, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14586. -/
noncomputable def v14586 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 47 ⟨6, 6655, 1, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14587. -/
noncomputable def v14587 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 48 ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14588. -/
noncomputable def v14588 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 49 ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14589. -/
noncomputable def v14589 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 50 ⟨6, 6655, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14590. -/
noncomputable def v14590 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 51 ⟨6, 6655, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14591. -/
noncomputable def v14591 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 52 ⟨6, 6655, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14592. -/
noncomputable def v14592 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 53 ⟨6, 6655, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14593. -/
noncomputable def v14593 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 54 ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14594. -/
noncomputable def v14594 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 55 ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14595. -/
noncomputable def v14595 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 56 ⟨6, 6655, 11, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14596. -/
noncomputable def v14596 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 57 ⟨6, 6655, 11, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14597. -/
noncomputable def v14597 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 58 ⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14598. -/
noncomputable def v14598 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 59 ⟨6, 6655, 11, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14599. -/
noncomputable def v14599 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask6655 group6_6655_valid 60 ⟨6, 6655, 11, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 7071. -/
noncomputable def group6Mask7071 : List PatternKey := [⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7071, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7071, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7071, 0, 1,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7071,
    0, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 7, #[0, 0, 0,
    0, 0, 0]⟩, ⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7071, 0, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7071, 0, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 0, 7, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7071, 0, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 11, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7071, 0, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 0, 11,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 7, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7071, 7, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 8, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0, 0]⟩,
    ⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 9,
    #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1,
    0]⟩, ⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0, 0]⟩]
theorem group6_7071_valid : ∀ k ∈ group6Mask7071, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (7071 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions143 ReplayCompact.Counts6.actionsOK143 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14600. -/
noncomputable def v14600 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 0 ⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14601. -/
noncomputable def v14601 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 1 ⟨6, 7071, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14602. -/
noncomputable def v14602 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 2 ⟨6, 7071, 0, 0, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14603. -/
noncomputable def v14603 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 3 ⟨6, 7071, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14604. -/
noncomputable def v14604 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 4 ⟨6, 7071, 0, 0, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14605. -/
noncomputable def v14605 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 5 ⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14606. -/
noncomputable def v14606 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 6 ⟨6, 7071, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14607. -/
noncomputable def v14607 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 7 ⟨6, 7071, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14608. -/
noncomputable def v14608 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 8 ⟨6, 7071, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14609. -/
noncomputable def v14609 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 9 ⟨6, 7071, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14610. -/
noncomputable def v14610 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 10 ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14611. -/
noncomputable def v14611 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 11 ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14612. -/
noncomputable def v14612 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 12 ⟨6, 7071, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14613. -/
noncomputable def v14613 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 13 ⟨6, 7071, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14614. -/
noncomputable def v14614 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 14 ⟨6, 7071, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14615. -/
noncomputable def v14615 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 15 ⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14616. -/
noncomputable def v14616 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 16 ⟨6, 7071, 0, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14617. -/
noncomputable def v14617 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 17 ⟨6, 7071, 0, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14618. -/
noncomputable def v14618 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 18 ⟨6, 7071, 0, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14619. -/
noncomputable def v14619 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 19 ⟨6, 7071, 0, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14620. -/
noncomputable def v14620 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 20 ⟨6, 7071, 0, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14621. -/
noncomputable def v14621 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 21 ⟨6, 7071, 0, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14622. -/
noncomputable def v14622 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 22 ⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14623. -/
noncomputable def v14623 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 23 ⟨6, 7071, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14624. -/
noncomputable def v14624 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 24 ⟨6, 7071, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14625. -/
noncomputable def v14625 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 25 ⟨6, 7071, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14626. -/
noncomputable def v14626 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 26 ⟨6, 7071, 0, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14627. -/
noncomputable def v14627 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 27 ⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14628. -/
noncomputable def v14628 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 28 ⟨6, 7071, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14629. -/
noncomputable def v14629 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 29 ⟨6, 7071, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14630. -/
noncomputable def v14630 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 30 ⟨6, 7071, 0, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14631. -/
noncomputable def v14631 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 31 ⟨6, 7071, 0, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14632. -/
noncomputable def v14632 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 32 ⟨6, 7071, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14633. -/
noncomputable def v14633 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 33 ⟨6, 7071, 0, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14634. -/
noncomputable def v14634 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 34 ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14635. -/
noncomputable def v14635 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 35 ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14636. -/
noncomputable def v14636 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 36 ⟨6, 7071, 7, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14637. -/
noncomputable def v14637 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 37 ⟨6, 7071, 7, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14638. -/
noncomputable def v14638 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 38 ⟨6, 7071, 7, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14639. -/
noncomputable def v14639 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 39 ⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14640. -/
noncomputable def v14640 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 40 ⟨6, 7071, 7, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14641. -/
noncomputable def v14641 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 41 ⟨6, 7071, 7, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14642. -/
noncomputable def v14642 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 42 ⟨6, 7071, 7, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14643. -/
noncomputable def v14643 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 43 ⟨6, 7071, 7, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14644. -/
noncomputable def v14644 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 44 ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14645. -/
noncomputable def v14645 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 45 ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14646. -/
noncomputable def v14646 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 46 ⟨6, 7071, 7, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14647. -/
noncomputable def v14647 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 47 ⟨6, 7071, 7, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14648. -/
noncomputable def v14648 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7071 group6_7071_valid 48 ⟨6, 7071, 7, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The canonical keys on 6 active vertices and adjacency mask 7100. -/
noncomputable def group6Mask7100 : List PatternKey := [⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7100, 2, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 2, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 3,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100,
    2, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7100, 2, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 5, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 2, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7100, 2, 7,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7100, 2, 11, #[0, 0, 0, 0,
    0, 1]⟩, ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7100, 4, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7100, 4, 7, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7100, 4, 7, #[0, 0, 0, 1, 0, 0]⟩]
theorem group6_7100_valid : ∀ k ∈ group6Mask7100, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (7100 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions144 ReplayCompact.Counts6.actionsOK144 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 14649. -/
noncomputable def v14649 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 0 ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14650. -/
noncomputable def v14650 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 1 ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14651. -/
noncomputable def v14651 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 2 ⟨6, 7100, 2, 2, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14652. -/
noncomputable def v14652 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 3 ⟨6, 7100, 2, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14653. -/
noncomputable def v14653 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 4 ⟨6, 7100, 2, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14654. -/
noncomputable def v14654 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 5 ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14655. -/
noncomputable def v14655 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 6 ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14656. -/
noncomputable def v14656 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 7 ⟨6, 7100, 2, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14657. -/
noncomputable def v14657 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 8 ⟨6, 7100, 2, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14658. -/
noncomputable def v14658 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 9 ⟨6, 7100, 2, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14659. -/
noncomputable def v14659 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 10 ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14660. -/
noncomputable def v14660 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 11 ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14661. -/
noncomputable def v14661 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 12 ⟨6, 7100, 2, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14662. -/
noncomputable def v14662 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 13 ⟨6, 7100, 2, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14663. -/
noncomputable def v14663 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 14 ⟨6, 7100, 2, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14664. -/
noncomputable def v14664 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 15 ⟨6, 7100, 2, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14665. -/
noncomputable def v14665 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 16 ⟨6, 7100, 2, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14666. -/
noncomputable def v14666 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 17 ⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14667. -/
noncomputable def v14667 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 18 ⟨6, 7100, 2, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14668. -/
noncomputable def v14668 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 19 ⟨6, 7100, 2, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14669. -/
noncomputable def v14669 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 20 ⟨6, 7100, 2, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14670. -/
noncomputable def v14670 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 21 ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14671. -/
noncomputable def v14671 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 22 ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14672. -/
noncomputable def v14672 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 23 ⟨6, 7100, 2, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14673. -/
noncomputable def v14673 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 24 ⟨6, 7100, 2, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14674. -/
noncomputable def v14674 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 25 ⟨6, 7100, 2, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14675. -/
noncomputable def v14675 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 26 ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14676. -/
noncomputable def v14676 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 27 ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14677. -/
noncomputable def v14677 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 28 ⟨6, 7100, 2, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14678. -/
noncomputable def v14678 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 29 ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14679. -/
noncomputable def v14679 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 30 ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14680. -/
noncomputable def v14680 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 31 ⟨6, 7100, 4, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14681. -/
noncomputable def v14681 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 32 ⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14682. -/
noncomputable def v14682 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 33 ⟨6, 7100, 4, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 14683. -/
noncomputable def v14683 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7100 group6_7100_valid 34 ⟨6, 7100, 4, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
end EN.Certificate.SharedKeys
