/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part008
public import LeanPool.ErdosNesetril.Certificate.ReplayCompact.Counts6Part019
public import LeanPool.ErdosNesetril.Certificate.ReplayPreparedTargets
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum6

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 6 active vertices and adjacency mask 7167. -/
noncomputable def group6Mask7167 : List PatternKey := [⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7167, 0, 0, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 0, 0, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0, 1]⟩,
    ⟨6, 7167, 0, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 0, 1,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167,
    0, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 0, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 0, 3, #[0, 0, 1,
    0, 0, 0]⟩, ⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6,
    7167, 0, 9, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 0, 9, #[0,
    0, 0, 1, 0, 0]⟩, ⟨6, 7167, 0, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 0]
    ⟩, ⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167,
    0, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 0, 11, #[0, 1,
    0, 0, 0, 0]⟩, ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0, 1]⟩, ⟨
    6, 7167, 1, 1, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 1,
    #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩, ⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167,
    1, 2, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 2, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 2, #[1, 0, 0,
    0, 0, 0]⟩, ⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    7167, 1, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 1, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 3, #[0,
    0, 1, 0, 0, 0]⟩, ⟨6, 7167, 1, 3, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 4,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 1, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167,
    1, 5, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 5, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 7167, 1, 5, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7167, 1, 5, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 6, #[0,
    0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0, 0]⟩,
    ⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 7,
    #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167,
    1, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 8, #[0, 0, 0,
    0, 1, 0]⟩, ⟨6, 7167, 1, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0, 0]⟩, ⟨6,
    7167, 1, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 8, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 9, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 1, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 11, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7167, 1, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 1, 11,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 12, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7167, 1, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 1, 12,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 3, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7167, 3, 3, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 3, 3, #[0,
    1, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 0]⟩,
    ⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 4,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 4, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0,
    0]⟩, ⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167,
    3, 7, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 3, 7, #[0, 1, 0,
    0, 0, 0]⟩, ⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0, 1]⟩, ⟨6,
    7167, 3, 8, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 8, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 9, #[0,
    0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1, 0]⟩,
    ⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 3, 9,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 11, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 3, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7167, 3, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 3, 11,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 11, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 12, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]⟩, ⟨6,
    7167, 3, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 3, 12,
    #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 9, 9, #[0, 0, 0, 0,
    0, 0]⟩, ⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0, 0]⟩, ⟨6,
    7167, 9, 9, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 9, 11, #[
    0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 9, 11, #[0, 0, 0, 0, 1, 0]⟩, ⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0,
    0]⟩, ⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]⟩, ⟨6, 7167, 9, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167,
    11, 11, #[0, 0, 0, 0, 0, 0]⟩, ⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 11, 11, #[0,
    0, 0, 0, 1, 0]⟩, ⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0,
    0]⟩, ⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0]⟩, ⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 0]⟩, ⟨6,
    7167, 11, 12, #[0, 0, 0, 0, 0, 1]⟩, ⟨6, 7167, 11, 12, #[0, 0, 0, 1, 0, 0]⟩, ⟨6, 7167, 11,
    12, #[0, 1, 0, 0, 0, 0]⟩]
theorem group6_7167_valid : ∀ k ∈ group6Mask7167, ∃ K, serialize K = k :=
  sharedTargetsWithActionsOK_sound (7167 : ActiveMask 4) (ReplayMin.Minimum6.minimum _ (by
    decide +kernel)) ReplayCompact.Counts6.actions148 ReplayCompact.Counts6.actionsOK148 _ (by
    decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 15260. -/
noncomputable def v15260 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 0 ⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15261. -/
noncomputable def v15261 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 1 ⟨6, 7167, 0, 0, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15262. -/
noncomputable def v15262 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 2 ⟨6, 7167, 0, 0, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15263. -/
noncomputable def v15263 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 3 ⟨6, 7167, 0, 0, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15264. -/
noncomputable def v15264 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 4 ⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15265. -/
noncomputable def v15265 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 5 ⟨6, 7167, 0, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15266. -/
noncomputable def v15266 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 6 ⟨6, 7167, 0, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15267. -/
noncomputable def v15267 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 7 ⟨6, 7167, 0, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15268. -/
noncomputable def v15268 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 8 ⟨6, 7167, 0, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15269. -/
noncomputable def v15269 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 9 ⟨6, 7167, 0, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15270. -/
noncomputable def v15270 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 10 ⟨6, 7167, 0, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15271. -/
noncomputable def v15271 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 11 ⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15272. -/
noncomputable def v15272 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 12 ⟨6, 7167, 0, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15273. -/
noncomputable def v15273 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 13 ⟨6, 7167, 0, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15274. -/
noncomputable def v15274 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 14 ⟨6, 7167, 0, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15275. -/
noncomputable def v15275 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 15 ⟨6, 7167, 0, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15276. -/
noncomputable def v15276 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 16 ⟨6, 7167, 0, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15277. -/
noncomputable def v15277 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 17 ⟨6, 7167, 0, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15278. -/
noncomputable def v15278 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 18 ⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15279. -/
noncomputable def v15279 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 19 ⟨6, 7167, 0, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15280. -/
noncomputable def v15280 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 20 ⟨6, 7167, 0, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15281. -/
noncomputable def v15281 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 21 ⟨6, 7167, 0, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15282. -/
noncomputable def v15282 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 22 ⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15283. -/
noncomputable def v15283 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 23 ⟨6, 7167, 0, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15284. -/
noncomputable def v15284 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 24 ⟨6, 7167, 0, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15285. -/
noncomputable def v15285 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 25 ⟨6, 7167, 0, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15286. -/
noncomputable def v15286 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 26 ⟨6, 7167, 0, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15287. -/
noncomputable def v15287 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 27 ⟨6, 7167, 0, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15288. -/
noncomputable def v15288 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 28 ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15289. -/
noncomputable def v15289 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 29 ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15290. -/
noncomputable def v15290 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 30 ⟨6, 7167, 1, 1, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15291. -/
noncomputable def v15291 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 31 ⟨6, 7167, 1, 1, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15292. -/
noncomputable def v15292 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 32 ⟨6, 7167, 1, 1, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15293. -/
noncomputable def v15293 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 33 ⟨6, 7167, 1, 1, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15294. -/
noncomputable def v15294 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 34 ⟨6, 7167, 1, 1, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15295. -/
noncomputable def v15295 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 35 ⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15296. -/
noncomputable def v15296 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 36 ⟨6, 7167, 1, 2, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15297. -/
noncomputable def v15297 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 37 ⟨6, 7167, 1, 2, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15298. -/
noncomputable def v15298 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 38 ⟨6, 7167, 1, 2, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15299. -/
noncomputable def v15299 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 39 ⟨6, 7167, 1, 2, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15300. -/
noncomputable def v15300 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 40 ⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15301. -/
noncomputable def v15301 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 41 ⟨6, 7167, 1, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15302. -/
noncomputable def v15302 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 42 ⟨6, 7167, 1, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15303. -/
noncomputable def v15303 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 43 ⟨6, 7167, 1, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15304. -/
noncomputable def v15304 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 44 ⟨6, 7167, 1, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15305. -/
noncomputable def v15305 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 45 ⟨6, 7167, 1, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15306. -/
noncomputable def v15306 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 46 ⟨6, 7167, 1, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15307. -/
noncomputable def v15307 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 47 ⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15308. -/
noncomputable def v15308 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 48 ⟨6, 7167, 1, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15309. -/
noncomputable def v15309 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 49 ⟨6, 7167, 1, 4, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15310. -/
noncomputable def v15310 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 50 ⟨6, 7167, 1, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15311. -/
noncomputable def v15311 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 51 ⟨6, 7167, 1, 4, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15312. -/
noncomputable def v15312 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 52 ⟨6, 7167, 1, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15313. -/
noncomputable def v15313 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 53 ⟨6, 7167, 1, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15314. -/
noncomputable def v15314 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 54 ⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15315. -/
noncomputable def v15315 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 55 ⟨6, 7167, 1, 5, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15316. -/
noncomputable def v15316 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 56 ⟨6, 7167, 1, 5, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15317. -/
noncomputable def v15317 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 57 ⟨6, 7167, 1, 5, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15318. -/
noncomputable def v15318 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 58 ⟨6, 7167, 1, 5, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15319. -/
noncomputable def v15319 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 59 ⟨6, 7167, 1, 5, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15320. -/
noncomputable def v15320 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 60 ⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15321. -/
noncomputable def v15321 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 61 ⟨6, 7167, 1, 6, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15322. -/
noncomputable def v15322 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 62 ⟨6, 7167, 1, 6, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15323. -/
noncomputable def v15323 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 63 ⟨6, 7167, 1, 6, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15324. -/
noncomputable def v15324 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 64 ⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15325. -/
noncomputable def v15325 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 65 ⟨6, 7167, 1, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15326. -/
noncomputable def v15326 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 66 ⟨6, 7167, 1, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15327. -/
noncomputable def v15327 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 67 ⟨6, 7167, 1, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15328. -/
noncomputable def v15328 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 68 ⟨6, 7167, 1, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15329. -/
noncomputable def v15329 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 69 ⟨6, 7167, 1, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15330. -/
noncomputable def v15330 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 70 ⟨6, 7167, 1, 7, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15331. -/
noncomputable def v15331 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 71 ⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15332. -/
noncomputable def v15332 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 72 ⟨6, 7167, 1, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15333. -/
noncomputable def v15333 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 73 ⟨6, 7167, 1, 8, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15334. -/
noncomputable def v15334 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 74 ⟨6, 7167, 1, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15335. -/
noncomputable def v15335 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 75 ⟨6, 7167, 1, 8, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15336. -/
noncomputable def v15336 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 76 ⟨6, 7167, 1, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15337. -/
noncomputable def v15337 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 77 ⟨6, 7167, 1, 8, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15338. -/
noncomputable def v15338 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 78 ⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15339. -/
noncomputable def v15339 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 79 ⟨6, 7167, 1, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15340. -/
noncomputable def v15340 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 80 ⟨6, 7167, 1, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15341. -/
noncomputable def v15341 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 81 ⟨6, 7167, 1, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15342. -/
noncomputable def v15342 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 82 ⟨6, 7167, 1, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15343. -/
noncomputable def v15343 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 83 ⟨6, 7167, 1, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15344. -/
noncomputable def v15344 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 84 ⟨6, 7167, 1, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15345. -/
noncomputable def v15345 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 85 ⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15346. -/
noncomputable def v15346 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 86 ⟨6, 7167, 1, 11, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15347. -/
noncomputable def v15347 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 87 ⟨6, 7167, 1, 11, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15348. -/
noncomputable def v15348 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 88 ⟨6, 7167, 1, 11, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15349. -/
noncomputable def v15349 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 89 ⟨6, 7167, 1, 11, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15350. -/
noncomputable def v15350 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 90 ⟨6, 7167, 1, 11, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15351. -/
noncomputable def v15351 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 91 ⟨6, 7167, 1, 11, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15352. -/
noncomputable def v15352 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 92 ⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15353. -/
noncomputable def v15353 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 93 ⟨6, 7167, 1, 12, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15354. -/
noncomputable def v15354 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 94 ⟨6, 7167, 1, 12, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15355. -/
noncomputable def v15355 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 95 ⟨6, 7167, 1, 12, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15356. -/
noncomputable def v15356 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 96 ⟨6, 7167, 1, 12, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15357. -/
noncomputable def v15357 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 97 ⟨6, 7167, 1, 12, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15358. -/
noncomputable def v15358 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 98 ⟨6, 7167, 1, 12, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15359. -/
noncomputable def v15359 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 99 ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15360. -/
noncomputable def v15360 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 100 ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15361. -/
noncomputable def v15361 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 101 ⟨6, 7167, 3, 3, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15362. -/
noncomputable def v15362 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 102 ⟨6, 7167, 3, 3, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15363. -/
noncomputable def v15363 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 103 ⟨6, 7167, 3, 3, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15364. -/
noncomputable def v15364 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 104 ⟨6, 7167, 3, 3, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15365. -/
noncomputable def v15365 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 105 ⟨6, 7167, 3, 3, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15366. -/
noncomputable def v15366 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 106 ⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15367. -/
noncomputable def v15367 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 107 ⟨6, 7167, 3, 4, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15368. -/
noncomputable def v15368 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 108 ⟨6, 7167, 3, 4, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15369. -/
noncomputable def v15369 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 109 ⟨6, 7167, 3, 4, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15370. -/
noncomputable def v15370 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 110 ⟨6, 7167, 3, 4, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15371. -/
noncomputable def v15371 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 111 ⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15372. -/
noncomputable def v15372 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 112 ⟨6, 7167, 3, 7, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15373. -/
noncomputable def v15373 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 113 ⟨6, 7167, 3, 7, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15374. -/
noncomputable def v15374 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 114 ⟨6, 7167, 3, 7, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15375. -/
noncomputable def v15375 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 115 ⟨6, 7167, 3, 7, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15376. -/
noncomputable def v15376 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 116 ⟨6, 7167, 3, 7, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15377. -/
noncomputable def v15377 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 117 ⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15378. -/
noncomputable def v15378 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 118 ⟨6, 7167, 3, 8, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15379. -/
noncomputable def v15379 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 119 ⟨6, 7167, 3, 8, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15380. -/
noncomputable def v15380 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 120 ⟨6, 7167, 3, 8, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15381. -/
noncomputable def v15381 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 121 ⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15382. -/
noncomputable def v15382 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 122 ⟨6, 7167, 3, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15383. -/
noncomputable def v15383 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 123 ⟨6, 7167, 3, 9, #[0, 0, 0, 0, 1,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15384. -/
noncomputable def v15384 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 124 ⟨6, 7167, 3, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15385. -/
noncomputable def v15385 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 125 ⟨6, 7167, 3, 9, #[0, 0, 1, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15386. -/
noncomputable def v15386 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 126 ⟨6, 7167, 3, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15387. -/
noncomputable def v15387 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 127 ⟨6, 7167, 3, 9, #[1, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15388. -/
noncomputable def v15388 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 128 ⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15389. -/
noncomputable def v15389 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 129 ⟨6, 7167, 3, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15390. -/
noncomputable def v15390 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 130 ⟨6, 7167, 3, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15391. -/
noncomputable def v15391 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 131 ⟨6, 7167, 3, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15392. -/
noncomputable def v15392 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 132 ⟨6, 7167, 3, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15393. -/
noncomputable def v15393 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 133 ⟨6, 7167, 3, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15394. -/
noncomputable def v15394 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 134 ⟨6, 7167, 3, 11, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15395. -/
noncomputable def v15395 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 135 ⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15396. -/
noncomputable def v15396 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 136 ⟨6, 7167, 3, 12, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15397. -/
noncomputable def v15397 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 137 ⟨6, 7167, 3, 12, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15398. -/
noncomputable def v15398 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 138 ⟨6, 7167, 3, 12, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15399. -/
noncomputable def v15399 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 139 ⟨6, 7167, 3, 12, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15400. -/
noncomputable def v15400 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 140 ⟨6, 7167, 3, 12, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15401. -/
noncomputable def v15401 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 141 ⟨6, 7167, 3, 12, #[1, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15402. -/
noncomputable def v15402 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 142 ⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15403. -/
noncomputable def v15403 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 143 ⟨6, 7167, 9, 9, #[0, 0, 0, 0, 0,
    1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15404. -/
noncomputable def v15404 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 144 ⟨6, 7167, 9, 9, #[0, 0, 0, 1, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15405. -/
noncomputable def v15405 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 145 ⟨6, 7167, 9, 9, #[0, 1, 0, 0, 0,
    0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15406. -/
noncomputable def v15406 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 146 ⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15407. -/
noncomputable def v15407 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 147 ⟨6, 7167, 9, 11, #[0, 0, 0, 0, 0, 1]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15408. -/
noncomputable def v15408 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 148 ⟨6, 7167, 9, 11, #[0, 0, 0, 0, 1, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15409. -/
noncomputable def v15409 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 149 ⟨6, 7167, 9, 11, #[0, 0, 0, 1, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15410. -/
noncomputable def v15410 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 150 ⟨6, 7167, 9, 11, #[0, 0, 1, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15411. -/
noncomputable def v15411 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 151 ⟨6, 7167, 9, 11, #[0, 1, 0, 0, 0, 0]
    ⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15412. -/
noncomputable def v15412 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 152 ⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15413. -/
noncomputable def v15413 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 153 ⟨6, 7167, 11, 11, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15414. -/
noncomputable def v15414 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 154 ⟨6, 7167, 11, 11, #[0, 0, 0, 0, 1, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15415. -/
noncomputable def v15415 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 155 ⟨6, 7167, 11, 11, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15416. -/
noncomputable def v15416 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 156 ⟨6, 7167, 11, 11, #[0, 0, 1, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15417. -/
noncomputable def v15417 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 157 ⟨6, 7167, 11, 11, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15418. -/
noncomputable def v15418 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 158 ⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15419. -/
noncomputable def v15419 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 159 ⟨6, 7167, 11, 12, #[0, 0, 0, 0, 0, 1
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15420. -/
noncomputable def v15420 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 160 ⟨6, 7167, 11, 12, #[0, 0, 0, 1, 0, 0
    ]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 15421. -/
noncomputable def v15421 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group6Mask7167 group6_7167_valid 161 ⟨6, 7167, 11, 12, #[0, 1, 0, 0, 0, 0
    ]⟩ rfl
end EN.Certificate.SharedKeys
