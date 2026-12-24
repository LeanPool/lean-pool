/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayDirectWitness
public import LeanPool.ErdosNesetril.Certificate.ReplayMin.Minimum2
public import LeanPool.ErdosNesetril.Certificate.ReplayObjectiveWitness

/-! Certify the serialized canonical keys of the patterns used in the replay. -/

@[expose] public section

namespace EN.Certificate.SharedKeys
/-- The canonical keys on 2 active vertices and adjacency mask 1. -/
noncomputable def group2Mask1 : List PatternKey := [⟨2, 1, 0, 0, #[0, 0]⟩, ⟨2, 1, 0, 0, #[0, 1]⟩, ⟨
    2, 1, 0, 0, #[0, 2]⟩, ⟨2, 1, 0, 0, #[0, 3]⟩, ⟨2, 1, 0, 0, #[0, 4]⟩, ⟨2, 1, 0, 0, #[0, 5]⟩, ⟨
    2, 1, 0, 0, #[1, 1]⟩, ⟨2, 1, 0, 0, #[1, 2]⟩, ⟨2, 1, 0, 0, #[1, 3]⟩, ⟨2, 1, 0, 0, #[1, 4]⟩, ⟨
    2, 1, 0, 0, #[2, 2]⟩, ⟨2, 1, 0, 0, #[2, 3]⟩]
theorem group2_1_valid : ∀ k ∈ group2Mask1, ∃ K, serialize K = k :=
  canonicalTargetsOK_sound (1 : ActiveMask 0) (ReplayMin.Minimum2.minimum _ (by decide +kernel))
    _ (by decide +kernel)
/-- The verified pattern and serialization equality for canonical key entry 00000. -/
noncomputable def v00000 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 0 ⟨2, 1, 0, 0, #[0, 0]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00001. -/
noncomputable def v00001 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 1 ⟨2, 1, 0, 0, #[0, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00002. -/
noncomputable def v00002 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 2 ⟨2, 1, 0, 0, #[0, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00003. -/
noncomputable def v00003 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 3 ⟨2, 1, 0, 0, #[0, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00004. -/
noncomputable def v00004 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 4 ⟨2, 1, 0, 0, #[0, 4]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00005. -/
noncomputable def v00005 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 5 ⟨2, 1, 0, 0, #[0, 5]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00006. -/
noncomputable def v00006 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 6 ⟨2, 1, 0, 0, #[1, 1]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00007. -/
noncomputable def v00007 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 7 ⟨2, 1, 0, 0, #[1, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00008. -/
noncomputable def v00008 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 8 ⟨2, 1, 0, 0, #[1, 3]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00009. -/
noncomputable def v00009 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 9 ⟨2, 1, 0, 0, #[1, 4]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00010. -/
noncomputable def v00010 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 10 ⟨2, 1, 0, 0, #[2, 2]⟩ rfl
/-- The verified pattern and serialization equality for canonical key entry 00011. -/
noncomputable def v00011 : VerifiedReplayKey :=
  VerifiedReplayKey.entry group2Mask1 group2_1_valid 11 ⟨2, 1, 0, 0, #[2, 3]⟩ rfl
end EN.Certificate.SharedKeys
