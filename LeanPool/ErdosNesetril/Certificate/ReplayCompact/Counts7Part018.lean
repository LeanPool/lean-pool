/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayZeroLeaves
public import LeanPool.ErdosNesetril.Certificate.ReplayCompactKeys

/-! Check compact canonical-key counts using verified stabilizers. -/

@[expose] public section

/- EN.Certificate.ReplayCompact.Counts7Part018 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2879, in enumeration order. -/
def actions144 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩
]

theorem actionsOK144 : compactStabilizer (2879 : ActiveMask 5) = actions144 := by
  decide +kernel

theorem maskCount144 : (compactKeysOfMask (2879 : ActiveMask 5)
    (compactStabilizer (2879 : ActiveMask 5))).length = 25 := by
  rw [actionsOK144, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount145 : (compactKeysOfMask (2906 : ActiveMask 5)
    (compactStabilizer (2906 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount146 : (compactKeysOfMask (2907 : ActiveMask 5)
    (compactStabilizer (2907 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount147 : (compactKeysOfMask (2908 : ActiveMask 5)
    (compactStabilizer (2908 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount148 : (compactKeysOfMask (2909 : ActiveMask 5)
    (compactStabilizer (2909 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount149 : (compactKeysOfMask (2910 : ActiveMask 5)
    (compactStabilizer (2910 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount150 : (compactKeysOfMask (2911 : ActiveMask 5)
    (compactStabilizer (2911 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 2922, in enumeration order. -/
def actions151 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK151 : compactStabilizer (2922 : ActiveMask 5) = actions151 := by
  decide +kernel

theorem maskCount151 : (compactKeysOfMask (2922 : ActiveMask 5)
    (compactStabilizer (2922 : ActiveMask 5))).length = 16 := by
  rw [actionsOK151, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 18 of the active mask enumeration, in canonical order. -/
def maskPart18 : List (ActiveMask 5) := [2879, 2906, 2907, 2908, 2909, 2910, 2911, 2922]
/-- Part 18 of the canonical pattern counts, in the corresponding mask order. -/
def countPart18 : List Nat := [25, 0, 0, 0, 0, 0, 0, 16]

theorem partCheck18 : maskPart18.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart18 := by
  simp only [maskPart18, countPart18, List.map_cons, List.map_nil, maskCount144, maskCount145,
    maskCount146, maskCount147, maskCount148, maskCount149, maskCount150, maskCount151]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part019 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2923, in enumeration order. -/
def actions152 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK152 : compactStabilizer (2923 : ActiveMask 5) = actions152 := by
  decide +kernel

theorem maskCount152 : (compactKeysOfMask (2923 : ActiveMask 5)
    (compactStabilizer (2923 : ActiveMask 5))).length = 21 := by
  rw [actionsOK152, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2924, in enumeration order. -/
def actions153 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩
]

theorem actionsOK153 : compactStabilizer (2924 : ActiveMask 5) = actions153 := by
  decide +kernel

theorem maskCount153 : (compactKeysOfMask (2924 : ActiveMask 5)
    (compactStabilizer (2924 : ActiveMask 5))).length = 16 := by
  rw [actionsOK153, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2925, in enumeration order. -/
def actions154 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 4, 6, 5]⟩
]

theorem actionsOK154 : compactStabilizer (2925 : ActiveMask 5) = actions154 := by
  decide +kernel

theorem maskCount154 : (compactKeysOfMask (2925 : ActiveMask 5)
    (compactStabilizer (2925 : ActiveMask 5))).length = 21 := by
  rw [actionsOK154, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2926, in enumeration order. -/
def actions155 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK155 : compactStabilizer (2926 : ActiveMask 5) = actions155 := by
  decide +kernel

theorem maskCount155 : (compactKeysOfMask (2926 : ActiveMask 5)
    (compactStabilizer (2926 : ActiveMask 5))).length = 36 := by
  rw [actionsOK155, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2927, in enumeration order. -/
def actions156 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK156 : compactStabilizer (2927 : ActiveMask 5) = actions156 := by
  decide +kernel

theorem maskCount156 : (compactKeysOfMask (2927 : ActiveMask 5)
    (compactStabilizer (2927 : ActiveMask 5))).length = 45 := by
  rw [actionsOK156, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2936, in enumeration order. -/
def actions157 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK157 : compactStabilizer (2936 : ActiveMask 5) = actions157 := by
  decide +kernel

theorem maskCount157 : (compactKeysOfMask (2936 : ActiveMask 5)
    (compactStabilizer (2936 : ActiveMask 5))).length = 18 := by
  rw [actionsOK157, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2937, in enumeration order. -/
def actions158 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK158 : compactStabilizer (2937 : ActiveMask 5) = actions158 := by
  decide +kernel

theorem maskCount158 : (compactKeysOfMask (2937 : ActiveMask 5)
    (compactStabilizer (2937 : ActiveMask 5))).length = 24 := by
  rw [actionsOK158, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2938, in enumeration order. -/
def actions159 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK159 : compactStabilizer (2938 : ActiveMask 5) = actions159 := by
  decide +kernel

theorem maskCount159 : (compactKeysOfMask (2938 : ActiveMask 5)
    (compactStabilizer (2938 : ActiveMask 5))).length = 24 := by
  rw [actionsOK159, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 19 of the active mask enumeration, in canonical order. -/
def maskPart19 : List (ActiveMask 5) := [2923, 2924, 2925, 2926, 2927, 2936, 2937, 2938]
/-- Part 19 of the canonical pattern counts, in the corresponding mask order. -/
def countPart19 : List Nat := [21, 16, 21, 36, 45, 18, 24, 24]

theorem partCheck19 : maskPart19.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart19 := by
  simp only [maskPart19, countPart19, List.map_cons, List.map_nil, maskCount152, maskCount153,
    maskCount154, maskCount155, maskCount156, maskCount157, maskCount158, maskCount159]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part020 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 2939, in enumeration order. -/
def actions160 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK160 : compactStabilizer (2939 : ActiveMask 5) = actions160 := by
  decide +kernel

theorem maskCount160 : (compactKeysOfMask (2939 : ActiveMask 5)
    (compactStabilizer (2939 : ActiveMask 5))).length = 31 := by
  rw [actionsOK160, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2940, in enumeration order. -/
def actions161 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK161 : compactStabilizer (2940 : ActiveMask 5) = actions161 := by
  decide +kernel

theorem maskCount161 : (compactKeysOfMask (2940 : ActiveMask 5)
    (compactStabilizer (2940 : ActiveMask 5))).length = 24 := by
  rw [actionsOK161, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2941, in enumeration order. -/
def actions162 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK162 : compactStabilizer (2941 : ActiveMask 5) = actions162 := by
  decide +kernel

theorem maskCount162 : (compactKeysOfMask (2941 : ActiveMask 5)
    (compactStabilizer (2941 : ActiveMask 5))).length = 31 := by
  rw [actionsOK162, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2942, in enumeration order. -/
def actions163 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK163 : compactStabilizer (2942 : ActiveMask 5) = actions163 := by
  decide +kernel

theorem maskCount163 : (compactKeysOfMask (2942 : ActiveMask 5)
    (compactStabilizer (2942 : ActiveMask 5))).length = 31 := by
  rw [actionsOK163, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 2943, in enumeration order. -/
def actions164 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK164 : compactStabilizer (2943 : ActiveMask 5) = actions164 := by
  decide +kernel

theorem maskCount164 : (compactKeysOfMask (2943 : ActiveMask 5)
    (compactStabilizer (2943 : ActiveMask 5))).length = 39 := by
  rw [actionsOK164, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount165 : (compactKeysOfMask (3038 : ActiveMask 5)
    (compactStabilizer (3038 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount166 : (compactKeysOfMask (3039 : ActiveMask 5)
    (compactStabilizer (3039 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 3054, in enumeration order. -/
def actions167 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK167 : compactStabilizer (3054 : ActiveMask 5) = actions167 := by
  decide +kernel

theorem maskCount167 : (compactKeysOfMask (3054 : ActiveMask 5)
    (compactStabilizer (3054 : ActiveMask 5))).length = 18 := by
  rw [actionsOK167, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 20 of the active mask enumeration, in canonical order. -/
def maskPart20 : List (ActiveMask 5) := [2939, 2940, 2941, 2942, 2943, 3038, 3039, 3054]
/-- Part 20 of the canonical pattern counts, in the corresponding mask order. -/
def countPart20 : List Nat := [31, 24, 31, 31, 39, 0, 0, 18]

theorem partCheck20 : maskPart20.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart20 := by
  simp only [maskPart20, countPart20, List.map_cons, List.map_nil, maskCount160, maskCount161,
    maskCount162, maskCount163, maskCount164, maskCount165, maskCount166, maskCount167]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part021 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 3055, in enumeration order. -/
def actions168 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩
]

theorem actionsOK168 : compactStabilizer (3055 : ActiveMask 5) = actions168 := by
  decide +kernel

theorem maskCount168 : (compactKeysOfMask (3055 : ActiveMask 5)
    (compactStabilizer (3055 : ActiveMask 5))).length = 23 := by
  rw [actionsOK168, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3064, in enumeration order. -/
def actions169 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩
]

theorem actionsOK169 : compactStabilizer (3064 : ActiveMask 5) = actions169 := by
  decide +kernel

theorem maskCount169 : (compactKeysOfMask (3064 : ActiveMask 5)
    (compactStabilizer (3064 : ActiveMask 5))).length = 19 := by
  rw [actionsOK169, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3065, in enumeration order. -/
def actions170 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩
]

theorem actionsOK170 : compactStabilizer (3065 : ActiveMask 5) = actions170 := by
  decide +kernel

theorem maskCount170 : (compactKeysOfMask (3065 : ActiveMask 5)
    (compactStabilizer (3065 : ActiveMask 5))).length = 25 := by
  rw [actionsOK170, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3066, in enumeration order. -/
def actions171 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK171 : compactStabilizer (3066 : ActiveMask 5) = actions171 := by
  decide +kernel

theorem maskCount171 : (compactKeysOfMask (3066 : ActiveMask 5)
    (compactStabilizer (3066 : ActiveMask 5))).length = 31 := by
  rw [actionsOK171, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3067, in enumeration order. -/
def actions172 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩
]

theorem actionsOK172 : compactStabilizer (3067 : ActiveMask 5) = actions172 := by
  decide +kernel

theorem maskCount172 : (compactKeysOfMask (3067 : ActiveMask 5)
    (compactStabilizer (3067 : ActiveMask 5))).length = 39 := by
  rw [actionsOK172, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3070, in enumeration order. -/
def actions173 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩
]

theorem actionsOK173 : compactStabilizer (3070 : ActiveMask 5) = actions173 := by
  decide +kernel

theorem maskCount173 : (compactKeysOfMask (3070 : ActiveMask 5)
    (compactStabilizer (3070 : ActiveMask 5))).length = 27 := by
  rw [actionsOK173, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3071, in enumeration order. -/
def actions174 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4,
    6]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3,
    2, 5, 4, 6]⟩
]

theorem actionsOK174 : compactStabilizer (3071 : ActiveMask 5) = actions174 := by
  decide +kernel

theorem maskCount174 : (compactKeysOfMask (3071 : ActiveMask 5)
    (compactStabilizer (3071 : ActiveMask 5))).length = 34 := by
  rw [actionsOK174, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount175 : (compactKeysOfMask (3896 : ActiveMask 5)
    (compactStabilizer (3896 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 21 of the active mask enumeration, in canonical order. -/
def maskPart21 : List (ActiveMask 5) := [3055, 3064, 3065, 3066, 3067, 3070, 3071, 3896]
/-- Part 21 of the canonical pattern counts, in the corresponding mask order. -/
def countPart21 : List Nat := [23, 19, 25, 31, 39, 27, 34, 0]

theorem partCheck21 : maskPart21.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart21 := by
  simp only [maskPart21, countPart21, List.map_cons, List.map_nil, maskCount168, maskCount169,
    maskCount170, maskCount171, maskCount172, maskCount173, maskCount174, maskCount175]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part022 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount176 : (compactKeysOfMask (3897 : ActiveMask 5)
    (compactStabilizer (3897 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 3898, in enumeration order. -/
def actions177 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
]

theorem actionsOK177 : compactStabilizer (3898 : ActiveMask 5) = actions177 := by
  decide +kernel

theorem maskCount177 : (compactKeysOfMask (3898 : ActiveMask 5)
    (compactStabilizer (3898 : ActiveMask 5))).length = 13 := by
  rw [actionsOK177, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3899, in enumeration order. -/
def actions178 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
]

theorem actionsOK178 : compactStabilizer (3899 : ActiveMask 5) = actions178 := by
  decide +kernel

theorem maskCount178 : (compactKeysOfMask (3899 : ActiveMask 5)
    (compactStabilizer (3899 : ActiveMask 5))).length = 18 := by
  rw [actionsOK178, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3902, in enumeration order. -/
def actions179 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK179 : compactStabilizer (3902 : ActiveMask 5) = actions179 := by
  decide +kernel

theorem maskCount179 : (compactKeysOfMask (3902 : ActiveMask 5)
    (compactStabilizer (3902 : ActiveMask 5))).length = 14 := by
  rw [actionsOK179, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3903, in enumeration order. -/
def actions180 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK180 : compactStabilizer (3903 : ActiveMask 5) = actions180 := by
  decide +kernel

theorem maskCount180 : (compactKeysOfMask (3903 : ActiveMask 5)
    (compactStabilizer (3903 : ActiveMask 5))).length = 19 := by
  rw [actionsOK180, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3962, in enumeration order. -/
def actions181 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    3, 4, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4,
    5]⟩, ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩, ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2,
    3, 5, 6, 4]⟩
]

theorem actionsOK181 : compactStabilizer (3962 : ActiveMask 5) = actions181 := by
  decide +kernel

theorem maskCount181 : (compactKeysOfMask (3962 : ActiveMask 5)
    (compactStabilizer (3962 : ActiveMask 5))).length = 11 := by
  rw [actionsOK181, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3963, in enumeration order. -/
def actions182 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    3, 4, 6, 5]⟩,
  ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4,
    5]⟩, ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩, ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2,
    3, 5, 6, 4]⟩
]

theorem actionsOK182 : compactStabilizer (3963 : ActiveMask 5) = actions182 := by
  decide +kernel

theorem maskCount182 : (compactKeysOfMask (3963 : ActiveMask 5)
    (compactStabilizer (3963 : ActiveMask 5))).length = 15 := by
  rw [actionsOK182, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3964, in enumeration order. -/
def actions183 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4,
    5]⟩, ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩, ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK183 : compactStabilizer (3964 : ActiveMask 5) = actions183 := by
  decide +kernel

theorem maskCount183 : (compactKeysOfMask (3964 : ActiveMask 5)
    (compactStabilizer (3964 : ActiveMask 5))).length = 11 := by
  rw [actionsOK183, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 22 of the active mask enumeration, in canonical order. -/
def maskPart22 : List (ActiveMask 5) := [3897, 3898, 3899, 3902, 3903, 3962, 3963, 3964]
/-- Part 22 of the canonical pattern counts, in the corresponding mask order. -/
def countPart22 : List Nat := [0, 13, 18, 14, 19, 11, 15, 11]

theorem partCheck22 : maskPart22.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart22 := by
  simp only [maskPart22, countPart22, List.map_cons, List.map_nil, maskCount176, maskCount177,
    maskCount178, maskCount179, maskCount180, maskCount181, maskCount182, maskCount183]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part023 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 3965, in enumeration order. -/
def actions184 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4,
    5]⟩, ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩, ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK184 : compactStabilizer (3965 : ActiveMask 5) = actions184 := by
  decide +kernel

theorem maskCount184 : (compactKeysOfMask (3965 : ActiveMask 5)
    (compactStabilizer (3965 : ActiveMask 5))).length = 15 := by
  rw [actionsOK184, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3966, in enumeration order. -/
def actions185 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
]

theorem actionsOK185 : compactStabilizer (3966 : ActiveMask 5) = actions185 := by
  decide +kernel

theorem maskCount185 : (compactKeysOfMask (3966 : ActiveMask 5)
    (compactStabilizer (3966 : ActiveMask 5))).length = 24 := by
  rw [actionsOK185, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 3967, in enumeration order. -/
def actions186 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6, 4]⟩
]

theorem actionsOK186 : compactStabilizer (3967 : ActiveMask 5) = actions186 := by
  decide +kernel

theorem maskCount186 : (compactKeysOfMask (3967 : ActiveMask 5)
    (compactStabilizer (3967 : ActiveMask 5))).length = 31 := by
  rw [actionsOK186, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 4094, in enumeration order. -/
def actions187 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2,
    3, 6, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩, ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4,
    5]⟩, ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩, ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK187 : compactStabilizer (4094 : ActiveMask 5) = actions187 := by
  decide +kernel

theorem maskCount187 : (compactKeysOfMask (4094 : ActiveMask 5)
    (compactStabilizer (4094 : ActiveMask 5))).length = 13 := by
  rw [actionsOK187, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 4095, in enumeration order. -/
def actions188 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 3, 5, 4, 6]⟩, ⟨#[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2,
    3, 6, 4, 5]⟩,
  ⟨#[0, 1, 2, 3, 6, 5, 4], #[0, 1, 2, 3, 6, 5, 4]⟩, ⟨#[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 5, 6,
    4]⟩, ⟨#[0, 1, 3, 2, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]⟩, ⟨#[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3,
    2, 4, 6, 5]⟩,
  ⟨#[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 4, 6]⟩, ⟨#[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3, 2, 6, 4,
    5]⟩, ⟨#[0, 1, 3, 2, 6, 5, 4], #[0, 1, 3, 2, 6, 5, 4]⟩, ⟨#[0, 1, 3, 2, 6, 4, 5], #[0, 1, 3,
    2, 5, 6, 4]⟩,
  ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 4, 6]⟩, ⟨#[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2,
    3, 6, 4, 5]⟩,
  ⟨#[1, 0, 2, 3, 6, 5, 4], #[1, 0, 2, 3, 6, 5, 4]⟩, ⟨#[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 5, 6,
    4]⟩, ⟨#[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]⟩, ⟨#[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3,
    2, 4, 6, 5]⟩,
  ⟨#[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 4, 6]⟩, ⟨#[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4,
    5]⟩, ⟨#[1, 0, 3, 2, 6, 5, 4], #[1, 0, 3, 2, 6, 5, 4]⟩, ⟨#[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3,
    2, 5, 6, 4]⟩
]

theorem actionsOK188 : compactStabilizer (4095 : ActiveMask 5) = actions188 := by
  decide +kernel

theorem maskCount188 : (compactKeysOfMask (4095 : ActiveMask 5)
    (compactStabilizer (4095 : ActiveMask 5))).length = 17 := by
  rw [actionsOK188, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount189 : (compactKeysOfMask (6543 : ActiveMask 5)
    (compactStabilizer (6543 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount190 : (compactKeysOfMask (6549 : ActiveMask 5)
    (compactStabilizer (6549 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount191 : (compactKeysOfMask (6551 : ActiveMask 5)
    (compactStabilizer (6551 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 23 of the active mask enumeration, in canonical order. -/
def maskPart23 : List (ActiveMask 5) := [3965, 3966, 3967, 4094, 4095, 6543, 6549, 6551]
/-- Part 23 of the canonical pattern counts, in the corresponding mask order. -/
def countPart23 : List Nat := [15, 24, 31, 13, 17, 0, 0, 0]

theorem partCheck23 : maskPart23.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart23 := by
  simp only [maskPart23, countPart23, List.map_cons, List.map_nil, maskCount184, maskCount185,
    maskCount186, maskCount187, maskCount188, maskCount189, maskCount190, maskCount191]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part024 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount192 : (compactKeysOfMask (6559 : ActiveMask 5)
    (compactStabilizer (6559 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount193 : (compactKeysOfMask (6576 : ActiveMask 5)
    (compactStabilizer (6576 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 6577, in enumeration order. -/
def actions194 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK194 : compactStabilizer (6577 : ActiveMask 5) = actions194 := by
  decide +kernel

theorem maskCount194 : (compactKeysOfMask (6577 : ActiveMask 5)
    (compactStabilizer (6577 : ActiveMask 5))).length = 14 := by
  rw [actionsOK194, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 6579, in enumeration order. -/
def actions195 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩
]

theorem actionsOK195 : compactStabilizer (6579 : ActiveMask 5) = actions195 := by
  decide +kernel

theorem maskCount195 : (compactKeysOfMask (6579 : ActiveMask 5)
    (compactStabilizer (6579 : ActiveMask 5))).length = 12 := by
  rw [actionsOK195, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 6581, in enumeration order. -/
def actions196 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4,
    1, 2, 6, 5]⟩
]

theorem actionsOK196 : compactStabilizer (6581 : ActiveMask 5) = actions196 := by
  decide +kernel

theorem maskCount196 : (compactKeysOfMask (6581 : ActiveMask 5)
    (compactStabilizer (6581 : ActiveMask 5))).length = 19 := by
  rw [actionsOK196, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 6583, in enumeration order. -/
def actions197 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1,
    3, 4, 6, 5]⟩
]

theorem actionsOK197 : compactStabilizer (6583 : ActiveMask 5) = actions197 := by
  decide +kernel

theorem maskCount197 : (compactKeysOfMask (6583 : ActiveMask 5)
    (compactStabilizer (6583 : ActiveMask 5))).length = 22 := by
  rw [actionsOK197, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 6591, in enumeration order. -/
def actions198 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]⟩, ⟨#[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 4, 6,
    5]⟩, ⟨#[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 3, 5, 6]⟩, ⟨#[0, 2, 1, 4, 3, 6, 5], #[0, 2, 1,
    4, 3, 6, 5]⟩,
  ⟨#[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 1, 2, 5, 6]⟩, ⟨#[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 2, 6,
    5]⟩, ⟨#[0, 3, 4, 2, 1, 5, 6], #[0, 4, 3, 1, 2, 5, 6]⟩, ⟨#[0, 3, 4, 2, 1, 6, 5], #[0, 4, 3,
    1, 2, 6, 5]⟩,
  ⟨#[0, 4, 3, 2, 1, 5, 6], #[0, 4, 3, 2, 1, 5, 6]⟩, ⟨#[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 1, 6,
    5]⟩, ⟨#[0, 4, 3, 1, 2, 5, 6], #[0, 3, 4, 2, 1, 5, 6]⟩, ⟨#[0, 4, 3, 1, 2, 6, 5], #[0, 3, 4,
    2, 1, 6, 5]⟩
]

theorem actionsOK198 : compactStabilizer (6591 : ActiveMask 5) = actions198 := by
  decide +kernel

theorem maskCount198 : (compactKeysOfMask (6591 : ActiveMask 5)
    (compactStabilizer (6591 : ActiveMask 5))).length = 12 := by
  rw [actionsOK198, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount199 : (compactKeysOfMask (6607 : ActiveMask 5)
    (compactStabilizer (6607 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- Part 24 of the active mask enumeration, in canonical order. -/
def maskPart24 : List (ActiveMask 5) := [6559, 6576, 6577, 6579, 6581, 6583, 6591, 6607]
/-- Part 24 of the canonical pattern counts, in the corresponding mask order. -/
def countPart24 : List Nat := [0, 0, 14, 12, 19, 22, 12, 0]

theorem partCheck24 : maskPart24.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart24 := by
  simp only [maskPart24, countPart24, List.map_cons, List.map_nil, maskCount192, maskCount193,
    maskCount194, maskCount195, maskCount196, maskCount197, maskCount198, maskCount199]

end EN.Certificate.ReplayCompact.Counts7
end
