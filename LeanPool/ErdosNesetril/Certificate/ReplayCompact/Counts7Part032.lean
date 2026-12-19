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

/- EN.Certificate.ReplayCompact.Counts7Part032 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

theorem maskCount256 : (compactKeysOfMask (7069 : ActiveMask 5)
    (compactStabilizer (7069 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount257 : (compactKeysOfMask (7070 : ActiveMask 5)
    (compactStabilizer (7070 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount258 : (compactKeysOfMask (7071 : ActiveMask 5)
    (compactStabilizer (7071 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 7084, in enumeration order. -/
def actions259 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK259 : compactStabilizer (7084 : ActiveMask 5) = actions259 := by
  decide +kernel

theorem maskCount259 : (compactKeysOfMask (7084 : ActiveMask 5)
    (compactStabilizer (7084 : ActiveMask 5))).length = 13 := by
  rw [actionsOK259, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7085, in enumeration order. -/
def actions260 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK260 : compactStabilizer (7085 : ActiveMask 5) = actions260 := by
  decide +kernel

theorem maskCount260 : (compactKeysOfMask (7085 : ActiveMask 5)
    (compactStabilizer (7085 : ActiveMask 5))).length = 17 := by
  rw [actionsOK260, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7086, in enumeration order. -/
def actions261 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK261 : compactStabilizer (7086 : ActiveMask 5) = actions261 := by
  decide +kernel

theorem maskCount261 : (compactKeysOfMask (7086 : ActiveMask 5)
    (compactStabilizer (7086 : ActiveMask 5))).length = 27 := by
  rw [actionsOK261, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7087, in enumeration order. -/
def actions262 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK262 : compactStabilizer (7087 : ActiveMask 5) = actions262 := by
  decide +kernel

theorem maskCount262 : (compactKeysOfMask (7087 : ActiveMask 5)
    (compactStabilizer (7087 : ActiveMask 5))).length = 34 := by
  rw [actionsOK262, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7088, in enumeration order. -/
def actions263 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK263 : compactStabilizer (7088 : ActiveMask 5) = actions263 := by
  decide +kernel

theorem maskCount263 : (compactKeysOfMask (7088 : ActiveMask 5)
    (compactStabilizer (7088 : ActiveMask 5))).length = 18 := by
  rw [actionsOK263, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 32 of the active mask enumeration, in canonical order. -/
def maskPart32 : List (ActiveMask 5) := [7069, 7070, 7071, 7084, 7085, 7086, 7087, 7088]
/-- Part 32 of the canonical pattern counts, in the corresponding mask order. -/
def countPart32 : List Nat := [0, 0, 0, 13, 17, 27, 34, 18]

theorem partCheck32 : maskPart32.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart32 := by
  simp only [maskPart32, countPart32, List.map_cons, List.map_nil, maskCount256, maskCount257,
    maskCount258, maskCount259, maskCount260, maskCount261, maskCount262, maskCount263]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part033 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 7089, in enumeration order. -/
def actions264 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK264 : compactStabilizer (7089 : ActiveMask 5) = actions264 := by
  decide +kernel

theorem maskCount264 : (compactKeysOfMask (7089 : ActiveMask 5)
    (compactStabilizer (7089 : ActiveMask 5))).length = 24 := by
  rw [actionsOK264, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7090, in enumeration order. -/
def actions265 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK265 : compactStabilizer (7090 : ActiveMask 5) = actions265 := by
  decide +kernel

theorem maskCount265 : (compactKeysOfMask (7090 : ActiveMask 5)
    (compactStabilizer (7090 : ActiveMask 5))).length = 24 := by
  rw [actionsOK265, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7091, in enumeration order. -/
def actions266 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK266 : compactStabilizer (7091 : ActiveMask 5) = actions266 := by
  decide +kernel

theorem maskCount266 : (compactKeysOfMask (7091 : ActiveMask 5)
    (compactStabilizer (7091 : ActiveMask 5))).length = 31 := by
  rw [actionsOK266, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7092, in enumeration order. -/
def actions267 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK267 : compactStabilizer (7092 : ActiveMask 5) = actions267 := by
  decide +kernel

theorem maskCount267 : (compactKeysOfMask (7092 : ActiveMask 5)
    (compactStabilizer (7092 : ActiveMask 5))).length = 36 := by
  rw [actionsOK267, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7093, in enumeration order. -/
def actions268 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK268 : compactStabilizer (7093 : ActiveMask 5) = actions268 := by
  decide +kernel

theorem maskCount268 : (compactKeysOfMask (7093 : ActiveMask 5)
    (compactStabilizer (7093 : ActiveMask 5))).length = 45 := by
  rw [actionsOK268, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7094, in enumeration order. -/
def actions269 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK269 : compactStabilizer (7094 : ActiveMask 5) = actions269 := by
  decide +kernel

theorem maskCount269 : (compactKeysOfMask (7094 : ActiveMask 5)
    (compactStabilizer (7094 : ActiveMask 5))).length = 45 := by
  rw [actionsOK269, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7095, in enumeration order. -/
def actions270 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK270 : compactStabilizer (7095 : ActiveMask 5) = actions270 := by
  decide +kernel

theorem maskCount270 : (compactKeysOfMask (7095 : ActiveMask 5)
    (compactStabilizer (7095 : ActiveMask 5))).length = 55 := by
  rw [actionsOK270, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7100, in enumeration order. -/
def actions271 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK271 : compactStabilizer (7100 : ActiveMask 5) = actions271 := by
  decide +kernel

theorem maskCount271 : (compactKeysOfMask (7100 : ActiveMask 5)
    (compactStabilizer (7100 : ActiveMask 5))).length = 27 := by
  rw [actionsOK271, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 33 of the active mask enumeration, in canonical order. -/
def maskPart33 : List (ActiveMask 5) := [7089, 7090, 7091, 7092, 7093, 7094, 7095, 7100]
/-- Part 33 of the canonical pattern counts, in the corresponding mask order. -/
def countPart33 : List Nat := [24, 24, 31, 36, 45, 45, 55, 27]

theorem partCheck33 : maskPart33.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart33 := by
  simp only [maskPart33, countPart33, List.map_cons, List.map_nil, maskCount264, maskCount265,
    maskCount266, maskCount267, maskCount268, maskCount269, maskCount270, maskCount271]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part034 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 7101, in enumeration order. -/
def actions272 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK272 : compactStabilizer (7101 : ActiveMask 5) = actions272 := by
  decide +kernel

theorem maskCount272 : (compactKeysOfMask (7101 : ActiveMask 5)
    (compactStabilizer (7101 : ActiveMask 5))).length = 34 := by
  rw [actionsOK272, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7102, in enumeration order. -/
def actions273 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK273 : compactStabilizer (7102 : ActiveMask 5) = actions273 := by
  decide +kernel

theorem maskCount273 : (compactKeysOfMask (7102 : ActiveMask 5)
    (compactStabilizer (7102 : ActiveMask 5))).length = 34 := by
  rw [actionsOK273, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7103, in enumeration order. -/
def actions274 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK274 : compactStabilizer (7103 : ActiveMask 5) = actions274 := by
  decide +kernel

theorem maskCount274 : (compactKeysOfMask (7103 : ActiveMask 5)
    (compactStabilizer (7103 : ActiveMask 5))).length = 42 := by
  rw [actionsOK274, compactKeysOfMask_seven_eq]
  decide +kernel

theorem maskCount275 : (compactKeysOfMask (7134 : ActiveMask 5)
    (compactStabilizer (7134 : ActiveMask 5))).length = 0 := by
  decide +kernel

theorem maskCount276 : (compactKeysOfMask (7135 : ActiveMask 5)
    (compactStabilizer (7135 : ActiveMask 5))).length = 0 := by
  decide +kernel

/-- The automorphisms of the active graph with mask 7150, in enumeration order. -/
def actions277 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK277 : compactStabilizer (7150 : ActiveMask 5) = actions277 := by
  decide +kernel

theorem maskCount277 : (compactKeysOfMask (7150 : ActiveMask 5)
    (compactStabilizer (7150 : ActiveMask 5))).length = 20 := by
  rw [actionsOK277, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7151, in enumeration order. -/
def actions278 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5,
    6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4, 6, 5]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK278 : compactStabilizer (7151 : ActiveMask 5) = actions278 := by
  decide +kernel

theorem maskCount278 : (compactKeysOfMask (7151 : ActiveMask 5)
    (compactStabilizer (7151 : ActiveMask 5))).length = 25 := by
  rw [actionsOK278, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7152, in enumeration order. -/
def actions279 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK279 : compactStabilizer (7152 : ActiveMask 5) = actions279 := by
  decide +kernel

theorem maskCount279 : (compactKeysOfMask (7152 : ActiveMask 5)
    (compactStabilizer (7152 : ActiveMask 5))).length = 24 := by
  rw [actionsOK279, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 34 of the active mask enumeration, in canonical order. -/
def maskPart34 : List (ActiveMask 5) := [7101, 7102, 7103, 7134, 7135, 7150, 7151, 7152]
/-- Part 34 of the canonical pattern counts, in the corresponding mask order. -/
def countPart34 : List Nat := [34, 34, 42, 0, 0, 20, 25, 24]

theorem partCheck34 : maskPart34.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart34 := by
  simp only [maskPart34, countPart34, List.map_cons, List.map_nil, maskCount272, maskCount273,
    maskCount274, maskCount275, maskCount276, maskCount277, maskCount278, maskCount279]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part035 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 7153, in enumeration order. -/
def actions280 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK280 : compactStabilizer (7153 : ActiveMask 5) = actions280 := by
  decide +kernel

theorem maskCount280 : (compactKeysOfMask (7153 : ActiveMask 5)
    (compactStabilizer (7153 : ActiveMask 5))).length = 31 := by
  rw [actionsOK280, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7154, in enumeration order. -/
def actions281 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK281 : compactStabilizer (7154 : ActiveMask 5) = actions281 := by
  decide +kernel

theorem maskCount281 : (compactKeysOfMask (7154 : ActiveMask 5)
    (compactStabilizer (7154 : ActiveMask 5))).length = 31 := by
  rw [actionsOK281, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7155, in enumeration order. -/
def actions282 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK282 : compactStabilizer (7155 : ActiveMask 5) = actions282 := by
  decide +kernel

theorem maskCount282 : (compactKeysOfMask (7155 : ActiveMask 5)
    (compactStabilizer (7155 : ActiveMask 5))).length = 39 := by
  rw [actionsOK282, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7156, in enumeration order. -/
def actions283 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK283 : compactStabilizer (7156 : ActiveMask 5) = actions283 := by
  decide +kernel

theorem maskCount283 : (compactKeysOfMask (7156 : ActiveMask 5)
    (compactStabilizer (7156 : ActiveMask 5))).length = 45 := by
  rw [actionsOK283, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7157, in enumeration order. -/
def actions284 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK284 : compactStabilizer (7157 : ActiveMask 5) = actions284 := by
  decide +kernel

theorem maskCount284 : (compactKeysOfMask (7157 : ActiveMask 5)
    (compactStabilizer (7157 : ActiveMask 5))).length = 55 := by
  rw [actionsOK284, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7158, in enumeration order. -/
def actions285 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK285 : compactStabilizer (7158 : ActiveMask 5) = actions285 := by
  decide +kernel

theorem maskCount285 : (compactKeysOfMask (7158 : ActiveMask 5)
    (compactStabilizer (7158 : ActiveMask 5))).length = 55 := by
  rw [actionsOK285, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7159, in enumeration order. -/
def actions286 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩
]

theorem actionsOK286 : compactStabilizer (7159 : ActiveMask 5) = actions286 := by
  decide +kernel

theorem maskCount286 : (compactKeysOfMask (7159 : ActiveMask 5)
    (compactStabilizer (7159 : ActiveMask 5))).length = 66 := by
  rw [actionsOK286, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7164, in enumeration order. -/
def actions287 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK287 : compactStabilizer (7164 : ActiveMask 5) = actions287 := by
  decide +kernel

theorem maskCount287 : (compactKeysOfMask (7164 : ActiveMask 5)
    (compactStabilizer (7164 : ActiveMask 5))).length = 34 := by
  rw [actionsOK287, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 35 of the active mask enumeration, in canonical order. -/
def maskPart35 : List (ActiveMask 5) := [7153, 7154, 7155, 7156, 7157, 7158, 7159, 7164]
/-- Part 35 of the canonical pattern counts, in the corresponding mask order. -/
def countPart35 : List Nat := [31, 31, 39, 45, 55, 55, 66, 34]

theorem partCheck35 : maskPart35.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart35 := by
  simp only [maskPart35, countPart35, List.map_cons, List.map_nil, maskCount280, maskCount281,
    maskCount282, maskCount283, maskCount284, maskCount285, maskCount286, maskCount287]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part036 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 7165, in enumeration order. -/
def actions288 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK288 : compactStabilizer (7165 : ActiveMask 5) = actions288 := by
  decide +kernel

theorem maskCount288 : (compactKeysOfMask (7165 : ActiveMask 5)
    (compactStabilizer (7165 : ActiveMask 5))).length = 42 := by
  rw [actionsOK288, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7166, in enumeration order. -/
def actions289 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK289 : compactStabilizer (7166 : ActiveMask 5) = actions289 := by
  decide +kernel

theorem maskCount289 : (compactKeysOfMask (7166 : ActiveMask 5)
    (compactStabilizer (7166 : ActiveMask 5))).length = 42 := by
  rw [actionsOK289, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7167, in enumeration order. -/
def actions290 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩
]

theorem actionsOK290 : compactStabilizer (7167 : ActiveMask 5) = actions290 := by
  decide +kernel

theorem maskCount290 : (compactKeysOfMask (7167 : ActiveMask 5)
    (compactStabilizer (7167 : ActiveMask 5))).length = 51 := by
  rw [actionsOK290, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7740, in enumeration order. -/
def actions291 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 5, 6, 3, 4], #[0, 2, 1, 5, 6, 3, 4]⟩, ⟨#[0, 2, 1, 5, 6, 4, 3], #[0, 2, 1, 6, 5, 3,
    4]⟩, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩, ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1,
    5, 6, 4, 3]⟩
]

theorem actionsOK291 : compactStabilizer (7740 : ActiveMask 5) = actions291 := by
  decide +kernel

theorem maskCount291 : (compactKeysOfMask (7740 : ActiveMask 5)
    (compactStabilizer (7740 : ActiveMask 5))).length = 9 := by
  rw [actionsOK291, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7741, in enumeration order. -/
def actions292 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK292 : compactStabilizer (7741 : ActiveMask 5) = actions292 := by
  decide +kernel

theorem maskCount292 : (compactKeysOfMask (7741 : ActiveMask 5)
    (compactStabilizer (7741 : ActiveMask 5))).length = 21 := by
  rw [actionsOK292, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7743, in enumeration order. -/
def actions293 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 5, 6, 3, 4], #[0, 2, 1, 5, 6, 3, 4]⟩, ⟨#[0, 2, 1, 5, 6, 4, 3], #[0, 2, 1, 6, 5, 3,
    4]⟩, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩, ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1,
    5, 6, 4, 3]⟩
]

theorem actionsOK293 : compactStabilizer (7743 : ActiveMask 5) = actions293 := by
  decide +kernel

theorem maskCount293 : (compactKeysOfMask (7743 : ActiveMask 5)
    (compactStabilizer (7743 : ActiveMask 5))).length = 15 := by
  rw [actionsOK293, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7804, in enumeration order. -/
def actions294 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 5, 6, 3, 4], #[0, 2, 1, 5, 6, 3, 4]⟩, ⟨#[0, 2, 1, 5, 6, 4, 3], #[0, 2, 1, 6, 5, 3,
    4]⟩, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩, ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1,
    5, 6, 4, 3]⟩
]

theorem actionsOK294 : compactStabilizer (7804 : ActiveMask 5) = actions294 := by
  decide +kernel

theorem maskCount294 : (compactKeysOfMask (7804 : ActiveMask 5)
    (compactStabilizer (7804 : ActiveMask 5))).length = 12 := by
  rw [actionsOK294, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7805, in enumeration order. -/
def actions295 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK295 : compactStabilizer (7805 : ActiveMask 5) = actions295 := by
  decide +kernel

theorem maskCount295 : (compactKeysOfMask (7805 : ActiveMask 5)
    (compactStabilizer (7805 : ActiveMask 5))).length = 27 := by
  rw [actionsOK295, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 36 of the active mask enumeration, in canonical order. -/
def maskPart36 : List (ActiveMask 5) := [7165, 7166, 7167, 7740, 7741, 7743, 7804, 7805]
/-- Part 36 of the canonical pattern counts, in the corresponding mask order. -/
def countPart36 : List Nat := [42, 42, 51, 9, 21, 15, 12, 27]

theorem partCheck36 : maskPart36.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart36 := by
  simp only [maskPart36, countPart36, List.map_cons, List.map_nil, maskCount288, maskCount289,
    maskCount290, maskCount291, maskCount292, maskCount293, maskCount294, maskCount295]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part037 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 7807, in enumeration order. -/
def actions296 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[0, 1, 2, 4, 3, 5, 6], #[0, 1, 2, 4, 3, 5, 6]⟩, ⟨#[0, 1, 2, 4, 3, 6, 5], #[0, 1, 2,
    4, 3, 6, 5]⟩,
  ⟨#[0, 2, 1, 5, 6, 3, 4], #[0, 2, 1, 5, 6, 3, 4]⟩, ⟨#[0, 2, 1, 5, 6, 4, 3], #[0, 2, 1, 6, 5, 3,
    4]⟩, ⟨#[0, 2, 1, 6, 5, 4, 3], #[0, 2, 1, 6, 5, 4, 3]⟩, ⟨#[0, 2, 1, 6, 5, 3, 4], #[0, 2, 1,
    5, 6, 4, 3]⟩
]

theorem actionsOK296 : compactStabilizer (7807 : ActiveMask 5) = actions296 := by
  decide +kernel

theorem maskCount296 : (compactKeysOfMask (7807 : ActiveMask 5)
    (compactStabilizer (7807 : ActiveMask 5))).length = 19 := by
  rw [actionsOK296, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7860, in enumeration order. -/
def actions297 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    3, 4, 6, 5]⟩
]

theorem actionsOK297 : compactStabilizer (7860 : ActiveMask 5) = actions297 := by
  decide +kernel

theorem maskCount297 : (compactKeysOfMask (7860 : ActiveMask 5)
    (compactStabilizer (7860 : ActiveMask 5))).length = 15 := by
  rw [actionsOK297, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7861, in enumeration order. -/
def actions298 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    3, 4, 6, 5]⟩
]

theorem actionsOK298 : compactStabilizer (7861 : ActiveMask 5) = actions298 := by
  decide +kernel

theorem maskCount298 : (compactKeysOfMask (7861 : ActiveMask 5)
    (compactStabilizer (7861 : ActiveMask 5))).length = 20 := by
  rw [actionsOK298, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7862, in enumeration order. -/
def actions299 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK299 : compactStabilizer (7862 : ActiveMask 5) = actions299 := by
  decide +kernel

theorem maskCount299 : (compactKeysOfMask (7862 : ActiveMask 5)
    (compactStabilizer (7862 : ActiveMask 5))).length = 31 := by
  rw [actionsOK299, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7863, in enumeration order. -/
def actions300 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK300 : compactStabilizer (7863 : ActiveMask 5) = actions300 := by
  decide +kernel

theorem maskCount300 : (compactKeysOfMask (7863 : ActiveMask 5)
    (compactStabilizer (7863 : ActiveMask 5))).length = 39 := by
  rw [actionsOK300, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7864, in enumeration order. -/
def actions301 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK301 : compactStabilizer (7864 : ActiveMask 5) = actions301 := by
  decide +kernel

theorem maskCount301 : (compactKeysOfMask (7864 : ActiveMask 5)
    (compactStabilizer (7864 : ActiveMask 5))).length = 14 := by
  rw [actionsOK301, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7865, in enumeration order. -/
def actions302 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK302 : compactStabilizer (7865 : ActiveMask 5) = actions302 := by
  decide +kernel

theorem maskCount302 : (compactKeysOfMask (7865 : ActiveMask 5)
    (compactStabilizer (7865 : ActiveMask 5))).length = 18 := by
  rw [actionsOK302, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7866, in enumeration order. -/
def actions303 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK303 : compactStabilizer (7866 : ActiveMask 5) = actions303 := by
  decide +kernel

theorem maskCount303 : (compactKeysOfMask (7866 : ActiveMask 5)
    (compactStabilizer (7866 : ActiveMask 5))).length = 31 := by
  rw [actionsOK303, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 37 of the active mask enumeration, in canonical order. -/
def maskPart37 : List (ActiveMask 5) := [7807, 7860, 7861, 7862, 7863, 7864, 7865, 7866]
/-- Part 37 of the canonical pattern counts, in the corresponding mask order. -/
def countPart37 : List Nat := [19, 15, 20, 31, 39, 14, 18, 31]

theorem partCheck37 : maskPart37.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart37 := by
  simp only [maskPart37, countPart37, List.map_cons, List.map_nil, maskCount296, maskCount297,
    maskCount298, maskCount299, maskCount300, maskCount301, maskCount302, maskCount303]

end EN.Certificate.ReplayCompact.Counts7
end

/- EN.Certificate.ReplayCompact.Counts7Part038 -/
section
namespace EN.Certificate.ReplayCompact.Counts7

/-- The automorphisms of the active graph with mask 7867, in enumeration order. -/
def actions304 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK304 : compactStabilizer (7867 : ActiveMask 5) = actions304 := by
  decide +kernel

theorem maskCount304 : (compactKeysOfMask (7867 : ActiveMask 5)
    (compactStabilizer (7867 : ActiveMask 5))).length = 39 := by
  rw [actionsOK304, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7868, in enumeration order. -/
def actions305 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK305 : compactStabilizer (7868 : ActiveMask 5) = actions305 := by
  decide +kernel

theorem maskCount305 : (compactKeysOfMask (7868 : ActiveMask 5)
    (compactStabilizer (7868 : ActiveMask 5))).length = 31 := by
  rw [actionsOK305, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7869, in enumeration order. -/
def actions306 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK306 : compactStabilizer (7869 : ActiveMask 5) = actions306 := by
  decide +kernel

theorem maskCount306 : (compactKeysOfMask (7869 : ActiveMask 5)
    (compactStabilizer (7869 : ActiveMask 5))).length = 39 := by
  rw [actionsOK306, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7870, in enumeration order. -/
def actions307 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK307 : compactStabilizer (7870 : ActiveMask 5) = actions307 := by
  decide +kernel

theorem maskCount307 : (compactKeysOfMask (7870 : ActiveMask 5)
    (compactStabilizer (7870 : ActiveMask 5))).length = 39 := by
  rw [actionsOK307, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7871, in enumeration order. -/
def actions308 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6, 5]⟩
]

theorem actionsOK308 : compactStabilizer (7871 : ActiveMask 5) = actions308 := by
  decide +kernel

theorem maskCount308 : (compactKeysOfMask (7871 : ActiveMask 5)
    (compactStabilizer (7871 : ActiveMask 5))).length = 48 := by
  rw [actionsOK308, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7926, in enumeration order. -/
def actions309 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    3, 4, 6, 5]⟩
]

theorem actionsOK309 : compactStabilizer (7926 : ActiveMask 5) = actions309 := by
  decide +kernel

theorem maskCount309 : (compactKeysOfMask (7926 : ActiveMask 5)
    (compactStabilizer (7926 : ActiveMask 5))).length = 23 := by
  rw [actionsOK309, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7927, in enumeration order. -/
def actions310 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]⟩, ⟨#[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    3, 4, 6, 5]⟩
]

theorem actionsOK310 : compactStabilizer (7927 : ActiveMask 5) = actions310 := by
  decide +kernel

theorem maskCount310 : (compactKeysOfMask (7927 : ActiveMask 5)
    (compactStabilizer (7927 : ActiveMask 5))).length = 29 := by
  rw [actionsOK310, compactKeysOfMask_seven_eq]
  decide +kernel

/-- The automorphisms of the active graph with mask 7930, in enumeration order. -/
def actions311 : List CompactAction := [
  ⟨#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 5, 6]⟩, ⟨#[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 4, 6,
    5]⟩, ⟨#[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 3, 5, 6]⟩, ⟨#[1, 0, 2, 4, 3, 6, 5], #[1, 0, 2,
    4, 3, 6, 5]⟩
]

theorem actionsOK311 : compactStabilizer (7930 : ActiveMask 5) = actions311 := by
  decide +kernel

theorem maskCount311 : (compactKeysOfMask (7930 : ActiveMask 5)
    (compactStabilizer (7930 : ActiveMask 5))).length = 22 := by
  rw [actionsOK311, compactKeysOfMask_seven_eq]
  decide +kernel

/-- Part 38 of the active mask enumeration, in canonical order. -/
def maskPart38 : List (ActiveMask 5) := [7867, 7868, 7869, 7870, 7871, 7926, 7927, 7930]
/-- Part 38 of the canonical pattern counts, in the corresponding mask order. -/
def countPart38 : List Nat := [39, 31, 39, 39, 48, 23, 29, 22]

theorem partCheck38 : maskPart38.map (fun m =>
    (compactKeysOfMask m (compactStabilizer m)).length) = countPart38 := by
  simp only [maskPart38, countPart38, List.map_cons, List.map_nil, maskCount304, maskCount305,
    maskCount306, maskCount307, maskCount308, maskCount309, maskCount310, maskCount311]

end EN.Certificate.ReplayCompact.Counts7
end
