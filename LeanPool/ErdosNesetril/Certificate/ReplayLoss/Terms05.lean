/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module
public import LeanPool.ErdosNesetril.Certificate.ReplayLoss.Targets

/-! Verify a component of the rational objective in the loss inequality. -/

@[expose] public section

/- EN.Certificate.ReplayLoss.Terms05 -/
section
namespace EN.Certificate.ReplayLoss


/-- Batch 5 of the finite inputs to the weighted certificate objective. -/
def inputs5 : List ObjectiveInput := [
  ((2, ⟨35, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨37, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨39, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨41, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨43, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨45, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨47, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨49, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨51, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨53, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨55, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨57, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨59, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨61, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1),
  ((2, ⟨63, (0, 1), (2, 3), #[0, 0, 0, 2]⟩), mkRat (1) 1)
]

theorem inputsMatch5 : replayDeletionInputs (leaves₂ 3 3) (by decide) (1) = inputs5 := by
  decide +kernel

/-- The checked relabeling witnesses stored with local entry 5. -/
def witnesses5 : List (Nat × ReplayPermutation) := [
  (3, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩),
  (6, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩),
  (11, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩),
  (3, ⟨#[2, 1, 0, 3], #[2, 1, 0, 3]⟩),
  (9, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩),
  (18, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩),
  (22, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩),
  (6, ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩),
  (18, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩),
  (15, ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩),
  (25, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩),
  (11, ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩),
  (22, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩),
  (25, ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩),
  (28, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)
]

/-- The weighted canonical pattern terms in objective batch 5. -/
def terms5 : List (PatternKey × ℚ) := [
  (⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, mkRat (1) 1),
  (⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, mkRat (1) 1),
  (⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, mkRat (1) 1),
  (⟨4, 13, 2, 3, #[0, 0, 0, 2]⟩, mkRat (1) 1),
  (⟨4, 15, 2, 3, #[0, 0, 0, 2]⟩, mkRat (1) 1),
  (⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, mkRat (1) 1),
  (⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, mkRat (1) 1),
  (⟨4, 13, 2, 3, #[0, 2, 0, 0]⟩, mkRat (1) 1),
  (⟨4, 30, 1, 4, #[0, 0, 0, 2]⟩, mkRat (1) 1),
  (⟨4, 15, 2, 3, #[2, 0, 0, 0]⟩, mkRat (1) 1),
  (⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, mkRat (1) 1),
  (⟨4, 15, 2, 3, #[0, 0, 2, 0]⟩, mkRat (1) 1),
  (⟨4, 31, 1, 4, #[0, 0, 0, 2]⟩, mkRat (1) 1),
  (⟨4, 31, 1, 4, #[0, 2, 0, 0]⟩, mkRat (1) 1),
  (⟨4, 63, 0, 5, #[0, 0, 0, 2]⟩, mkRat (1) 1)
]

theorem termWitnesses5 :
    replayObjectiveWithWitnesses targets inputs5 witnesses5 = some terms5 := by
  decide +kernel

theorem termsMatch5 : replayObjectiveKeys inputs5 = terms5 :=
  replayObjectiveWithWitnesses_sound targets targetsValid _ _ _ termWitnesses5

end EN.Certificate.ReplayLoss
end

/- EN.Certificate.ReplayLoss.Terms06 -/
section
namespace EN.Certificate.ReplayLoss


/-- Batch 6 of the finite inputs to the weighted certificate objective. -/
def inputs6 : List ObjectiveInput := [
  ((2, ⟨35, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨37, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨39, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨41, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨43, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨45, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨47, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨49, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨51, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨53, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨55, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨57, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨59, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨61, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1),
  ((2, ⟨63, (0, 1), (2, 3), #[0, 0, 1, 1]⟩), mkRat (2) 1)
]

theorem inputsMatch6 : replayDeletionInputs (leaves₂ 2 3) (by decide) (2) = inputs6 := by
  decide +kernel

/-- The checked relabeling witnesses stored with local entry 6. -/
def witnesses6 : List (Nat × ReplayPermutation) := [
  (5, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩),
  (5, ⟨#[0, 3, 2, 1], #[0, 3, 2, 1]⟩),
  (12, ⟨#[0, 3, 1, 2], #[0, 2, 3, 1]⟩),
  (5, ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩),
  (14, ⟨#[1, 2, 0, 3], #[2, 0, 1, 3]⟩),
  (19, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩),
  (24, ⟨#[0, 2, 1, 3], #[0, 2, 1, 3]⟩),
  (5, ⟨#[3, 0, 2, 1], #[1, 3, 2, 0]⟩),
  (19, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩),
  (14, ⟨#[1, 2, 3, 0], #[3, 0, 1, 2]⟩),
  (24, ⟨#[0, 2, 3, 1], #[0, 3, 1, 2]⟩),
  (12, ⟨#[3, 0, 1, 2], #[1, 2, 3, 0]⟩),
  (24, ⟨#[2, 0, 1, 3], #[1, 2, 0, 3]⟩),
  (24, ⟨#[2, 0, 3, 1], #[1, 3, 0, 2]⟩),
  (29, ⟨#[0, 1, 2, 3], #[0, 1, 2, 3]⟩)
]

/-- The weighted canonical pattern terms in objective batch 6. -/
def terms6 : List (PatternKey × ℚ) := [
  (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, mkRat (2) 1),
  (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, mkRat (2) 1),
  (⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, mkRat (2) 1),
  (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, mkRat (2) 1),
  (⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 13, 2, 3, #[0, 1, 1, 0]⟩, mkRat (2) 1),
  (⟨4, 30, 1, 4, #[0, 1, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 15, 2, 3, #[1, 0, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 15, 2, 3, #[0, 1, 1, 0]⟩, mkRat (2) 1),
  (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 31, 1, 4, #[0, 1, 0, 1]⟩, mkRat (2) 1),
  (⟨4, 63, 0, 5, #[0, 0, 1, 1]⟩, mkRat (2) 1)
]

theorem termWitnesses6 :
    replayObjectiveWithWitnesses targets inputs6 witnesses6 = some terms6 := by
  decide +kernel

theorem termsMatch6 : replayObjectiveKeys inputs6 = terms6 :=
  replayObjectiveWithWitnesses_sound targets targetsValid _ _ _ termWitnesses6

end EN.Certificate.ReplayLoss
end

/- EN.Certificate.ReplayLoss.Terms07 -/
section
namespace EN.Certificate.ReplayLoss


/-- Batch 7 of the finite inputs to the weighted certificate objective. -/
def inputs7 : List ObjectiveInput := [
  ((3, ⟨393, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨449, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨457, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨905, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨961, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨969, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2)
]

theorem inputsMatch7 : replaySurvivalInputs 1 (fun _ => 2) (by decide) (by decide) (leaves₀) (by
    decide) (-1 / 2) = inputs7 := by
  decide +kernel

/-- The checked relabeling witnesses stored with local entry 7. -/
def witnesses7 : List (Nat × ReplayPermutation) := [
  (30, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩),
  (30, ⟨#[3, 1, 0, 4, 2], #[2, 1, 4, 0, 3]⟩),
  (33, ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩),
  (33, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩),
  (33, ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩),
  (37, ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩)
]

/-- The weighted canonical pattern terms in objective batch 7. -/
def terms7 : List (PatternKey × ℚ) := [
  (⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2)
]

theorem termWitnesses7 :
    replayObjectiveWithWitnesses targets inputs7 witnesses7 = some terms7 := by
  decide +kernel

theorem termsMatch7 : replayObjectiveKeys inputs7 = terms7 :=
  replayObjectiveWithWitnesses_sound targets targetsValid _ _ _ termWitnesses7

end EN.Certificate.ReplayLoss
end

/- EN.Certificate.ReplayLoss.Terms08 -/
section
namespace EN.Certificate.ReplayLoss


/-- Batch 8 of the finite inputs to the weighted certificate objective. -/
def inputs8 : List ObjectiveInput := [
  ((3, ⟨649, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨705, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨713, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨905, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨961, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2),
  ((3, ⟨969, (0, 1), (2, 3), #[0, 0, 0, 0, 0]⟩), mkRat (-1) 2)
]

theorem inputsMatch8 : replaySurvivalInputs 1 (fun _ => 3) (by decide) (by decide) (leaves₀) (by
    decide) (-1 / 2) = inputs8 := by
  decide +kernel

/-- The checked relabeling witnesses stored with local entry 8. -/
def witnesses8 : List (Nat × ReplayPermutation) := [
  (30, ⟨#[0, 4, 3, 1, 2], #[0, 3, 4, 2, 1]⟩),
  (30, ⟨#[3, 1, 4, 0, 2], #[3, 1, 4, 0, 2]⟩),
  (33, ⟨#[2, 3, 4, 0, 1], #[3, 4, 0, 1, 2]⟩),
  (33, ⟨#[0, 4, 2, 3, 1], #[0, 4, 2, 3, 1]⟩),
  (33, ⟨#[4, 0, 2, 3, 1], #[1, 4, 2, 3, 0]⟩),
  (37, ⟨#[1, 4, 2, 3, 0], #[4, 0, 2, 3, 1]⟩)
]

/-- The weighted canonical pattern terms in objective batch 8. -/
def terms8 : List (PatternKey × ℚ) := [
  (⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 58, 3, 5, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 185, 3, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2),
  (⟨5, 207, 6, 7, #[0, 0, 0, 0, 0]⟩, mkRat (-1) 2)
]

theorem termWitnesses8 :
    replayObjectiveWithWitnesses targets inputs8 witnesses8 = some terms8 := by
  decide +kernel

theorem termsMatch8 : replayObjectiveKeys inputs8 = terms8 :=
  replayObjectiveWithWitnesses_sound targets targetsValid _ _ _ termWitnesses8

end EN.Certificate.ReplayLoss
end

/- EN.Certificate.ReplayLoss.Terms09 -/
section
namespace EN.Certificate.ReplayLoss


/-- Batch 9 of the finite inputs to the weighted certificate objective. -/
def inputs9 : List ObjectiveInput := [
  ((3, ⟨393, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩), mkRat (-2) 1),
  ((3, ⟨449, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩), mkRat (-2) 1),
  ((3, ⟨457, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩), mkRat (-2) 1),
  ((3, ⟨905, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩), mkRat (-2) 1),
  ((3, ⟨961, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩), mkRat (-2) 1),
  ((3, ⟨969, (0, 1), (2, 3), #[0, 0, 1, 0, 0]⟩), mkRat (-2) 1)
]

theorem inputsMatch9 : replaySurvivalInputs 1 (fun _ => 2) (by decide) (by decide) (leaves₁ 2)
    (by decide) (-2) = inputs9 := by
  decide +kernel

/-- The checked relabeling witnesses stored with local entry 9. -/
def witnesses9 : List (Nat × ReplayPermutation) := [
  (32, ⟨#[0, 4, 1, 3, 2], #[0, 2, 4, 3, 1]⟩),
  (32, ⟨#[4, 0, 1, 3, 2], #[1, 2, 4, 3, 0]⟩),
  (36, ⟨#[2, 3, 0, 4, 1], #[2, 4, 0, 1, 3]⟩),
  (35, ⟨#[0, 4, 3, 2, 1], #[0, 4, 3, 2, 1]⟩),
  (35, ⟨#[4, 0, 3, 2, 1], #[1, 4, 3, 2, 0]⟩),
  (38, ⟨#[2, 3, 4, 1, 0], #[4, 3, 0, 1, 2]⟩)
]

/-- The weighted canonical pattern terms in objective batch 9. -/
def terms9 : List (PatternKey × ℚ) := [
  (⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, mkRat (-2) 1),
  (⟨5, 58, 3, 5, #[0, 1, 0, 0, 0]⟩, mkRat (-2) 1),
  (⟨5, 185, 3, 7, #[1, 0, 0, 0, 0]⟩, mkRat (-2) 1),
  (⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, mkRat (-2) 1),
  (⟨5, 185, 3, 7, #[0, 0, 0, 1, 0]⟩, mkRat (-2) 1),
  (⟨5, 207, 6, 7, #[0, 0, 0, 0, 1]⟩, mkRat (-2) 1)
]

theorem termWitnesses9 :
    replayObjectiveWithWitnesses targets inputs9 witnesses9 = some terms9 := by
  decide +kernel

theorem termsMatch9 : replayObjectiveKeys inputs9 = terms9 :=
  replayObjectiveWithWitnesses_sound targets targetsValid _ _ _ termWitnesses9

end EN.Certificate.ReplayLoss
end
