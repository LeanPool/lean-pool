/-
Copyright (c) 2026 Abhishek Methuku. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Abhishek Methuku
-/
/- Modified by Lean Pool contributors for the pinned Lean and Mathlib versions. -/
module

public import LeanPool.ErdosNesetril.Certificate.ReplayFastTargetImages

/-! Verify packed vertex images used in graph-mask relabelling. -/

@[expose] public section

section
namespace EN.Certificate.ReplayFastImages.Mask0259965



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 5,
    4, 6], #[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 6, 5, 4], #[1, 0, 3, 2,
    4, 5, 6], #[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3,
    2, 6, 4, 5], #[1, 0, 3, 2, 6, 5, 4]]

theorem images_eq : fastTargetImages (259965 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0259965
end

section
namespace EN.Certificate.ReplayFastImages.Mask0259967



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 5,
    4, 6], #[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 6, 5, 4], #[0, 2, 1, 3,
    4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1,
    3, 6, 4, 5], #[0, 2, 1, 3, 6, 5, 4]]

theorem images_eq : fastTargetImages (259967 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0259967
end

section
namespace EN.Certificate.ReplayFastImages.Mask0260094



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 5,
    4, 6], #[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 6, 5, 4], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3,
    2, 6, 4, 5], #[0, 1, 3, 2, 6, 5, 4], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 6, 5], #[1, 0,
    2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 6, 5, 4], #[1,
    0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 6, 4],
    #[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 6, 5, 4], #[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 6,
    5], #[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5], #[2, 3, 0, 1, 6,
    5, 4], #[2, 3, 1, 0, 4, 5, 6], #[2, 3, 1, 0, 4, 6, 5], #[2, 3, 1, 0, 5, 4, 6], #[2, 3, 1, 0,
    5, 6, 4], #[2, 3, 1, 0, 6, 4, 5], #[2, 3, 1, 0, 6, 5, 4], #[3, 2, 0, 1, 4, 5, 6], #[3, 2, 0,
    1, 4, 6, 5], #[3, 2, 0, 1, 5, 4, 6], #[3, 2, 0, 1, 5, 6, 4], #[3, 2, 0, 1, 6, 4, 5], #[3, 2,
    0, 1, 6, 5, 4], #[3, 2, 1, 0, 4, 5, 6], #[3, 2, 1, 0, 4, 6, 5], #[3, 2, 1, 0, 5, 4, 6], #[3,
    2, 1, 0, 5, 6, 4], #[3, 2, 1, 0, 6, 4, 5], #[3, 2, 1, 0, 6, 5, 4]]

theorem images_eq : fastTargetImages (260094 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0260094
end

section
namespace EN.Certificate.ReplayFastImages.Mask0260095



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 5,
    4, 6], #[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 6, 5, 4], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3,
    2, 6, 4, 5], #[0, 1, 3, 2, 6, 5, 4], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 6, 5], #[1, 0,
    2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 6, 5, 4], #[1,
    0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 6, 4],
    #[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 6, 5, 4]]

theorem images_eq : fastTargetImages (260095 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0260095
end

section
namespace EN.Certificate.ReplayFastImages.Mask0262143



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 5,
    4, 6], #[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 6, 5, 4], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 2, 5, 6, 4], #[0, 1, 3,
    2, 6, 4, 5], #[0, 1, 3, 2, 6, 5, 4], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2,
    1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1, 3, 6, 4, 5], #[0, 2, 1, 3, 6, 5, 4], #[0,
    2, 3, 1, 4, 5, 6], #[0, 2, 3, 1, 4, 6, 5], #[0, 2, 3, 1, 5, 4, 6], #[0, 2, 3, 1, 5, 6, 4],
    #[0, 2, 3, 1, 6, 4, 5], #[0, 2, 3, 1, 6, 5, 4], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 1, 2, 4, 6,
    5], #[0, 3, 1, 2, 5, 4, 6], #[0, 3, 1, 2, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5], #[0, 3, 1, 2, 6,
    5, 4], #[0, 3, 2, 1, 4, 5, 6], #[0, 3, 2, 1, 4, 6, 5], #[0, 3, 2, 1, 5, 4, 6], #[0, 3, 2, 1,
    5, 6, 4], #[0, 3, 2, 1, 6, 4, 5], #[0, 3, 2, 1, 6, 5, 4], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2,
    3, 4, 6, 5], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5], #[1, 0,
    2, 3, 6, 5, 4], #[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5], #[1, 0, 3, 2, 5, 4, 6], #[1,
    0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 6, 5, 4], #[1, 2, 0, 3, 4, 5, 6],
    #[1, 2, 0, 3, 4, 6, 5], #[1, 2, 0, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 6, 4], #[1, 2, 0, 3, 6, 4,
    5], #[1, 2, 0, 3, 6, 5, 4], #[1, 2, 3, 0, 4, 5, 6], #[1, 2, 3, 0, 4, 6, 5], #[1, 2, 3, 0, 5,
    4, 6], #[1, 2, 3, 0, 5, 6, 4], #[1, 2, 3, 0, 6, 4, 5], #[1, 2, 3, 0, 6, 5, 4], #[1, 3, 0, 2,
    4, 5, 6], #[1, 3, 0, 2, 4, 6, 5], #[1, 3, 0, 2, 5, 4, 6], #[1, 3, 0, 2, 5, 6, 4], #[1, 3, 0,
    2, 6, 4, 5], #[1, 3, 0, 2, 6, 5, 4], #[1, 3, 2, 0, 4, 5, 6], #[1, 3, 2, 0, 4, 6, 5], #[1, 3,
    2, 0, 5, 4, 6], #[1, 3, 2, 0, 5, 6, 4], #[1, 3, 2, 0, 6, 4, 5], #[1, 3, 2, 0, 6, 5, 4], #[2,
    0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 6, 5], #[2, 0, 1, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 6, 4],
    #[2, 0, 1, 3, 6, 4, 5], #[2, 0, 1, 3, 6, 5, 4], #[2, 0, 3, 1, 4, 5, 6], #[2, 0, 3, 1, 4, 6,
    5], #[2, 0, 3, 1, 5, 4, 6], #[2, 0, 3, 1, 5, 6, 4], #[2, 0, 3, 1, 6, 4, 5], #[2, 0, 3, 1, 6,
    5, 4], #[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 6, 5], #[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 3,
    5, 6, 4], #[2, 1, 0, 3, 6, 4, 5], #[2, 1, 0, 3, 6, 5, 4], #[2, 1, 3, 0, 4, 5, 6], #[2, 1, 3,
    0, 4, 6, 5], #[2, 1, 3, 0, 5, 4, 6], #[2, 1, 3, 0, 5, 6, 4], #[2, 1, 3, 0, 6, 4, 5], #[2, 1,
    3, 0, 6, 5, 4], #[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 6, 5], #[2, 3, 0, 1, 5, 4, 6], #[2,
    3, 0, 1, 5, 6, 4], #[2, 3, 0, 1, 6, 4, 5], #[2, 3, 0, 1, 6, 5, 4], #[2, 3, 1, 0, 4, 5, 6],
    #[2, 3, 1, 0, 4, 6, 5], #[2, 3, 1, 0, 5, 4, 6], #[2, 3, 1, 0, 5, 6, 4], #[2, 3, 1, 0, 6, 4,
    5], #[2, 3, 1, 0, 6, 5, 4], #[3, 0, 1, 2, 4, 5, 6], #[3, 0, 1, 2, 4, 6, 5], #[3, 0, 1, 2, 5,
    4, 6], #[3, 0, 1, 2, 5, 6, 4], #[3, 0, 1, 2, 6, 4, 5], #[3, 0, 1, 2, 6, 5, 4], #[3, 0, 2, 1,
    4, 5, 6], #[3, 0, 2, 1, 4, 6, 5], #[3, 0, 2, 1, 5, 4, 6], #[3, 0, 2, 1, 5, 6, 4], #[3, 0, 2,
    1, 6, 4, 5], #[3, 0, 2, 1, 6, 5, 4], #[3, 1, 0, 2, 4, 5, 6], #[3, 1, 0, 2, 4, 6, 5], #[3, 1,
    0, 2, 5, 4, 6], #[3, 1, 0, 2, 5, 6, 4], #[3, 1, 0, 2, 6, 4, 5], #[3, 1, 0, 2, 6, 5, 4], #[3,
    1, 2, 0, 4, 5, 6], #[3, 1, 2, 0, 4, 6, 5], #[3, 1, 2, 0, 5, 4, 6], #[3, 1, 2, 0, 5, 6, 4],
    #[3, 1, 2, 0, 6, 4, 5], #[3, 1, 2, 0, 6, 5, 4], #[3, 2, 0, 1, 4, 5, 6], #[3, 2, 0, 1, 4, 6,
    5], #[3, 2, 0, 1, 5, 4, 6], #[3, 2, 0, 1, 5, 6, 4], #[3, 2, 0, 1, 6, 4, 5], #[3, 2, 0, 1, 6,
    5, 4], #[3, 2, 1, 0, 4, 5, 6], #[3, 2, 1, 0, 4, 6, 5], #[3, 2, 1, 0, 5, 4, 6], #[3, 2, 1, 0,
    5, 6, 4], #[3, 2, 1, 0, 6, 4, 5], #[3, 2, 1, 0, 6, 5, 4]]

theorem images_eq : fastTargetImages (262143 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0262143
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375777



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 3, 4, 5, 2, 6], #[0, 1, 3,
    5, 2, 4, 6], #[0, 1, 3, 5, 4, 2, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 2, 5, 3, 6], #[0, 1,
    4, 3, 2, 5, 6], #[0, 1, 4, 3, 5, 2, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0,
    1, 5, 2, 3, 4, 6], #[0, 1, 5, 2, 4, 3, 6], #[0, 1, 5, 3, 2, 4, 6], #[0, 1, 5, 3, 4, 2, 6],
    #[0, 1, 5, 4, 2, 3, 6], #[0, 1, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (375777 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375777
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375779



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 2, 1, 3,
    4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1,
    5, 3, 4, 6], #[0, 2, 1, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (375779 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375779
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375783



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 3, 1,
    4, 5, 6], #[0, 2, 3, 1, 5, 4, 6], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 1, 2, 5, 4, 6], #[0, 3, 2,
    1, 4, 5, 6], #[0, 3, 2, 1, 5, 4, 6]]

theorem images_eq : fastTargetImages (375783 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375783
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375791



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 3, 2, 5, 6], #[0, 2, 1, 3,
    4, 5, 6], #[0, 2, 1, 4, 3, 5, 6], #[0, 2, 3, 1, 4, 5, 6], #[0, 2, 3, 4, 1, 5, 6], #[0, 2, 4,
    1, 3, 5, 6], #[0, 2, 4, 3, 1, 5, 6], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 1, 4, 2, 5, 6], #[0, 3,
    2, 1, 4, 5, 6], #[0, 3, 2, 4, 1, 5, 6], #[0, 3, 4, 1, 2, 5, 6], #[0, 3, 4, 2, 1, 5, 6], #[0,
    4, 1, 2, 3, 5, 6], #[0, 4, 1, 3, 2, 5, 6], #[0, 4, 2, 1, 3, 5, 6], #[0, 4, 2, 3, 1, 5, 6],
    #[0, 4, 3, 1, 2, 5, 6], #[0, 4, 3, 2, 1, 5, 6]]

theorem images_eq : fastTargetImages (375791 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375791
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375807



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 3, 4, 5, 2, 6], #[0, 1, 3,
    5, 2, 4, 6], #[0, 1, 3, 5, 4, 2, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 2, 5, 3, 6], #[0, 1,
    4, 3, 2, 5, 6], #[0, 1, 4, 3, 5, 2, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0,
    1, 5, 2, 3, 4, 6], #[0, 1, 5, 2, 4, 3, 6], #[0, 1, 5, 3, 2, 4, 6], #[0, 1, 5, 3, 4, 2, 6],
    #[0, 1, 5, 4, 2, 3, 6], #[0, 1, 5, 4, 3, 2, 6], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4,
    6], #[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1, 5, 4,
    3, 6], #[0, 2, 3, 1, 4, 5, 6], #[0, 2, 3, 1, 5, 4, 6], #[0, 2, 3, 4, 1, 5, 6], #[0, 2, 3, 4,
    5, 1, 6], #[0, 2, 3, 5, 1, 4, 6], #[0, 2, 3, 5, 4, 1, 6], #[0, 2, 4, 1, 3, 5, 6], #[0, 2, 4,
    1, 5, 3, 6], #[0, 2, 4, 3, 1, 5, 6], #[0, 2, 4, 3, 5, 1, 6], #[0, 2, 4, 5, 1, 3, 6], #[0, 2,
    4, 5, 3, 1, 6], #[0, 2, 5, 1, 3, 4, 6], #[0, 2, 5, 1, 4, 3, 6], #[0, 2, 5, 3, 1, 4, 6], #[0,
    2, 5, 3, 4, 1, 6], #[0, 2, 5, 4, 1, 3, 6], #[0, 2, 5, 4, 3, 1, 6], #[0, 3, 1, 2, 4, 5, 6],
    #[0, 3, 1, 2, 5, 4, 6], #[0, 3, 1, 4, 2, 5, 6], #[0, 3, 1, 4, 5, 2, 6], #[0, 3, 1, 5, 2, 4,
    6], #[0, 3, 1, 5, 4, 2, 6], #[0, 3, 2, 1, 4, 5, 6], #[0, 3, 2, 1, 5, 4, 6], #[0, 3, 2, 4, 1,
    5, 6], #[0, 3, 2, 4, 5, 1, 6], #[0, 3, 2, 5, 1, 4, 6], #[0, 3, 2, 5, 4, 1, 6], #[0, 3, 4, 1,
    2, 5, 6], #[0, 3, 4, 1, 5, 2, 6], #[0, 3, 4, 2, 1, 5, 6], #[0, 3, 4, 2, 5, 1, 6], #[0, 3, 4,
    5, 1, 2, 6], #[0, 3, 4, 5, 2, 1, 6], #[0, 3, 5, 1, 2, 4, 6], #[0, 3, 5, 1, 4, 2, 6], #[0, 3,
    5, 2, 1, 4, 6], #[0, 3, 5, 2, 4, 1, 6], #[0, 3, 5, 4, 1, 2, 6], #[0, 3, 5, 4, 2, 1, 6], #[0,
    4, 1, 2, 3, 5, 6], #[0, 4, 1, 2, 5, 3, 6], #[0, 4, 1, 3, 2, 5, 6], #[0, 4, 1, 3, 5, 2, 6],
    #[0, 4, 1, 5, 2, 3, 6], #[0, 4, 1, 5, 3, 2, 6], #[0, 4, 2, 1, 3, 5, 6], #[0, 4, 2, 1, 5, 3,
    6], #[0, 4, 2, 3, 1, 5, 6], #[0, 4, 2, 3, 5, 1, 6], #[0, 4, 2, 5, 1, 3, 6], #[0, 4, 2, 5, 3,
    1, 6], #[0, 4, 3, 1, 2, 5, 6], #[0, 4, 3, 1, 5, 2, 6], #[0, 4, 3, 2, 1, 5, 6], #[0, 4, 3, 2,
    5, 1, 6], #[0, 4, 3, 5, 1, 2, 6], #[0, 4, 3, 5, 2, 1, 6], #[0, 4, 5, 1, 2, 3, 6], #[0, 4, 5,
    1, 3, 2, 6], #[0, 4, 5, 2, 1, 3, 6], #[0, 4, 5, 2, 3, 1, 6], #[0, 4, 5, 3, 1, 2, 6], #[0, 4,
    5, 3, 2, 1, 6], #[0, 5, 1, 2, 3, 4, 6], #[0, 5, 1, 2, 4, 3, 6], #[0, 5, 1, 3, 2, 4, 6], #[0,
    5, 1, 3, 4, 2, 6], #[0, 5, 1, 4, 2, 3, 6], #[0, 5, 1, 4, 3, 2, 6], #[0, 5, 2, 1, 3, 4, 6],
    #[0, 5, 2, 1, 4, 3, 6], #[0, 5, 2, 3, 1, 4, 6], #[0, 5, 2, 3, 4, 1, 6], #[0, 5, 2, 4, 1, 3,
    6], #[0, 5, 2, 4, 3, 1, 6], #[0, 5, 3, 1, 2, 4, 6], #[0, 5, 3, 1, 4, 2, 6], #[0, 5, 3, 2, 1,
    4, 6], #[0, 5, 3, 2, 4, 1, 6], #[0, 5, 3, 4, 1, 2, 6], #[0, 5, 3, 4, 2, 1, 6], #[0, 5, 4, 1,
    2, 3, 6], #[0, 5, 4, 1, 3, 2, 6], #[0, 5, 4, 2, 1, 3, 6], #[0, 5, 4, 2, 3, 1, 6], #[0, 5, 4,
    3, 1, 2, 6], #[0, 5, 4, 3, 2, 1, 6]]

theorem images_eq : fastTargetImages (375807 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375807
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375843



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 6, 2, 3,
    4, 5, 1], #[0, 6, 2, 3, 5, 4, 1], #[0, 6, 2, 4, 3, 5, 1], #[0, 6, 2, 4, 5, 3, 1], #[0, 6, 2,
    5, 3, 4, 1], #[0, 6, 2, 5, 4, 3, 1]]

theorem images_eq : fastTargetImages (375843 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375843
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375847



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 5, 4, 1], #[0, 6, 3, 2,
    4, 5, 1], #[0, 6, 3, 2, 5, 4, 1]]

theorem images_eq : fastTargetImages (375847 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375847
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375855



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 3, 2, 5, 6], #[0, 6, 2, 3,
    4, 5, 1], #[0, 6, 2, 4, 3, 5, 1], #[0, 6, 3, 2, 4, 5, 1], #[0, 6, 3, 4, 2, 5, 1], #[0, 6, 4,
    2, 3, 5, 1], #[0, 6, 4, 3, 2, 5, 1]]

theorem images_eq : fastTargetImages (375855 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375855
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375871



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 3, 4, 5, 2, 6], #[0, 1, 3,
    5, 2, 4, 6], #[0, 1, 3, 5, 4, 2, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 2, 5, 3, 6], #[0, 1,
    4, 3, 2, 5, 6], #[0, 1, 4, 3, 5, 2, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0,
    1, 5, 2, 3, 4, 6], #[0, 1, 5, 2, 4, 3, 6], #[0, 1, 5, 3, 2, 4, 6], #[0, 1, 5, 3, 4, 2, 6],
    #[0, 1, 5, 4, 2, 3, 6], #[0, 1, 5, 4, 3, 2, 6], #[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 5, 4,
    1], #[0, 6, 2, 4, 3, 5, 1], #[0, 6, 2, 4, 5, 3, 1], #[0, 6, 2, 5, 3, 4, 1], #[0, 6, 2, 5, 4,
    3, 1], #[0, 6, 3, 2, 4, 5, 1], #[0, 6, 3, 2, 5, 4, 1], #[0, 6, 3, 4, 2, 5, 1], #[0, 6, 3, 4,
    5, 2, 1], #[0, 6, 3, 5, 2, 4, 1], #[0, 6, 3, 5, 4, 2, 1], #[0, 6, 4, 2, 3, 5, 1], #[0, 6, 4,
    2, 5, 3, 1], #[0, 6, 4, 3, 2, 5, 1], #[0, 6, 4, 3, 5, 2, 1], #[0, 6, 4, 5, 2, 3, 1], #[0, 6,
    4, 5, 3, 2, 1], #[0, 6, 5, 2, 3, 4, 1], #[0, 6, 5, 2, 4, 3, 1], #[0, 6, 5, 3, 2, 4, 1], #[0,
    6, 5, 3, 4, 2, 1], #[0, 6, 5, 4, 2, 3, 1], #[0, 6, 5, 4, 3, 2, 1]]

theorem images_eq : fastTargetImages (375871 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375871
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375907



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[1, 0, 2, 3,
    4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2,
    5, 3, 4, 6], #[1, 0, 2, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (375907 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375907
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375909



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 3, 2, 4,
    5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (375909 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375909
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375911



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (375911 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375911
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375917



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (375917 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375917
end
