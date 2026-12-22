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
namespace EN.Certificate.ReplayFastImages.Mask0384699



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (384699 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384699
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384701



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[3, 4, 6, 0, 1, 5, 2]]

theorem images_eq : fastTargetImages (384701 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384701
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384703



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (384703 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384703
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384763



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[1, 0, 2, 4, 3,
    5, 6], #[1, 2, 0, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6], #[2, 1, 0, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (384763 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384763
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384764



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (384764 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384764
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384765



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (384765 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384765
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384767



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (384767 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384767
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384957



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 4, 3, 5, 6], #[3, 4, 6, 0, 1, 5, 2], #[3, 4, 6, 1, 0, 5, 2], #[4, 3, 6, 0,
    1, 5, 2], #[4, 3, 6, 1, 0, 5, 2]]

theorem images_eq : fastTargetImages (384957 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384957
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384958



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (384958 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384958
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384959



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (384959 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384959
end

section
namespace EN.Certificate.ReplayFastImages.Mask0385022



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (385022 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0385022
end

section
namespace EN.Certificate.ReplayFastImages.Mask0385023



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (385023 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0385023
end

section
namespace EN.Certificate.ReplayFastImages.Mask0393149



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[1, 0, 2, 3,
    4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2,
    5, 3, 4, 6], #[1, 0, 2, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (393149 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0393149
end

section
namespace EN.Certificate.ReplayFastImages.Mask0393151



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 2, 1, 3,
    4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1,
    5, 3, 4, 6], #[0, 2, 1, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (393151 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0393151
end

section
namespace EN.Certificate.ReplayFastImages.Mask0393215



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 2, 1, 3,
    4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 4, 3, 5, 6], #[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1,
    5, 3, 4, 6], #[0, 2, 1, 5, 4, 3, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0,
    2, 4, 3, 5, 6], #[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 5, 4, 3, 6], #[1,
    2, 0, 3, 4, 5, 6], #[1, 2, 0, 3, 5, 4, 6], #[1, 2, 0, 4, 3, 5, 6], #[1, 2, 0, 4, 5, 3, 6],
    #[1, 2, 0, 5, 3, 4, 6], #[1, 2, 0, 5, 4, 3, 6], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 5, 4,
    6], #[2, 0, 1, 4, 3, 5, 6], #[2, 0, 1, 4, 5, 3, 6], #[2, 0, 1, 5, 3, 4, 6], #[2, 0, 1, 5, 4,
    3, 6], #[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4,
    5, 3, 6], #[2, 1, 0, 5, 3, 4, 6], #[2, 1, 0, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (393215 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0393215
end

section
namespace EN.Certificate.ReplayFastImages.Mask0425917



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    6, 5], #[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 6,
    4, 5, 3], #[0, 1, 2, 6, 5, 4, 3], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 2,
    4, 3, 6, 5], #[1, 0, 2, 4, 6, 3, 5], #[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2, 5, 6, 3, 4], #[1, 0,
    2, 6, 4, 5, 3], #[1, 0, 2, 6, 5, 4, 3]]

theorem images_eq : fastTargetImages (425917 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0425917
end

section
namespace EN.Certificate.ReplayFastImages.Mask0425919



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    6, 5], #[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 6,
    4, 5, 3], #[0, 1, 2, 6, 5, 4, 3], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1,
    4, 3, 6, 5], #[0, 2, 1, 4, 6, 3, 5], #[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 5, 6, 3, 4], #[0, 2,
    1, 6, 4, 5, 3], #[0, 2, 1, 6, 5, 4, 3]]

theorem images_eq : fastTargetImages (425919 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0425919
end

section
namespace EN.Certificate.ReplayFastImages.Mask0425983



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    6, 5], #[0, 1, 2, 4, 6, 3, 5], #[0, 1, 2, 5, 3, 6, 4], #[0, 1, 2, 5, 6, 3, 4], #[0, 1, 2, 6,
    4, 5, 3], #[0, 1, 2, 6, 5, 4, 3], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1,
    4, 3, 6, 5], #[0, 2, 1, 4, 6, 3, 5], #[0, 2, 1, 5, 3, 6, 4], #[0, 2, 1, 5, 6, 3, 4], #[0, 2,
    1, 6, 4, 5, 3], #[0, 2, 1, 6, 5, 4, 3], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1,
    0, 2, 4, 3, 6, 5], #[1, 0, 2, 4, 6, 3, 5], #[1, 0, 2, 5, 3, 6, 4], #[1, 0, 2, 5, 6, 3, 4],
    #[1, 0, 2, 6, 4, 5, 3], #[1, 0, 2, 6, 5, 4, 3], #[1, 2, 0, 3, 4, 5, 6], #[1, 2, 0, 3, 5, 4,
    6], #[1, 2, 0, 4, 3, 6, 5], #[1, 2, 0, 4, 6, 3, 5], #[1, 2, 0, 5, 3, 6, 4], #[1, 2, 0, 5, 6,
    3, 4], #[1, 2, 0, 6, 4, 5, 3], #[1, 2, 0, 6, 5, 4, 3], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3,
    5, 4, 6], #[2, 0, 1, 4, 3, 6, 5], #[2, 0, 1, 4, 6, 3, 5], #[2, 0, 1, 5, 3, 6, 4], #[2, 0, 1,
    5, 6, 3, 4], #[2, 0, 1, 6, 4, 5, 3], #[2, 0, 1, 6, 5, 4, 3], #[2, 1, 0, 3, 4, 5, 6], #[2, 1,
    0, 3, 5, 4, 6], #[2, 1, 0, 4, 3, 6, 5], #[2, 1, 0, 4, 6, 3, 5], #[2, 1, 0, 5, 3, 6, 4], #[2,
    1, 0, 5, 6, 3, 4], #[2, 1, 0, 6, 4, 5, 3], #[2, 1, 0, 6, 5, 4, 3]]

theorem images_eq : fastTargetImages (425983 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0425983
end
