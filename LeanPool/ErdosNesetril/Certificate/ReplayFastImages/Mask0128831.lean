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
namespace EN.Certificate.ReplayFastImages.Mask0128831



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 4, 5, 6, 1, 2, 3], #[0, 4, 5, 6, 2, 1, 3], #[0, 5, 4, 6,
    1, 2, 3], #[0, 5, 4, 6, 2, 1, 3]]

theorem images_eq : fastTargetImages (128831 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128831
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128891



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 2, 0, 3,
    4, 5, 6], #[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 5, 4, 6], #[2, 1, 0,
    3, 4, 5, 6], #[2, 1, 0, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (128891 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128891
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128892



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (128892 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128892
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128893



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (128893 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128893
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128895



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (128895 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128895
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128956



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6], #[4, 5, 6, 3, 0, 1, 2], #[4, 5, 6, 3, 1, 0, 2], #[5, 4, 6, 3,
    0, 1, 2], #[5, 4, 6, 3, 1, 0, 2]]

theorem images_eq : fastTargetImages (128956 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128956
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128957



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (128957 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128957
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128958



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (128958 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128958
end

section
namespace EN.Certificate.ReplayFastImages.Mask0128959



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (128959 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0128959
end

section
namespace EN.Certificate.ReplayFastImages.Mask0129022



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (129022 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0129022
end

section
namespace EN.Certificate.ReplayFastImages.Mask0129023



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (129023 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0129023
end

section
namespace EN.Certificate.ReplayFastImages.Mask0131004



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 2, 0, 3,
    4, 5, 6], #[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 5, 4, 6], #[2, 1, 0,
    3, 4, 5, 6], #[2, 1, 0, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (131004 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0131004
end

section
namespace EN.Certificate.ReplayFastImages.Mask0131005



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (131005 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0131005
end

section
namespace EN.Certificate.ReplayFastImages.Mask0131007



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (131007 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0131007
end

section
namespace EN.Certificate.ReplayFastImages.Mask0131071



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 2, 0, 3,
    4, 5, 6], #[1, 2, 0, 3, 5, 4, 6], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 5, 4, 6], #[2, 1, 0,
    3, 4, 5, 6], #[2, 1, 0, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (131071 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0131071
end

section
namespace EN.Certificate.ReplayFastImages.Mask0259903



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
    5, 6, 4], #[0, 3, 2, 1, 6, 4, 5], #[0, 3, 2, 1, 6, 5, 4], #[0, 4, 5, 6, 1, 2, 3], #[0, 4, 5,
    6, 1, 3, 2], #[0, 4, 5, 6, 2, 1, 3], #[0, 4, 5, 6, 2, 3, 1], #[0, 4, 5, 6, 3, 1, 2], #[0, 4,
    5, 6, 3, 2, 1], #[0, 4, 6, 5, 1, 2, 3], #[0, 4, 6, 5, 1, 3, 2], #[0, 4, 6, 5, 2, 1, 3], #[0,
    4, 6, 5, 2, 3, 1], #[0, 4, 6, 5, 3, 1, 2], #[0, 4, 6, 5, 3, 2, 1], #[0, 5, 4, 6, 1, 2, 3],
    #[0, 5, 4, 6, 1, 3, 2], #[0, 5, 4, 6, 2, 1, 3], #[0, 5, 4, 6, 2, 3, 1], #[0, 5, 4, 6, 3, 1,
    2], #[0, 5, 4, 6, 3, 2, 1], #[0, 5, 6, 4, 1, 2, 3], #[0, 5, 6, 4, 1, 3, 2], #[0, 5, 6, 4, 2,
    1, 3], #[0, 5, 6, 4, 2, 3, 1], #[0, 5, 6, 4, 3, 1, 2], #[0, 5, 6, 4, 3, 2, 1], #[0, 6, 4, 5,
    1, 2, 3], #[0, 6, 4, 5, 1, 3, 2], #[0, 6, 4, 5, 2, 1, 3], #[0, 6, 4, 5, 2, 3, 1], #[0, 6, 4,
    5, 3, 1, 2], #[0, 6, 4, 5, 3, 2, 1], #[0, 6, 5, 4, 1, 2, 3], #[0, 6, 5, 4, 1, 3, 2], #[0, 6,
    5, 4, 2, 1, 3], #[0, 6, 5, 4, 2, 3, 1], #[0, 6, 5, 4, 3, 1, 2], #[0, 6, 5, 4, 3, 2, 1]]

theorem images_eq : fastTargetImages (259903 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0259903
end

section
namespace EN.Certificate.ReplayFastImages.Mask0259963



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 5,
    4, 6], #[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 6, 5, 4], #[0, 2, 1, 3,
    4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1,
    3, 6, 4, 5], #[0, 2, 1, 3, 6, 5, 4], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 6, 5], #[1, 0,
    2, 3, 5, 4, 6], #[1, 0, 2, 3, 5, 6, 4], #[1, 0, 2, 3, 6, 4, 5], #[1, 0, 2, 3, 6, 5, 4], #[1,
    2, 0, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 6, 5], #[1, 2, 0, 3, 5, 4, 6], #[1, 2, 0, 3, 5, 6, 4],
    #[1, 2, 0, 3, 6, 4, 5], #[1, 2, 0, 3, 6, 5, 4], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 6,
    5], #[2, 0, 1, 3, 5, 4, 6], #[2, 0, 1, 3, 5, 6, 4], #[2, 0, 1, 3, 6, 4, 5], #[2, 0, 1, 3, 6,
    5, 4], #[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 6, 5], #[2, 1, 0, 3, 5, 4, 6], #[2, 1, 0, 3,
    5, 6, 4], #[2, 1, 0, 3, 6, 4, 5], #[2, 1, 0, 3, 6, 5, 4]]

theorem images_eq : fastTargetImages (259963 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0259963
end

section
namespace EN.Certificate.ReplayFastImages.Mask0259964



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 3, 5,
    4, 6], #[0, 1, 2, 3, 5, 6, 4], #[0, 1, 2, 3, 6, 4, 5], #[0, 1, 2, 3, 6, 5, 4], #[0, 2, 1, 3,
    4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 1, 3, 5, 6, 4], #[0, 2, 1,
    3, 6, 4, 5], #[0, 2, 1, 3, 6, 5, 4], #[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5], #[1, 0,
    3, 2, 5, 4, 6], #[1, 0, 3, 2, 5, 6, 4], #[1, 0, 3, 2, 6, 4, 5], #[1, 0, 3, 2, 6, 5, 4], #[1,
    3, 0, 2, 4, 5, 6], #[1, 3, 0, 2, 4, 6, 5], #[1, 3, 0, 2, 5, 4, 6], #[1, 3, 0, 2, 5, 6, 4],
    #[1, 3, 0, 2, 6, 4, 5], #[1, 3, 0, 2, 6, 5, 4], #[2, 0, 3, 1, 4, 5, 6], #[2, 0, 3, 1, 4, 6,
    5], #[2, 0, 3, 1, 5, 4, 6], #[2, 0, 3, 1, 5, 6, 4], #[2, 0, 3, 1, 6, 4, 5], #[2, 0, 3, 1, 6,
    5, 4], #[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 4, 6, 5], #[2, 3, 0, 1, 5, 4, 6], #[2, 3, 0, 1,
    5, 6, 4], #[2, 3, 0, 1, 6, 4, 5], #[2, 3, 0, 1, 6, 5, 4], #[3, 1, 2, 0, 4, 5, 6], #[3, 1, 2,
    0, 4, 6, 5], #[3, 1, 2, 0, 5, 4, 6], #[3, 1, 2, 0, 5, 6, 4], #[3, 1, 2, 0, 6, 4, 5], #[3, 1,
    2, 0, 6, 5, 4], #[3, 2, 1, 0, 4, 5, 6], #[3, 2, 1, 0, 4, 6, 5], #[3, 2, 1, 0, 5, 4, 6], #[3,
    2, 1, 0, 5, 6, 4], #[3, 2, 1, 0, 6, 4, 5], #[3, 2, 1, 0, 6, 5, 4]]

theorem images_eq : fastTargetImages (259964 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0259964
end
