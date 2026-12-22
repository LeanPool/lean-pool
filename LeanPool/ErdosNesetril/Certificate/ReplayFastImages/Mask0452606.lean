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
namespace EN.Certificate.ReplayFastImages.Mask0452606



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 1, 3, 2, 5,
    4, 6], #[0, 1, 3, 5, 2, 6, 4], #[0, 1, 4, 2, 6, 3, 5], #[0, 1, 4, 6, 2, 5, 3], #[0, 1, 5, 3,
    6, 2, 4], #[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3], #[0, 1, 6, 5, 4, 3, 2], #[1, 0, 2,
    3, 4, 5, 6], #[1, 0, 2, 4, 3, 6, 5], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 5, 2, 6, 4], #[1, 0,
    4, 2, 6, 3, 5], #[1, 0, 4, 6, 2, 5, 3], #[1, 0, 5, 3, 6, 2, 4], #[1, 0, 5, 6, 3, 4, 2], #[1,
    0, 6, 4, 5, 2, 3], #[1, 0, 6, 5, 4, 3, 2]]

theorem images_eq : fastTargetImages (452606 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0452606
end

section
namespace EN.Certificate.ReplayFastImages.Mask0452607



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 1, 3, 2, 5,
    4, 6], #[0, 1, 3, 5, 2, 6, 4], #[0, 1, 4, 2, 6, 3, 5], #[0, 1, 4, 6, 2, 5, 3], #[0, 1, 5, 3,
    6, 2, 4], #[0, 1, 5, 6, 3, 4, 2], #[0, 1, 6, 4, 5, 2, 3], #[0, 1, 6, 5, 4, 3, 2], #[1, 0, 2,
    3, 4, 5, 6], #[1, 0, 2, 4, 3, 6, 5], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 5, 2, 6, 4], #[1, 0,
    4, 2, 6, 3, 5], #[1, 0, 4, 6, 2, 5, 3], #[1, 0, 5, 3, 6, 2, 4], #[1, 0, 5, 6, 3, 4, 2], #[1,
    0, 6, 4, 5, 2, 3], #[1, 0, 6, 5, 4, 3, 2]]

theorem images_eq : fastTargetImages (452607 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0452607
end

section
namespace EN.Certificate.ReplayFastImages.Mask0454463



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 2, 1, 4, 3,
    6, 5], #[0, 2, 4, 1, 6, 3, 5], #[0, 3, 1, 5, 2, 6, 4], #[0, 3, 5, 1, 6, 2, 4], #[0, 4, 2, 6,
    1, 5, 3], #[0, 4, 6, 2, 5, 1, 3], #[0, 5, 3, 6, 1, 4, 2], #[0, 5, 6, 3, 4, 1, 2], #[0, 6, 4,
    5, 2, 3, 1], #[0, 6, 5, 4, 3, 2, 1]]

theorem images_eq : fastTargetImages (454463 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0454463
end

section
namespace EN.Certificate.ReplayFastImages.Mask0454524



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 6, 5], #[1, 0, 3, 2, 5,
    4, 6], #[1, 3, 0, 5, 2, 6, 4], #[2, 0, 4, 1, 6, 3, 5], #[2, 4, 0, 6, 1, 5, 3], #[3, 1, 5, 0,
    6, 2, 4], #[3, 5, 1, 6, 0, 4, 2], #[4, 2, 6, 0, 5, 1, 3], #[4, 6, 2, 5, 0, 3, 1], #[5, 3, 6,
    1, 4, 0, 2], #[5, 6, 3, 4, 1, 2, 0], #[6, 4, 5, 2, 3, 0, 1], #[6, 5, 4, 3, 2, 1, 0]]

theorem images_eq : fastTargetImages (454524 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0454524
end

section
namespace EN.Certificate.ReplayFastImages.Mask0454525



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (454525 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0454525
end

section
namespace EN.Certificate.ReplayFastImages.Mask0454527



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (454527 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0454527
end

section
namespace EN.Certificate.ReplayFastImages.Mask0454654



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (454654 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0454654
end

section
namespace EN.Certificate.ReplayFastImages.Mask0454655



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (454655 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0454655
end

section
namespace EN.Certificate.ReplayFastImages.Mask0458685



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (458685 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0458685
end

section
namespace EN.Certificate.ReplayFastImages.Mask0458687



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (458687 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0458687
end

section
namespace EN.Certificate.ReplayFastImages.Mask0458751



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 4, 3, 6, 5], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 4, 3, 6, 5], #[1, 2, 0, 3,
    4, 5, 6], #[1, 2, 0, 4, 3, 6, 5], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 4, 3, 6, 5], #[2, 1, 0,
    3, 4, 5, 6], #[2, 1, 0, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (458751 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0458751
end

section
namespace EN.Certificate.ReplayFastImages.Mask0522111



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 4, 5, 6, 1, 2, 3], #[0, 4, 5, 6, 2, 1, 3], #[0, 5, 4, 6,
    1, 2, 3], #[0, 5, 4, 6, 2, 1, 3]]

theorem images_eq : fastTargetImages (522111 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0522111
end

section
namespace EN.Certificate.ReplayFastImages.Mask0522238



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3, 2,
    4, 5, 6], #[1, 0, 3, 2, 5, 4, 6], #[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1, 5, 4, 6], #[2, 3, 1,
    0, 4, 5, 6], #[2, 3, 1, 0, 5, 4, 6], #[3, 2, 0, 1, 4, 5, 6], #[3, 2, 0, 1, 5, 4, 6], #[3, 2,
    1, 0, 4, 5, 6], #[3, 2, 1, 0, 5, 4, 6]]

theorem images_eq : fastTargetImages (522238 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0522238
end

section
namespace EN.Certificate.ReplayFastImages.Mask0522239



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3, 2,
    4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (522239 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0522239
end

section
namespace EN.Certificate.ReplayFastImages.Mask0524287



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 3, 1,
    4, 5, 6], #[0, 2, 3, 1, 5, 4, 6], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 1, 2, 5, 4, 6], #[0, 3, 2,
    1, 4, 5, 6], #[0, 3, 2, 1, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0,
    3, 2, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6], #[1, 2, 0, 3, 4, 5, 6], #[1, 2, 0, 3, 5, 4, 6], #[1,
    2, 3, 0, 4, 5, 6], #[1, 2, 3, 0, 5, 4, 6], #[1, 3, 0, 2, 4, 5, 6], #[1, 3, 0, 2, 5, 4, 6],
    #[1, 3, 2, 0, 4, 5, 6], #[1, 3, 2, 0, 5, 4, 6], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 5, 4,
    6], #[2, 0, 3, 1, 4, 5, 6], #[2, 0, 3, 1, 5, 4, 6], #[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 5,
    4, 6], #[2, 1, 3, 0, 4, 5, 6], #[2, 1, 3, 0, 5, 4, 6], #[2, 3, 0, 1, 4, 5, 6], #[2, 3, 0, 1,
    5, 4, 6], #[2, 3, 1, 0, 4, 5, 6], #[2, 3, 1, 0, 5, 4, 6], #[3, 0, 1, 2, 4, 5, 6], #[3, 0, 1,
    2, 5, 4, 6], #[3, 0, 2, 1, 4, 5, 6], #[3, 0, 2, 1, 5, 4, 6], #[3, 1, 0, 2, 4, 5, 6], #[3, 1,
    0, 2, 5, 4, 6], #[3, 1, 2, 0, 4, 5, 6], #[3, 1, 2, 0, 5, 4, 6], #[3, 2, 0, 1, 4, 5, 6], #[3,
    2, 0, 1, 5, 4, 6], #[3, 2, 1, 0, 4, 5, 6], #[3, 2, 1, 0, 5, 4, 6]]

theorem images_eq : fastTargetImages (524287 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0524287
end
