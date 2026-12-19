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
namespace EN.Certificate.ReplayFastImages.Mask0380407



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380407 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380407
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380410



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 3, 4, 1, 2, 6, 5]]

theorem images_eq : fastTargetImages (380410 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380410
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380411



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (380411 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380411
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380415



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 3, 4, 1, 2, 6, 5]]

theorem images_eq : fastTargetImages (380415 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380415
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380731



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380731 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380731
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380735



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 3, 6, 1, 4,
    5, 2], #[0, 3, 6, 1, 5, 4, 2]]

theorem images_eq : fastTargetImages (380735 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380735
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380795



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380795 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380795
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380796



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[3, 1, 6, 0, 4,
    5, 2], #[3, 1, 6, 0, 5, 4, 2]]

theorem images_eq : fastTargetImages (380796 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380796
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380797



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380797 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380797
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380798



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380798 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380798
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380799



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380799 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380799
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380863



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 3, 6, 1, 4,
    5, 2], #[0, 3, 6, 1, 5, 4, 2]]

theorem images_eq : fastTargetImages (380863 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380863
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380926



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380926 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380926
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380927



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380927 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380927
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384501



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 3, 4, 1, 2, 6, 5]]

theorem images_eq : fastTargetImages (384501 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384501
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384503



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (384503 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384503
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384511



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 4, 3, 5, 6], #[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 2, 1, 6, 5], #[0, 4, 3, 1,
    2, 6, 5], #[0, 4, 3, 2, 1, 6, 5]]

theorem images_eq : fastTargetImages (384511 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384511
end

section
namespace EN.Certificate.ReplayFastImages.Mask0384697



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 4, 3, 5, 6], #[3, 4, 6, 0, 1,
    5, 2], #[4, 3, 6, 1, 0, 5, 2]]

theorem images_eq : fastTargetImages (384697 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0384697
end
