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
namespace EN.Certificate.ReplayFastImages.Mask0120383



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[0, 2, 1, 3, 5,
    4, 6], #[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5], #[0, 3, 2, 1, 6, 5, 4], #[0, 4, 5, 6,
    1, 2, 3], #[0, 4, 6, 5, 1, 3, 2], #[0, 5, 4, 6, 2, 1, 3], #[0, 5, 6, 4, 2, 3, 1], #[0, 6, 4,
    5, 3, 1, 2], #[0, 6, 5, 4, 3, 2, 1]]

theorem images_eq : fastTargetImages (120383 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120383
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120443



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (120443 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120443
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120444



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (120444 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120444
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120445



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (120445 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120445
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120447



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (120447 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120447
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120568



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[4, 1, 5, 6, 0,
    2, 3], #[4, 1, 6, 5, 0, 3, 2]]

theorem images_eq : fastTargetImages (120568 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120568
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120569



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (120569 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120569
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120570



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (120570 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120570
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120571



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (120571 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120571
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120574



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (120574 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120574
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120575



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (120575 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120575
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120639



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[0, 4, 5, 6, 1,
    2, 3], #[0, 4, 6, 5, 1, 3, 2]]

theorem images_eq : fastTargetImages (120639 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120639
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120699



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (120699 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120699
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120700



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (120700 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120700
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120701



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (120701 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120701
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120702



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (120702 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120702
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120703



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (120703 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120703
end

section
namespace EN.Certificate.ReplayFastImages.Mask0120830



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (120830 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120830
end
