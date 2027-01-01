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
namespace EN.Certificate.ReplayFastImages.Mask0048627



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48627 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048627
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048628



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (48628 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048628
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048629



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48629 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048629
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048631



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (48631 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048631
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048636



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48636 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048636
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048637



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48637 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048637
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048639



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48639 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048639
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048689



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48689 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048689
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048690



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[5, 6, 2, 3, 4,
    0, 1], #[5, 6, 2, 4, 3, 0, 1]]

theorem images_eq : fastTargetImages (48690 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048690
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048691



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48691 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048691
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048692



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[5, 6, 3, 2, 4, 0, 1]]

theorem images_eq : fastTargetImages (48692 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048692
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048693



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48693 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048693
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048694



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48694 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048694
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048695



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48695 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048695
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048700



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48700 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048700
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048701



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48701 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048701
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048702



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48702 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048702
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048703



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48703 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048703
end
