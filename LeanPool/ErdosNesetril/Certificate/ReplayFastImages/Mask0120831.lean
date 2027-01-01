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
namespace EN.Certificate.ReplayFastImages.Mask0120831



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (120831 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0120831
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122616



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[0, 2, 1, 3, 5,
    4, 6], #[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5], #[0, 3, 2, 1, 6, 5, 4]]

theorem images_eq : fastTargetImages (122616 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122616
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122617



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122617 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122617
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122619



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (122619 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122619
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122623



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[0, 2, 1, 3, 5,
    4, 6], #[0, 2, 3, 1, 5, 6, 4], #[0, 3, 1, 2, 6, 4, 5], #[0, 3, 2, 1, 6, 5, 4]]

theorem images_eq : fastTargetImages (122623 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122623
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122681



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122681 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122681
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122682



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[4, 5, 2, 6, 0, 1, 3]]

theorem images_eq : fastTargetImages (122682 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122682
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122683



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (122683 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122683
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122686



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122686 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122686
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122687



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122687 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122687
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122746



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (122746 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122746
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122747



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (122747 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122747
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122748



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122748 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122748
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122749



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122749 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122749
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122750



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (122750 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122750
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122751



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (122751 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122751
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122878



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122878 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122878
end

section
namespace EN.Certificate.ReplayFastImages.Mask0122879



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 6, 5]]

theorem images_eq : fastTargetImages (122879 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0122879
end
