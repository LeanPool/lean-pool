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
namespace EN.Certificate.ReplayFastImages.Mask0058935



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 2, 1], #[0, 6, 5, 3,
    4, 1, 2], #[0, 6, 5, 3, 4, 2, 1]]

theorem images_eq : fastTargetImages (58935 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0058935
end

section
namespace EN.Certificate.ReplayFastImages.Mask0058943



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 4,
    3, 5, 6], #[0, 2, 1, 4, 3, 6, 5], #[0, 5, 6, 3, 4, 1, 2], #[0, 5, 6, 3, 4, 2, 1], #[0, 5, 6,
    4, 3, 1, 2], #[0, 5, 6, 4, 3, 2, 1], #[0, 6, 5, 3, 4, 1, 2], #[0, 6, 5, 3, 4, 2, 1], #[0, 6,
    5, 4, 3, 1, 2], #[0, 6, 5, 4, 3, 2, 1]]

theorem images_eq : fastTargetImages (58943 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0058943
end

section
namespace EN.Certificate.ReplayFastImages.Mask0058997



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (58997 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0058997
end

section
namespace EN.Certificate.ReplayFastImages.Mask0058999



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (58999 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0058999
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059004



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 4,
    3, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (59004 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059004
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059005



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (59005 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059005
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059007



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 4,
    3, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (59007 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059007
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059063



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59063 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059063
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059065



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3,
    5, 6], #[1, 0, 2, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (59065 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059065
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059066



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59066 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059066
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059067



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59067 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059067
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059069



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59069 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059069
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059070



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59070 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059070
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059071



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59071 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059071
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059126



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59126 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059126
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059127



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (59127 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059127
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059130



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3,
    5, 6], #[1, 0, 2, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (59130 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059130
end

section
namespace EN.Certificate.ReplayFastImages.Mask0059131



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[1, 0, 2, 4, 3,
    5, 6], #[1, 0, 2, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (59131 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0059131
end
