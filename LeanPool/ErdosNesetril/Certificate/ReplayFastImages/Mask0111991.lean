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
namespace EN.Certificate.ReplayFastImages.Mask0111991



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (111991 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111991
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111998



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 5, 2, 3, 6]]

theorem images_eq : fastTargetImages (111998 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111998
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111999



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 5, 2, 3, 6]]

theorem images_eq : fastTargetImages (111999 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111999
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112110



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 5, 6], #[2, 3, 0, 1, 4, 6, 5], #[2, 3, 1, 0, 4, 6, 5], #[3, 2, 0, 1,
    4, 6, 5], #[3, 2, 1, 0, 4, 6, 5]]

theorem images_eq : fastTargetImages (112110 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112110
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112111



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (112111 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112111
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112118



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 5,
    4, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (112118 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112118
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112119



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 5,
    4, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (112119 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112119
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112122



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 4, 5, 2, 3, 6]]

theorem images_eq : fastTargetImages (112122 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112122
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112123



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 4, 5, 2, 3, 6]]

theorem images_eq : fastTargetImages (112123 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112123
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112126



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (112126 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112126
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112127



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (112127 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112127
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112638



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4,
    2, 3, 6], #[0, 1, 5, 4, 3, 2, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3,
    2, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 3, 2, 6], #[1, 0,
    5, 4, 2, 3, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (112638 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112638
end

section
namespace EN.Certificate.ReplayFastImages.Mask0112639



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4,
    2, 3, 6], #[0, 1, 5, 4, 3, 2, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3,
    2, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 3, 2, 6], #[1, 0,
    5, 4, 2, 3, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (112639 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0112639
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113640



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 2, 1, 4, 5, 6]]

theorem images_eq : fastTargetImages (113640 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113640
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113641



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (113641 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113641
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113643



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (113643 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113643
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113647



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 3, 1, 4, 5, 6], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 2, 1, 4, 5, 6]]

theorem images_eq : fastTargetImages (113647 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113647
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113656



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 3, 1,
    4, 5, 6], #[0, 2, 3, 1, 5, 4, 6], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 1, 2, 5, 4, 6], #[0, 3, 2,
    1, 4, 5, 6], #[0, 3, 2, 1, 5, 4, 6]]

theorem images_eq : fastTargetImages (113656 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113656
end
