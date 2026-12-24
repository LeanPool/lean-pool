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
namespace EN.Certificate.ReplayFastImages.Mask0065468



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 4,
    3, 5, 6], #[0, 2, 1, 4, 3, 6, 5], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    4, 3, 5, 6], #[1, 0, 2, 4, 3, 6, 5], #[1, 2, 0, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 6, 5], #[1, 2,
    0, 4, 3, 5, 6], #[1, 2, 0, 4, 3, 6, 5], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 6, 5], #[2,
    0, 1, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 6, 5], #[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 6, 5],
    #[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (65468 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0065468
end

section
namespace EN.Certificate.ReplayFastImages.Mask0065469



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2, 4,
    3, 5, 6], #[1, 0, 2, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (65469 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0065469
end

section
namespace EN.Certificate.ReplayFastImages.Mask0065471



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 4,
    3, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (65471 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0065471
end

section
namespace EN.Certificate.ReplayFastImages.Mask0065535



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 4, 6, 5], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 3, 6, 5], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5], #[0, 2, 1, 4,
    3, 5, 6], #[0, 2, 1, 4, 3, 6, 5], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 6, 5], #[1, 0, 2,
    4, 3, 5, 6], #[1, 0, 2, 4, 3, 6, 5], #[1, 2, 0, 3, 4, 5, 6], #[1, 2, 0, 3, 4, 6, 5], #[1, 2,
    0, 4, 3, 5, 6], #[1, 2, 0, 4, 3, 6, 5], #[2, 0, 1, 3, 4, 5, 6], #[2, 0, 1, 3, 4, 6, 5], #[2,
    0, 1, 4, 3, 5, 6], #[2, 0, 1, 4, 3, 6, 5], #[2, 1, 0, 3, 4, 5, 6], #[2, 1, 0, 3, 4, 6, 5],
    #[2, 1, 0, 4, 3, 5, 6], #[2, 1, 0, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (65535 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0065535
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111594



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 5, 2, 3, 6]]

theorem images_eq : fastTargetImages (111594 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111594
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111595



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 5, 2, 3, 6]]

theorem images_eq : fastTargetImages (111595 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111595
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111598



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (111598 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111598
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111599



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (111599 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111599
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111614



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4,
    2, 3, 6], #[0, 1, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (111614 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111614
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111615



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0, 1, 5, 4,
    2, 3, 6], #[0, 1, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (111615 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111615
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111979



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 5, 2, 3, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 4, 5, 2, 3, 6]]

theorem images_eq : fastTargetImages (111979 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111979
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111980



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6], #[2, 3, 0, 1, 4,
    6, 5], #[3, 2, 1, 0, 4, 6, 5]]

theorem images_eq : fastTargetImages (111980 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111980
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111981



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (111981 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111981
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111982



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[2, 3, 0, 1, 4, 6, 5]]

theorem images_eq : fastTargetImages (111982 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111982
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111983



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (111983 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111983
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111988



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 5, 2, 3, 6], #[1, 0, 3, 2, 5,
    4, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (111988 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111988
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111989



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 4, 5, 2, 3, 6], #[1, 0, 3, 2, 5,
    4, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (111989 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111989
end

section
namespace EN.Certificate.ReplayFastImages.Mask0111990



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (111990 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0111990
end
