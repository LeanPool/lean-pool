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
namespace EN.Certificate.ReplayFastImages.Mask0113657



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (113657 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113657
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113659



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (113659 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113659
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113663



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2, 3, 1,
    4, 5, 6], #[0, 2, 3, 1, 5, 4, 6], #[0, 3, 1, 2, 4, 5, 6], #[0, 3, 1, 2, 5, 4, 6], #[0, 3, 2,
    1, 4, 5, 6], #[0, 3, 2, 1, 5, 4, 6]]

theorem images_eq : fastTargetImages (113663 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113663
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113961



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 3, 2, 4, 5, 6], #[2, 3, 0, 1, 4, 6, 5], #[2, 3, 1, 0, 4, 6, 5], #[3, 2, 0, 1,
    4, 6, 5], #[3, 2, 1, 0, 4, 6, 5]]

theorem images_eq : fastTargetImages (113961 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113961
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113963



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[2, 3, 0, 1, 4, 6, 5]]

theorem images_eq : fastTargetImages (113963 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113963
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113967



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (113967 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113967
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113969



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 5,
    4, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (113969 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113969
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113970



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[4, 6, 2, 5, 0, 3, 1]]

theorem images_eq : fastTargetImages (113970 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113970
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113971



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (113971 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113971
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113974



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (113974 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113974
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113975



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (113975 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113975
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113977



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (113977 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113977
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113978



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[4, 6, 2, 5, 0, 3, 1]]

theorem images_eq : fastTargetImages (113978 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113978
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113979



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (113979 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113979
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113982



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (113982 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113982
end

section
namespace EN.Certificate.ReplayFastImages.Mask0113983



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (113983 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0113983
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114029



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 4, 5, 6], #[2, 3, 0, 1, 4,
    6, 5], #[3, 2, 1, 0, 4, 6, 5]]

theorem images_eq : fastTargetImages (114029 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114029
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114031



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[2, 3, 0, 1, 4, 6, 5]]

theorem images_eq : fastTargetImages (114031 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114031
end
