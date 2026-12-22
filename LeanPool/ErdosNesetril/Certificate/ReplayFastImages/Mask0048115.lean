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
namespace EN.Certificate.ReplayFastImages.Mask0048115



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48115 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048115
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048116



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48116 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048116
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048117



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48117 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048117
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048119



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48119 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048119
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048124



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48124 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048124
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048125



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48125 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048125
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048127



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    5, 6], #[0, 2, 1, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48127 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048127
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048560



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48560 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048560
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048561



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48561 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048561
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048563



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48563 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048563
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048564



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (48564 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048564
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048565



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (48565 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048565
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048567



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 3, 4, 6, 5]]

theorem images_eq : fastTargetImages (48567 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048567
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048572



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48572 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048572
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048573



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48573 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048573
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048575



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48575 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048575
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048624



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (48624 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048624
end

section
namespace EN.Certificate.ReplayFastImages.Mask0048625



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (48625 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0048625
end
