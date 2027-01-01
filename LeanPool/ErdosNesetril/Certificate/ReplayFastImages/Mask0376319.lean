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
namespace EN.Certificate.ReplayFastImages.Mask0376319



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 3, 2, 5, 6]]

theorem images_eq : fastTargetImages (376319 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376319
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376830



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 3, 4, 5, 2, 6], #[0, 1, 3,
    5, 2, 4, 6], #[0, 1, 3, 5, 4, 2, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 2, 5, 3, 6], #[0, 1,
    4, 3, 2, 5, 6], #[0, 1, 4, 3, 5, 2, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0,
    1, 5, 2, 3, 4, 6], #[0, 1, 5, 2, 4, 3, 6], #[0, 1, 5, 3, 2, 4, 6], #[0, 1, 5, 3, 4, 2, 6],
    #[0, 1, 5, 4, 2, 3, 6], #[0, 1, 5, 4, 3, 2, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4,
    6], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 5, 4,
    3, 6], #[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 4, 2, 5, 6], #[1, 0, 3, 4,
    5, 2, 6], #[1, 0, 3, 5, 2, 4, 6], #[1, 0, 3, 5, 4, 2, 6], #[1, 0, 4, 2, 3, 5, 6], #[1, 0, 4,
    2, 5, 3, 6], #[1, 0, 4, 3, 2, 5, 6], #[1, 0, 4, 3, 5, 2, 6], #[1, 0, 4, 5, 2, 3, 6], #[1, 0,
    4, 5, 3, 2, 6], #[1, 0, 5, 2, 3, 4, 6], #[1, 0, 5, 2, 4, 3, 6], #[1, 0, 5, 3, 2, 4, 6], #[1,
    0, 5, 3, 4, 2, 6], #[1, 0, 5, 4, 2, 3, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (376830 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376830
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376831



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 3, 2,
    4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 3, 4, 5, 2, 6], #[0, 1, 3,
    5, 2, 4, 6], #[0, 1, 3, 5, 4, 2, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 2, 5, 3, 6], #[0, 1,
    4, 3, 2, 5, 6], #[0, 1, 4, 3, 5, 2, 6], #[0, 1, 4, 5, 2, 3, 6], #[0, 1, 4, 5, 3, 2, 6], #[0,
    1, 5, 2, 3, 4, 6], #[0, 1, 5, 2, 4, 3, 6], #[0, 1, 5, 3, 2, 4, 6], #[0, 1, 5, 3, 4, 2, 6],
    #[0, 1, 5, 4, 2, 3, 6], #[0, 1, 5, 4, 3, 2, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4,
    6], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 5, 4,
    3, 6], #[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6], #[1, 0, 3, 4, 2, 5, 6], #[1, 0, 3, 4,
    5, 2, 6], #[1, 0, 3, 5, 2, 4, 6], #[1, 0, 3, 5, 4, 2, 6], #[1, 0, 4, 2, 3, 5, 6], #[1, 0, 4,
    2, 5, 3, 6], #[1, 0, 4, 3, 2, 5, 6], #[1, 0, 4, 3, 5, 2, 6], #[1, 0, 4, 5, 2, 3, 6], #[1, 0,
    4, 5, 3, 2, 6], #[1, 0, 5, 2, 3, 4, 6], #[1, 0, 5, 2, 4, 3, 6], #[1, 0, 5, 3, 2, 4, 6], #[1,
    0, 5, 3, 4, 2, 6], #[1, 0, 5, 4, 2, 3, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (376831 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376831
end

section
namespace EN.Certificate.ReplayFastImages.Mask0377983



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 6, 3,
    4, 5, 2], #[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 5, 3, 2], #[0, 1, 6,
    5, 3, 4, 2], #[0, 1, 6, 5, 4, 3, 2], #[0, 2, 1, 3, 4, 5, 6], #[0, 2, 1, 3, 5, 4, 6], #[0, 2,
    1, 4, 3, 5, 6], #[0, 2, 1, 4, 5, 3, 6], #[0, 2, 1, 5, 3, 4, 6], #[0, 2, 1, 5, 4, 3, 6], #[0,
    2, 6, 3, 4, 5, 1], #[0, 2, 6, 3, 5, 4, 1], #[0, 2, 6, 4, 3, 5, 1], #[0, 2, 6, 4, 5, 3, 1],
    #[0, 2, 6, 5, 3, 4, 1], #[0, 2, 6, 5, 4, 3, 1], #[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 6, 2,
    5], #[0, 3, 4, 2, 1, 6, 5], #[0, 3, 4, 2, 6, 1, 5], #[0, 3, 4, 6, 1, 2, 5], #[0, 3, 4, 6, 2,
    1, 5], #[0, 3, 5, 1, 2, 6, 4], #[0, 3, 5, 1, 6, 2, 4], #[0, 3, 5, 2, 1, 6, 4], #[0, 3, 5, 2,
    6, 1, 4], #[0, 3, 5, 6, 1, 2, 4], #[0, 3, 5, 6, 2, 1, 4], #[0, 4, 3, 1, 2, 6, 5], #[0, 4, 3,
    1, 6, 2, 5], #[0, 4, 3, 2, 1, 6, 5], #[0, 4, 3, 2, 6, 1, 5], #[0, 4, 3, 6, 1, 2, 5], #[0, 4,
    3, 6, 2, 1, 5], #[0, 4, 5, 1, 2, 6, 3], #[0, 4, 5, 1, 6, 2, 3], #[0, 4, 5, 2, 1, 6, 3], #[0,
    4, 5, 2, 6, 1, 3], #[0, 4, 5, 6, 1, 2, 3], #[0, 4, 5, 6, 2, 1, 3], #[0, 5, 3, 1, 2, 6, 4],
    #[0, 5, 3, 1, 6, 2, 4], #[0, 5, 3, 2, 1, 6, 4], #[0, 5, 3, 2, 6, 1, 4], #[0, 5, 3, 6, 1, 2,
    4], #[0, 5, 3, 6, 2, 1, 4], #[0, 5, 4, 1, 2, 6, 3], #[0, 5, 4, 1, 6, 2, 3], #[0, 5, 4, 2, 1,
    6, 3], #[0, 5, 4, 2, 6, 1, 3], #[0, 5, 4, 6, 1, 2, 3], #[0, 5, 4, 6, 2, 1, 3], #[0, 6, 1, 3,
    4, 5, 2], #[0, 6, 1, 3, 5, 4, 2], #[0, 6, 1, 4, 3, 5, 2], #[0, 6, 1, 4, 5, 3, 2], #[0, 6, 1,
    5, 3, 4, 2], #[0, 6, 1, 5, 4, 3, 2], #[0, 6, 2, 3, 4, 5, 1], #[0, 6, 2, 3, 5, 4, 1], #[0, 6,
    2, 4, 3, 5, 1], #[0, 6, 2, 4, 5, 3, 1], #[0, 6, 2, 5, 3, 4, 1], #[0, 6, 2, 5, 4, 3, 1]]

theorem images_eq : fastTargetImages (377983 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0377983
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378106



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 6, 3, 4,
    5, 2], #[0, 1, 6, 3, 5, 4, 2], #[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1,
    2, 6, 4], #[0, 3, 5, 1, 6, 2, 4]]

theorem images_eq : fastTargetImages (378106 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378106
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378107



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 6, 3, 4,
    5, 2], #[0, 1, 6, 3, 5, 4, 2]]

theorem images_eq : fastTargetImages (378107 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378107
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378111



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 6, 3, 4,
    5, 2], #[0, 1, 6, 3, 5, 4, 2], #[0, 3, 4, 1, 2, 6, 5], #[0, 3, 4, 1, 6, 2, 5], #[0, 3, 5, 1,
    2, 6, 4], #[0, 3, 5, 1, 6, 2, 4]]

theorem images_eq : fastTargetImages (378111 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378111
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378358



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 6, 3, 4, 5, 2], #[1, 0, 2, 3, 5,
    4, 6], #[1, 0, 6, 3, 5, 4, 2]]

theorem images_eq : fastTargetImages (378358 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378358
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378359



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 6, 3, 4, 5, 2], #[1, 0, 2, 3, 5,
    4, 6], #[1, 0, 6, 3, 5, 4, 2]]

theorem images_eq : fastTargetImages (378359 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378359
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378366



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 1, 6, 3, 4,
    5, 2], #[0, 1, 6, 4, 3, 5, 2]]

theorem images_eq : fastTargetImages (378366 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378366
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378367



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 1, 6, 3, 4,
    5, 2], #[0, 1, 6, 4, 3, 5, 2]]

theorem images_eq : fastTargetImages (378367 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378367
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378878



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 6, 3,
    4, 5, 2], #[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 5, 3, 2], #[0, 1, 6,
    5, 3, 4, 2], #[0, 1, 6, 5, 4, 3, 2], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0,
    2, 4, 3, 5, 6], #[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 5, 4, 3, 6], #[1,
    0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 5, 3, 2],
    #[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 5, 4, 3, 2]]

theorem images_eq : fastTargetImages (378878 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378878
end

section
namespace EN.Certificate.ReplayFastImages.Mask0378879



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[0, 1, 6, 3,
    4, 5, 2], #[0, 1, 6, 3, 5, 4, 2], #[0, 1, 6, 4, 3, 5, 2], #[0, 1, 6, 4, 5, 3, 2], #[0, 1, 6,
    5, 3, 4, 2], #[0, 1, 6, 5, 4, 3, 2], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0,
    2, 4, 3, 5, 6], #[1, 0, 2, 4, 5, 3, 6], #[1, 0, 2, 5, 3, 4, 6], #[1, 0, 2, 5, 4, 3, 6], #[1,
    0, 6, 3, 4, 5, 2], #[1, 0, 6, 3, 5, 4, 2], #[1, 0, 6, 4, 3, 5, 2], #[1, 0, 6, 4, 5, 3, 2],
    #[1, 0, 6, 5, 3, 4, 2], #[1, 0, 6, 5, 4, 3, 2]]

theorem images_eq : fastTargetImages (378879 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0378879
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380275



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 5, 6], #[1, 0, 2, 3, 5,
    4, 6], #[1, 2, 0, 5, 3, 4, 6], #[2, 0, 1, 4, 5, 3, 6], #[2, 1, 0, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (380275 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380275
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380278



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 4, 3, 2, 1, 6, 5]]

theorem images_eq : fastTargetImages (380278 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380278
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380279



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (380279 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380279
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380287



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 5, 6], #[0, 3, 4, 1, 2,
    6, 5], #[0, 4, 3, 2, 1, 6, 5]]

theorem images_eq : fastTargetImages (380287 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380287
end

section
namespace EN.Certificate.ReplayFastImages.Mask0380406



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (380406 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0380406
end
