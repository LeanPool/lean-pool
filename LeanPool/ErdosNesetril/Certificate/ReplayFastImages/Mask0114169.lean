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
namespace EN.Certificate.ReplayFastImages.Mask0114169



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (114169 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114169
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114170



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (114170 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114170
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114171



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (114171 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114171
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114174



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (114174 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114174
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114175



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (114175 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114175
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114489



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3, 2,
    4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (114489 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114489
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114490



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (114490 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114490
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114491



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (114491 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114491
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114494



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (114494 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114494
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114495



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (114495 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114495
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114554



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (114554 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114554
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114555



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 2, 3, 4,
    5, 6], #[1, 0, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (114555 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114555
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114556



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 3, 2, 4,
    5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (114556 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114556
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114557



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[1, 0, 3, 2, 4,
    5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (114557 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114557
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114558



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (114558 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114558
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114559



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (114559 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114559
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114686



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3, 2,
    4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (114686 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114686
end

section
namespace EN.Certificate.ReplayFastImages.Mask0114687



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3, 2,
    4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (114687 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0114687
end
