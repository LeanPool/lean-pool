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
namespace EN.Certificate.ReplayFastImages.Mask0044287



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 5, 4, 6], #[0, 2, 1, 3, 4,
    6, 5], #[0, 2, 3, 1, 6, 4, 5], #[0, 3, 1, 2, 5, 6, 4], #[0, 3, 2, 1, 6, 5, 4]]

theorem images_eq : fastTargetImages (44287 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044287
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044336



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 6, 5], #[1, 0, 3, 2, 5,
    4, 6], #[1, 3, 0, 5, 2, 6, 4], #[2, 0, 4, 1, 6, 3, 5], #[2, 4, 0, 6, 1, 5, 3], #[3, 1, 5, 0,
    6, 2, 4], #[3, 5, 1, 6, 0, 4, 2], #[4, 2, 6, 0, 5, 1, 3], #[4, 6, 2, 5, 0, 3, 1], #[5, 3, 6,
    1, 4, 0, 2], #[5, 6, 3, 4, 1, 2, 0], #[6, 4, 5, 2, 3, 0, 1], #[6, 5, 4, 3, 2, 1, 0]]

theorem images_eq : fastTargetImages (44336 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044336
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044337



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (44337 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044337
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044339



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 2, 1, 4, 3, 6, 5]]

theorem images_eq : fastTargetImages (44339 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044339
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044340



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[3, 1, 5, 0, 6, 2, 4]]

theorem images_eq : fastTargetImages (44340 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044340
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044341



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44341 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044341
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044342



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44342 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044342
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044343



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44343 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044343
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044477



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44477 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044477
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044478



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44478 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044478
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044479



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44479 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044479
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044526



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44526 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044526
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044527



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44527 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044527
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044534



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (44534 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044534
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044535



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (44535 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044535
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044536



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44536 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044536
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044537



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44537 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044537
end

section
namespace EN.Certificate.ReplayFastImages.Mask0044538



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6]]

theorem images_eq : fastTargetImages (44538 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0044538
end
