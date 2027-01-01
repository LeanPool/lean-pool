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
namespace EN.Certificate.ReplayFastImages.Mask0375919



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (375919 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375919
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375932



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[2, 6, 0, 3,
    4, 5, 1], #[2, 6, 0, 3, 5, 4, 1], #[2, 6, 0, 4, 3, 5, 1], #[2, 6, 0, 4, 5, 3, 1], #[2, 6, 0,
    5, 3, 4, 1], #[2, 6, 0, 5, 4, 3, 1]]

theorem images_eq : fastTargetImages (375932 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375932
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375933



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (375933 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375933
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375934



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6], #[2, 6, 0, 3,
    4, 5, 1], #[2, 6, 0, 3, 5, 4, 1], #[2, 6, 0, 4, 3, 5, 1], #[2, 6, 0, 4, 5, 3, 1], #[2, 6, 0,
    5, 3, 4, 1], #[2, 6, 0, 5, 4, 3, 1]]

theorem images_eq : fastTargetImages (375934 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375934
end

section
namespace EN.Certificate.ReplayFastImages.Mask0375935



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 2, 4, 3,
    5, 6], #[0, 1, 2, 4, 5, 3, 6], #[0, 1, 2, 5, 3, 4, 6], #[0, 1, 2, 5, 4, 3, 6]]

theorem images_eq : fastTargetImages (375935 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0375935
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376039



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 2, 3, 4, 5, 6], #[1, 0, 2, 3, 5, 4, 6], #[1, 0, 3, 2,
    4, 5, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (376039 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376039
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376043



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[1, 0, 2, 4, 3, 5, 6]]

theorem images_eq : fastTargetImages (376043 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376043
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376047



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6]]

theorem images_eq : fastTargetImages (376047 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376047
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376056



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 3, 2, 6], #[1, 0, 5, 4,
    2, 3, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (376056 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376056
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376057



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6], #[1, 0, 4, 5, 2, 3, 6], #[1, 0, 4, 5, 3, 2, 6], #[1, 0, 5, 4,
    2, 3, 6], #[1, 0, 5, 4, 3, 2, 6]]

theorem images_eq : fastTargetImages (376057 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376057
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376058



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (376058 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376058
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376059



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6]]

theorem images_eq : fastTargetImages (376059 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376059
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376062



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (376062 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376062
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376063



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 3, 5, 4, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (376063 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376063
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376303



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 3, 2, 5, 6], #[1, 0, 2, 3,
    4, 5, 6], #[1, 0, 2, 4, 3, 5, 6], #[1, 0, 3, 2, 4, 5, 6], #[1, 0, 3, 4, 2, 5, 6], #[1, 0, 4,
    2, 3, 5, 6], #[1, 0, 4, 3, 2, 5, 6]]

theorem images_eq : fastTargetImages (376303 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376303
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376310



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 5,
    4, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (376310 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376310
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376311



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 3, 2, 4, 5, 6], #[1, 0, 2, 3, 5,
    4, 6], #[1, 0, 3, 2, 5, 4, 6]]

theorem images_eq : fastTargetImages (376311 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376311
end

section
namespace EN.Certificate.ReplayFastImages.Mask0376318



/-- The distinct relabeling images of the active positions in the given mask. -/
def images : List (Array ℕ) := [#[0, 1, 2, 3, 4, 5, 6], #[0, 1, 2, 4, 3, 5, 6], #[0, 1, 3, 2, 4,
    5, 6], #[0, 1, 3, 4, 2, 5, 6], #[0, 1, 4, 2, 3, 5, 6], #[0, 1, 4, 3, 2, 5, 6]]

theorem images_eq : fastTargetImages (376318 : ActiveMask 5) = images := by
  decide +kernel

end EN.Certificate.ReplayFastImages.Mask0376318
end
