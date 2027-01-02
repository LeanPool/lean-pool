/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.A.Loom.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C07.B.Const
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Extra

/-! # Horizontal and paired test cuts -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

variable {Λ ι : Type*}

namespace Sheet.Ob

variable {C : Sheet}

/-- Horizontal simplex kernel for a tuple of labels at total depth e. -/
def horizontal (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut)
    (Z : Finset ℕ) (g : ℕ → Λ) (e : ℝ) : C.Cut :=
  sInf (insert X.full <|
    (fun d : ℕ → ℝ => fjoin ⊥ Z fun i => p i (g i) (d i)) ''
    {d | (∀ i ∈ Z, 0 ≤ d i) ∧ ∑ i ∈ Z, d i ≤ e})

/-- The `fmeet` over `s` of the horizontal rectangles with labels `τ i` and depth `e` crossed with
the cuts `K i`. -/
def horizontalTest [C.Tensor] [C.Rectangle] (X : C.Ob) (p : ℕ → Λ → ℝ → C.Cut)
    (Z : Finset ℕ) (M : C.Ob) (s : Finset ι)
    (τ : ι → ℕ → Λ) (K : ι → C.Cut) (e : ℝ) : C.Cut :=
  fmeet (X*M).full s fun i => X.cross M (X.horizontal p Z (τ i) e) (K i)

end Sheet.Ob

namespace Cones.Loom

variable {W : Coh} (l : Loom W Λ)

/-- The horizontal rectangle cut of the loom's `Z` object on the axes `Z` with labels `g` and depth
`e`. -/
abbrev horizontal (Z : Finset ℕ) (g : ℕ → Λ) (e : ℝ) : W.G.Cut :=
  (W.η.ob l.Z).horizontal l.packZ Z g e

/-- The horizontal test cut of the loom's `Z` object with its horizontal packets. -/
abbrev horizontalTest (Z : Finset ℕ) (M : W.G.Ob) (s : Finset ι)
    (τ : ι → ℕ → Λ) (K : ι → W.G.Cut) (e : ℝ) : W.G.Cut :=
  (W.η.ob l.Z).horizontalTest l.packZ Z M s τ K e

/-- The `fmeet` over `s` of the constant offset-paired cones of the loom net crossed with the cuts
`K i`. -/
def pairedTest [Add Λ] (B : Box) (w : ℝ) (Y : Finset ℕ) (j : ℕ → ℕ)
    (M : W.G.Ob) (s : Finset ι)
    (τ : ι → ℕ → Λ) (K : ι → W.G.Cut) (e a : ℝ) : W.G.Cut :=
  let X := W.η.ob (l.obj B w)
  fmeet (X*M).full s fun i =>
    X.cross M ((l.net B w).cone B (.offset Y j (τ i)) (.const Y e a)) (K i)

end Cones.Loom

end OAI.NumberTheory.BSD.RADCOM
