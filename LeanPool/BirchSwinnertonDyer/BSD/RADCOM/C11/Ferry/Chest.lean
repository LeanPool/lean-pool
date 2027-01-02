/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Ferry.Port
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C12.FrameSet
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C11.Fam.GenInv
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.GroupSpace
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C06.Split.Defs
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.QMat.Borel

/-! # Chests: space, marks and labels -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C11.Ferry
open Sheet OAI.NumberTheory.HeckeWeil.AR

open C12 CategoryTheory
open scoped Quaternion
variable {C : Sheet} [C.Linear KB] [C.Tensor] [C.Length] [C.Ranked]

/-- Bundle of data for a ferry: a space, curve-valued marks, frames and labels on two shells. -/
structure Chest (S T : Shell C) (a : ℕ) (I : Type) [Fintype I] where
  /-- The base space over which the marks and port operators live. -/
  X : AG.Space KB
  /-- The curve-valued mark on `X` for each index in `I`. -/
  marks : I → (X ⟶ Curve.aux.X KB)
  /-- The paired space, mapping to `X` by `left` and `right`. -/
  P : AG.Space KB
  /-- The first projection from the paired space `P` to `X`. -/
  left : P ⟶ X
  /-- The second projection from the paired space `P` to `X`. -/
  right : P ⟶ X
  /-- The object on which the first port acts; the second uses `W * W`. -/
  W : C.Ob
  /-- The unary port over `X` on the shell `S` and object `W`. -/
  one : Port S W X
  /-- The paired port over `P` on the shell `T` and object `W * W`. -/
  two : Port T (W * W) P
  /-- The product compatibility joining the unary operator with itself into the paired one. -/
  j : one.op.Joins one.op two.op left right (W*W).id
  /-- The set of frames indexed by `I` used for labelling. -/
  frames : FrameSet a I
  /-- The label on endomorphisms of `W` with values in the frames. -/
  Y : Label W.End frames.Val
  /-- The label on endomorphisms of `W * W` with values in relative rotations. -/
  R : Label (W * W).End (Rot a)

namespace Chest

variable {a : ℕ} {I : Type} [Fintype I] {S T : Shell C} (b : Chest S T a I)

/-- The integer linear combination `∑ x i • marks i` of the curve-valued marks. -/
def mark (x : I → ℤ) : b.X ⟶ Curve.aux.X KB :=
  ∑ i, x i • b.marks i

/-- The pullback of the theta line along the combined mark `x`. -/
def unaryLine (x : I → ℤ) : AG.Line b.X :=
  (Curve.aux.theta KB).pull (b.mark x)

/-- The pullback of the theta line to the pair space along the mark `x` on the left plus the mark
`y` on the right. -/
def pairLine (x y : I → ℤ) : AG.Line b.P :=
  (Curve.aux.theta KB).pull ((b.left ≫ b.mark x) + (b.right ≫ b.mark y))

/-- The joint label pairing two copies of `Y` with `R`. -/
def coarse : Label (b.W * b.W).End b.frames.PairVal :=
  (b.Y.tensor b.Y).pair b.R

/-- The set of frames whose vector applied to `x` has squared norm greater than `t`. -/
def high (x : I → ℤ) (t : ℝ) : Set b.frames.Val :=
  {y | t < ‖y.val.vec (fun i => x i)‖ ^ 2}

variable [C.Ab] [C.Rectangle]

/-- Validity of a chest for chart families and a box: blank origin, valid ports, box isomorphisms,
generation and cocycle. -/
structure Valid (c : ℍ → Chart S ℝ) (d : ℍ → ℍ → Chart T ℝ) (B : S.Box S T) : Prop where
  blank {F U} : (c 0).Reg F U → (c 0).deg F U = 0
  boxed (z w) : (c z).Boxed (c w) (d z w) B
  pos : 0 < b.W.rk
  one (z) : b.one.Valid (c z)
  two (z w) : b.two.Valid (d z w)
  box (z w) : (d z w).Isom (B.box b.one.base b.one.base) b.two.base (b.W*b.W).id
  gen : GenInv (Set.range b.j.left.φ ∪ Set.range b.j.right.φ)
  cocycle : b.R.IsCocycle
  comm : (b.Y.tensor b.Y).Commutes b.R
  unary_acts (z H) : b.one.Acts (c z) (b.Y.proj H)
  pair_acts (z w H) : b.two.Acts (d z w) (b.coarse.proj H)
  opt (x t) :
    ((c 1).D (b.one.ev (b.unaryLine x))).Opt t (b.Y.cut (b.high x t))
  bound (z w : ℍ) (x y : I → ℤ) (H : Set b.frames.PairVal)
      (hH : MeasurableSet H) (bnd : ℝ)
      (h : ∀ p ∈ H, ‖b.frames.pairRead z w p (fun i => x i)
          (fun i => y i)‖ ^ 2 ≤ bnd) :
    (d z w).deg (b.two.ev (b.pairLine x y)) (b.coarse.cut H) ≤
      len (b.coarse.cut H) * bnd

end Chest
end OAI.NumberTheory.BSD.RADCOM.C11.Ferry
