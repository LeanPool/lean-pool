/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.SectionsHom
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Cat.TestOps
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C05.Grid.Operations

/-!
# Approximating volume

The slow exhaustion consequence needed to extract good grids is formulated
as the `VolumeTheory` task. Also deduce tensor compatibility.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C05.Grid

open Sheet Filter Topology

variable {k : Kinds}

/-- A sequence of tests always valid on `s`, such that for each width,
after some threshold (independent of grid) the test lengths bound volume above.
Lengths converge to volume and have a uniform polynomial bound in width.
-/
structure VolumeTests (s : Shape k) (F : Face) where
  /-- The sequence of restriction tests used to approximate volume. -/
  test : ℕ → ResTest
  /-- The threshold index attached to each width. -/
  threshold : HMat ℕ → ℕ
  /-- The real constant `M` of the approximation estimates. -/
  M : ℝ
  /-- The natural exponent `d` of the approximation estimates. -/
  d : ℕ
  valid (n : ℕ) : (test n).Valid s.Node
  estimate {T : Tower} [T.Laws] {C : Sheet}
    [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]
    {W : Grid T C} {rw m A} :
      W.IsGrid s rw m → s.Valid rw A →
      Tendsto (fun n => (test n).len W A) atTop (𝓝 (W.vol s F A)) ∧
      (∀ n ≥ threshold A, W.vol s F A ≤ (test n).len W A) ∧
      ∀ n, (test n).len W A ≤ m * (M * (1 + ‖A‖) ^ d)

/-- Existence of volume tests for every face of a shape. -/
class VolumeTheory : Prop where
  exists_tests {k : Kinds} {s : Shape k} {F : Face} :
    s.IsFace F → Nonempty (VolumeTests s F)

variable {s : Shape k} {F G : Face} {A : HMat ℕ} {rw : Bool} {m : ℝ}
  {T : Tower} {C : Sheet} {W Z : Grid T C}

section
variable [C.Tensor] {d : Face → Prop}

theorem AgreeNodes.tensorRight (a : W.AgreeNodes d Z) (X) :
    (W.tensorRight X).AgreeNodes d (Z.tensorRight X) where
  wall n := by
    simp only [Grid.tensorRight, make, arrow_wall]
    rw [a.X n, a.d_eq n]
  mark n := by
    funext H A t
    simp only [Grid.tensorRight, make, arrow_mark, a.mark n]
  res n := by
    funext H A
    simp only [Grid.tensorRight, make, arrow_res, a.res n]

end

variable [T.Laws] [C.Length] [C.Complete] [C.HonestMeets] [C.Ab] [C.Linear KB]

namespace VolumeTests

variable (q : VolumeTests s F)

theorem tendsto (w : W.IsGrid s rw m) (ha : s.Valid rw A) :
    Tendsto (fun n => (q.test n).len W A) atTop (𝓝 (W.vol s F A)) :=
  (q.estimate w ha).1

theorem lower (w : W.IsGrid s rw m) (ha : s.Valid rw A)
    {n} (hn : q.threshold A ≤ n) : W.vol s F A ≤ (q.test n).len W A :=
  (q.estimate w ha).2.1 _ hn

theorem bound (w : W.IsGrid s rw m) (ha : s.Valid rw A) (n) :
    (q.test n).len W A ≤ m * (q.M * (1 + ‖A‖) ^ q.d) :=
  (q.estimate w ha).2.2 _

end VolumeTests

variable [C.Tensor] [C.Rectangle] [C.Biexact] [C.ProductLength] [C.Compatible KB]

namespace Iso

variable {n : ℝ} {X : C.Ob}
  {f : Face → HMat ℕ → C.Arr}
  (i : (W.tensorRight X).Iso (s.dom rw) Z f)
  (w : W.IsGrid s rw m) (z : Z.IsGrid s rw n)
include i w z

end Iso
end OAI.NumberTheory.BSD.RADCOM.C05.Grid
