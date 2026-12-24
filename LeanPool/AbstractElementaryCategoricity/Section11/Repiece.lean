/-
Copyright (c) 2026 Lars Warren Ericson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lars Warren Ericson
-/
/- Modified from the original for inclusion in Lean Pool. -/
module

public import LeanPool.AbstractElementaryCategoricity.Section11.JointFreshness

/-!
# Re-piecing a geometric system (statement audit helper)

`GeometricSystem.repiece Y P` keeps every vertex, map and independence predicate of `Y` and
replaces the pieces by `P`. The identity is an arrow `Y.repiece P → Y` when `P ⊆ Y.piece`, and
an arrow `f : X → Y` factors through `Y.repiece (f '' X.piece)` with no complementary pieces.
-/

@[expose] public section

namespace AEC
section

universe u

open FirstOrder Cardinal

variable {K : AbstractElementaryClass.{u}} {n : ℕ} {L : Set (Finset (Fin n))}

/-- `Y` with its pieces replaced by `P`. -/
def GeometricSystem.repiece (Y : GeometricSystem K n L)
    (P : ∀ s, s ∈ L → Set (Y.vertex s).carrier) : GeometricSystem K n L where
  admissible := Y.admissible
  level := Y.level
  vertex := Y.vertex
  inK := Y.inK
  le := Y.le
  le_strong := Y.le_strong
  le_refl := Y.le_refl
  le_trans := Y.le_trans
  indep := Y.indep
  inP t := PointClosureOf (Y.indep t)
    {y | ∃ s, ∃ hs : s ∈ L, ∃ hst : s ⊆ t, ∃ z, z ∈ P s hs ∧ Y.le hst z = y}
  piece := P
  pieceRank s hs := #(P s hs)
  piece_card _ _ := rfl
  span _ := rfl


end
end AEC
