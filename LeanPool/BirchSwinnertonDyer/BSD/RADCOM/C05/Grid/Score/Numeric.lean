/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Field.Subfield.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Numeric data for the four-curve score
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C05.Four

/-! ## Masks for coordinate faces -/

/-- Freed axes in a block. -/
abbrev Mask := Bool × Bool

namespace Mask

/-- The mask with neither coordinate free. -/
def pin : Mask := (false, false)
/-- The mask with only the first coordinate free. -/
def left : Mask := (true, false)
/-- The mask with only the second coordinate free. -/
def right : Mask := (false, true)
/-- The mask with both coordinates free. -/
def both : Mask := (true, true)

/-- The number of free coordinates of a mask. -/
def free (i : Mask) : ℕ := i.1.toNat + i.2.toNat

end Mask

/-- Freed axes in both blocks. -/
abbrev Label := Mask × Mask

namespace Label

/-- The total number of free coordinates of a label. -/
def free (i : Label) : ℕ := i.1.free + i.2.free

/-- The label `(pin, pin)`. -/
def P : Label := (.pin, .pin)
/-- The label `(left, pin)`. -/
def A : Label := (.left, .pin)
/-- The label `(right, pin)`. -/
def B : Label := (.right, .pin)
/-- The label `(pin, left)`. -/
def C : Label := (.pin, .left)
/-- The label `(pin, right)`. -/
def H : Label := (.pin, .right)
/-- The label `(right, right)`. -/
def X : Label := (.right, .right)
/-- The label `(both, left)`. -/
def Y : Label := (.both, .left)
/-- The label `(left, both)`. -/
def Z : Label := (.left, .both)
/-- The label `(both, both)`. -/
def D : Label := (.both, .both)

end Label

/-! ## Numerical behavior -/

/-- Numerical data of the configuration: two numbers `k`, `t` and a value `r` for each label. -/
structure Values where
  /-- The number `k` of the configuration. -/
  k : ℝ
  /-- The number `t` of the configuration. -/
  t : ℝ
  /-- The value `r` assigned to each label. -/
  r : Label → ℝ

namespace Values

variable (v : Values)

/-- The lower and upper bounds relating `k`, `t` and the label values. -/
structure Good : Prop where
  lower_t : v.r .D ≤ v.t
  lower_k : v.r .X + v.r .Y + v.r .Z ≤ v.t + v.k
  upper_t : v.t ≤ min (min (v.r .X) (v.r .Y)) (v.r .Z)
  upper_k : v.k ≤ min (v.r .B + v.r .H)
    (min (min (v.r .A + v.r .B) (v.r .A + v.r .H))
      (min (v.r .C + v.r .B) (v.r .C + v.r .H)))

/-- The lower bound on `t` is attained: `r D = t`. -/
def ExactT : Prop := v.r .D = v.t

/-- The lower bound on `k` is attained: `r X + r Y + r Z = t + k`. -/
def ExactK : Prop := v.r .X + v.r .Y + v.r .Z = v.t + v.k

/-- Midpoint convexity of `k` and `t` across three value sets, with propagation of exactness
downwards. -/
structure Step (a b c : Values) : Prop where
  mid_k : 2 * b.k ≤ a.k + c.k
  mid_t : 2 * b.t ≤ a.t + c.t
  down_t : b.ExactT → a.ExactT
  down_k : b.ExactK → a.t + c.t = 2 * b.t → a.ExactK

end Values

/-! ## Pairs of 2×2 blocks -/

/-- Coordinates along cost directions (1,0,0), (0,1,0), (1,1,1). -/
abbrev Block := Fin 3 → ℝ

namespace Block

/-- The block with entries `(a - x, b - x, x)`. -/
def ofEntries (a b x : ℝ) : Block := ![a - x, b - x, x]

variable (U : Block)

/-- The first diagonal entry `U 0 + U 2` of the block. -/
def a : ℝ := U 0 + U 2
/-- The second diagonal entry `U 1 + U 2` of the block. -/
def b : ℝ := U 1 + U 2
/-- The off-diagonal entry `U 2` of the block. -/
def x : ℝ := U 2

/-- The determinant `a * b - x^2`. -/
def det : ℝ := U.a * U.b - U.x ^ 2

/-- The difference `a - det`. -/
def gap : ℝ := U.a - U.det

/-- Positive semidefiniteness of the block: `a`, `b` and `det` are nonnegative. -/
structure PSD : Prop where
  a : 0 ≤ U.a
  b : 0 ≤ U.b
  det : 0 ≤ U.det

/-- A positive semidefinite block with `a + m |x|` and `b + m |x|` at most `1`. -/
structure Small (m : ℝ) : Prop extends U.PSD where
  left : U.a + m * |U.x| ≤ 1
  right : U.b + m * |U.x| ≤ 1

/-- The capacity factor of a mask: `1`, `a`, `b` or the determinant. -/
def factor (i : Mask) : ℝ :=
  match i with
  | (false, false) => 1
  | (true, false) => U.a
  | (false, true) => U.b
  | (true, true) => U.det

/-- All three coordinates of the block lie in the subfield. -/
def In (S : Subfield ℝ) : Prop := ∀ i, U i ∈ S

end Block

/-- Three positive cost rays (the coordinate directions for `Block`),
plus one more (1,1,−1) in entry description. -/
inductive Ray
  | axis (i : Fin 3)
  | anti

/-- The block direction of a ray: a coordinate vector, or the antidiagonal direction. -/
def Ray.vec : Ray → Block
  | .axis i => Pi.single i 1
  | .anti => Block.ofEntries 1 1 (-1)

/-- A pair of blocks, indexed by `Bool`. -/
abbrev Duo := Bool → Block

namespace Duo

variable (u : Duo)

/-- The product of the capacity factors of the two blocks for the masks of the label. -/
def cap (i : Label) : ℝ := (u false).factor i.1 * (u true).factor i.2

/-- The model value `cap X + cap Y + cap Z - cap D`. -/
def model : ℝ := u.cap .X + u.cap .Y + u.cap .Z - u.cap .D

/-- Both blocks are `Small m`. -/
def Small (m : ℝ) : Prop := ∀ b, (u b).Small m

/-- Both blocks have coordinates in the subfield. -/
def In (S : Subfield ℝ) : Prop := ∀ b, (u b).In S

/-- Coordinates in the subfield and both blocks `Small 1`. -/
def Box (S : Subfield ℝ) : Prop := u.In S ∧ u.Small 1

/-- The duo equal to `t` times the ray vector in block `b` and zero in the other. -/
def cost (b : Bool) (d : Ray) (t : ℝ) : Duo := Pi.single b (t • d.vec)

/-- Cost increments: nonnegative multiples in the subfield of a ray direction in one block. -/
inductive Cost (S : Subfield ℝ) : Duo → Prop
  | step (b : Bool) (d : Ray) {t : ℝ} : t ∈ S → 0 ≤ t → Cost S (cost b d t)

end Duo

/-- Numerical behavior of a full grid on a small box of widths. -/
structure FullProfile (S : Subfield ℝ) (v : Duo → Values) : Prop where
  good {u : Duo} : u.Box S → (v u).Good
  cap {u : Duo} : u.Box S → (v u).r = u.cap
  step {u d : Duo} : Duo.Cost S d → u.Box S → (u + d).Box S → (u + d + d).Box S →
    Values.Step (v u) (v (u + d)) (v (u + d + d))

end OAI.NumberTheory.BSD.RADCOM.C05.Four
