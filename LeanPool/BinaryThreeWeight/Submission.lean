/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/

/-
Original source notice

MIT License

Copyright (c) 2026 Ranbaixin

Permission is hereby granted, free of charge, to any person obtaining a copy of this software
and associated documentation files (the "Software"), to deal in the Software without
restriction, including without limitation the rights to use, copy, modify, merge, publish,
distribute, sublicense, and/or sell copies of the Software, and to permit persons to whom the
Software is furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all copies or
substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING
BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND
NONINFRINGEMENT. IN NO EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM,
DAMAGES OR OTHER LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE SOFTWARE.
-/
module

public import LeanPool.BinaryThreeWeight.Arbitrary
public import LeanPool.BinaryThreeWeight.SelfSharp
public import LeanPool.BinaryThreeWeight.CubicClasses.ExactFour
public import LeanPool.BinaryThreeWeight.Motion
meta import LeanPoolLinters.Challenge

/-! Binary codes of length 48, coordinate motion, cubic signs and six-dimensional sections. -/

challenge_pair

open LeanPool.BinaryThreeWeight

public theorem problem_maximum_arbitrary_columns :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ Module.finrank (ZMod 2) C = k} 8 :=
  LeanPool.BinaryThreeWeight.maximum_arbitrary_columns

public theorem problem_arbitrary_dimension_bound :
    ∀ (C : Code) (_hw : AllowedWeights C),
      Module.finrank (ZMod 2) C ≤ 8 :=
  LeanPool.BinaryThreeWeight.arbitrary_dimension_bound

public theorem problem_maximum_arbitrary_three :
    IsGreatest {k : ℕ | ∃ C : Code, AllowedWeights C ∧ RealizesThree C ∧
      Module.finrank (ZMod 2) C = k} 8 :=
  LeanPool.BinaryThreeWeight.maximum_arbitrary_three

public theorem problem_maximum_self_complementary_arbitrary :
    IsGreatest {k : ℕ | ∃ C : Code, (1 : Word) ∈ C ∧
      (∀ x ∈ C, x ≠ 0 → 20 ≤ weight x ∧ 4 ∣ weight x) ∧
      Module.finrank (ZMod 2) C = k} 9 :=
  LeanPool.BinaryThreeWeight.maximum_self_complementary_arbitrary

open LeanPool.BinaryThreeWeight.Unrestricted (V representative)
open LeanPool.BinaryThreeWeight.Unrestricted.Four (catalog admissible represents)

public theorem problem_exact_classification :
    catalog.card = 4 ∧
    (∀ i ∈ catalog, admissible (representative i)) ∧
    ∀ g : V → ℤ, admissible g → ∃! i, i ∈ catalog ∧ represents g i :=
  LeanPool.BinaryThreeWeight.Unrestricted.Four.exact_classification

open LeanPool.BinaryThreeWeight.Bias (IsSign IsQuad diff)
open LeanPool.BinaryThreeWeight.Unrestricted (Frequency Marked SmallCubic)
open LeanPool.BinaryThreeWeight.Unrestricted.SmallCubic (Shape)
open LeanPool.BinaryThreeWeight.Unrestricted.Twist (Six Plane cut flat profile weightSum)

public theorem problem_six_split :
    open scoped Classical in
    ∀ (g : V → ℤ) (_s : IsSign g) (_q : ∀ v, IsQuad (diff g v))
      (_total : ∑ i, g i = -184),
      ∃ (L : Six →ₗ[ZMod 2] V) (x : V), Function.Injective L ∧
        SmallCubic (cut g L x) ∧ Shape (cut g L x) :=
  LeanPool.BinaryThreeWeight.Unrestricted.Twist.six_split

public theorem problem_profiles_at :
    open scoped Classical in
    ∀ {g : V → ℤ} (_s : IsSign g) (_q : ∀ v, IsQuad (diff g v))
      (_total : ∑ i, g i = -184) {u : V} (_m : Marked g u 128),
      ∃ (w x y z : V) (a b l : Frequency) (e : Six ≃ₗ[ZMod 2] ↥(flat a b l)),
        let f := fun v => g (w + v)
        let L := (flat a b l).subtype.comp e.toLinearMap
        Plane f u a b ∧ l u = 1 ∧ (a x = 1 ∧ b x = 0) ∧ (a y = 0 ∧ b y = 1) ∧
        (a z = 1 ∧ b z = 1) ∧ profile (weightSum f L x) (weightSum f L y) (weightSum f L z) :=
  LeanPool.BinaryThreeWeight.Unrestricted.Twist.profiles_at

public theorem problem_triples :
    open scoped Classical in
    ∀ {f g h : Six → ℤ} (_sf : IsSign f) (_sg : IsSign g) (_sh : IsSign h)
      (_cf : ∀ u, IsQuad (diff f u)) (_cg : ∀ u, IsQuad (diff g u))
      (_ch : ∀ u, IsQuad (diff h u)) (_fg : IsQuad (fun x => f x * g x))
      (_fh : IsQuad (fun x => f x * h x)) (_ord : (∑ x, f x) ≤ ∑ x, g x)
      (_ord' : (∑ x, g x) ≤ ∑ x, h x)
      (_total : (∑ x, f x) + (∑ x, g x) + (∑ x, h x) = -92),
      (∑ x, f x) = -36 ∧ (((∑ x, g x) = -36 ∧ (∑ x, h x) = -20) ∨
        ((∑ x, g x) = -28 ∧ (∑ x, h x) = -28)) :=
  LeanPool.BinaryThreeWeight.Unrestricted.Twist.triples

public theorem problem_bias :
    open scoped Classical in
    ∀ {f q : Six → ℤ} (_s : IsSign f) (_h : ∀ u, IsQuad (diff f u))
      (_t : IsSign q) (_k : IsQuad q),
      (8 : ℤ) ∣ (∑ x, f x * q x) - ∑ x, f x :=
  LeanPool.BinaryThreeWeight.Unrestricted.Twist.bias

public theorem problem_cubic_minimum :
    ∀ {G : Type*} [AddCommGroup G] [Fintype G] {g : G → ℤ} (_s : IsSign g)
      (_z : g 0 = 1) (_quad : ∀ u, IsQuad (diff g u)),
      -3 * (Fintype.card G : ℤ) ≤ 4 * ∑ x, g x :=
  LeanPool.BinaryThreeWeight.Bias.cubic_minimum

public theorem problem_fixed_motion_upper :
    ∀ {C : Code} {p : Equiv.Perm Position} [Fintype (fixedSubcode C p)] (_hw : AllowedWeights C),
      (Fintype.card (fixedSubcode C p) : ℤ) * (motion p - 8 : ℤ) ≤ 2304 :=
  LeanPool.BinaryThreeWeight.fixed_motion_upper

public theorem problem_fixed_motion_lower :
    ∀ {C : Code} {p : Equiv.Perm Position} [Fintype C] [Fintype (fixedSubcode C p)]
      (_hw : AllowedWeights C) (_hp : Preserves C p),
      40 * ((Fintype.card C : ℤ) - Fintype.card (fixedSubcode C p)) ≤
        (Fintype.card C : ℤ) * motion p :=
  LeanPool.BinaryThreeWeight.fixed_motion_lower
