/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0 and Mathlib v4.36.0.

module
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Basic.Finite.Prod

/-! # Shape in the Profile development -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Beal.Profile

/-- A positively graded additive group functor whose elements have
unrestricted coordinates over every ring. -/
structure Shape where
  /-- The underlying type of `Shape`, of type `Type → Type`. -/
  X : Type → Type
  [group (R : Type) [CommRing R] : AddCommGroup (X R)]
  /-- The index type of `Shape`, of type `Type`. -/
  D : Type
  [finite : Finite D]
  /-- The weight parameter of `Shape`, of type `D → ℕ`. -/
  w : D → ℕ
  pos : ∀ d, 0 < w d
  /-- The coord of `Shape`, of type `Type} [CommRing R] : X R ≃ (D → R`. -/
  coord {R : Type} [CommRing R] : X R ≃ (D → R)
  /-- The map of `Shape`, of type `Type} [CommRing R] [CommRing A] : (R →+* A) → (X R →+ X A`. -/
  map {R A : Type} [CommRing R] [CommRing A] : (R →+* A) → (X R →+ X A)
  /-- The rescaling of `Shape`, of type `Type} [CommRing R] : R → (X R →+ X R`. -/
  scale {R : Type} [CommRing R] : R → (X R →+ X R)
  coord_map {R A : Type} [CommRing R] [CommRing A]
    (f : R →+* A) (x : X R) (d : D) : coord (map f x) d = f (coord x d)
  coord_scale {R : Type} [CommRing R] (c : R) (x : X R) (d : D) :
    coord (scale c x) d = c ^ w d * coord x d

attribute [instance] Shape.group Shape.finite
attribute [simp] Shape.coord_map Shape.coord_scale

namespace Shape

variable {R A : Type} [CommRing R] [CommRing A] (S : Shape)

instance [Finite R] : Finite (S.X R) := Finite.of_equiv _ S.coord.symm

lemma ext {x y : S.X R} (h : ∀ d, S.coord x d = S.coord y d) : x = y :=
  S.coord.injective <| funext h

@[simp]
lemma coord_zero (d : S.D) : S.coord (0 : S.X R) d = 0 := by
  simpa [zero_pow (S.pos d).ne'] using S.coord_scale (0 : R) 0 d

@[simp]
lemma scale_one_apply (x : S.X R) : S.scale (1 : R) x = x :=
  S.ext (by simp)

@[simp]
lemma scale_zero_apply (x : S.X R) : S.scale (0 : R) x = 0 :=
  S.ext fun d => by simp [zero_pow (S.pos d).ne']

lemma scale_mul_apply (a b : R) (x : S.X R) :
    S.scale (a * b) x = S.scale a (S.scale b x) :=
  S.ext (by simp [mul_pow, mul_assoc])

lemma map_scale (f : R →+* A) (a : R) (x : S.X R) :
    S.map f (S.scale a x) = S.scale (f a) (S.map f x) :=
  S.ext (by simp)

/-- The identity of type `Shape where X R` used in the profile estimates. -/
abbrev id : Shape where
  X R := R
  group := by intros; infer_instance
  D := Unit
  w _ := 1
  pos _ := Nat.zero_lt_succ _
  coord := (Equiv.funUnique _ _).symm
  map f := f.toAddMonoidHom
  scale c := AddMonoidHom.mulLeft c
  coord_map _ _ _ := rfl
  coord_scale _ _ _ := by rw [pow_one]; rfl

/-- A homogeneous additive map of weighted degree `n/m`. -/
structure Unary (m n : ℕ) (S T : Shape) where
  /-- The `f` function of `Unary`, of type `Type} [CommRing R] : S.X R →+ T.X R`. -/
  f {R : Type} [CommRing R] : S.X R →+ T.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) :
    T.map φ (f x) = f (S.map φ x)
  f_scale {R : Type} [CommRing R] (c : R) (x : S.X R) :
    f (S.scale (c ^ m) x) = T.scale (c ^ n) (f x)

/-- A bilinear map of weighted degree one in each variable. -/
structure Bilin (S T U : Shape) where
  /-- The `f` function of `Bilin`, of type `Type} [CommRing R] : S.X R →+ T.X R →+ U.X R`. -/
  f {R : Type} [CommRing R] : S.X R →+ T.X R →+ U.X R
  map_f {R A : Type} [CommRing R] [CommRing A] (φ : R →+* A) (x : S.X R) (y : T.X R) :
    U.map φ (f x y) = f (S.map φ x) (T.map φ y)
  scale_l {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f (S.scale c x) y = U.scale c (f x y)
  scale_r {R : Type} [CommRing R] (c : R) (x : S.X R) (y : T.X R) :
    f x (T.scale c y) = U.scale c (f x y)

/-- The multiplication of type `Bilin id id id where f` used in the profile estimates. -/
abbrev mul : Bilin id id id where
  f := AddMonoidHom.mul
  map_f φ := map_mul φ
  scale_l c x y := mul_assoc c x y
  scale_r c x y := mul_left_comm x c y

/-- Criterion for exactness under pullback of a unary map:
each input coordinate occurs as some output coordinate with matching weights. -/
def Unary.Reflects {m n : ℕ} {S T : Shape} (g : Unary m n S T) : Prop :=
  ∀ i, ∃ j, m * S.w i = n * T.w j ∧
    ∀ {R : Type} [CommRing R] (x : S.X R), T.coord (g.f x) j = S.coord x i

end Shape
end OAI.NumberTheory.Beal.Profile
