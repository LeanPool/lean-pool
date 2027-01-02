/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Length
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.Cat.Tensor.Extra

/-!
# Site packs and rectangle approximation

A pack gives one object at each of the left sites and one at each of the right sites.
The pair object is the tensor. Usually both site sets coincide.

Rectangles here mean `Ob.cross`: **sum of cylinders**. We will use approximations
from above of a family of cuts on pair objects, by intersections of a uniformly
bounded number of rectangles, with the local factors depending only on the site
(no dependence on its partner).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.MRP
open Sheet OAI.NumberTheory.HeckeWeil.AR
universe u v

/-- Objects of a sheet for each left site in `I` and each right site in `J`. -/
@[ext] structure Pack (C : Sheet) (I : Type u) (J : Type u := I) where
  /-- The object at each left site. -/
  l : I → C.Ob
  /-- The object at each right site. -/
  r : J → C.Ob

namespace Pack
variable {C : Sheet} {I J : Type u} {K L : Type v}

/-- Every object of the pack has positive rank. -/
structure Live [C.Length] (P : Pack C I J) : Prop where
  l (i : I) : 0 < (P.l i).rk
  r (j : J) : 0 < (P.r j).rk

/-- The pack reindexed along maps of the left and right site sets. -/
def reindex (P : Pack C I J) (s : K → I) (t : L → J) : Pack C K L :=
  ⟨fun k => P.l (s k), fun k => P.r (t k)⟩

variable [C.Tensor]

instance : Monoid (Pack C I J) where
  one := ⟨fun _ => 1, fun _ => 1⟩
  mul P Q := ⟨fun i => P.l i * Q.l i, fun j => P.r j * Q.r j⟩

  one_mul P := by
      ext
      · exact one_mul _
      · exact one_mul _
  mul_one P := by
      ext
      · exact mul_one _
      · exact mul_one _
  mul_assoc P Q R := by
      ext
      · exact mul_assoc ..
      · exact mul_assoc ..

@[simp] theorem l_one (i : I) : (1 : Pack C I J).l i = 1 := rfl
@[simp] theorem r_one (j : J) : (1 : Pack C I J).r j = 1 := rfl
@[simp] theorem l_mul (P Q : Pack C I J) (i : I) : (P*Q).l i = P.l i * Q.l i := rfl
@[simp] theorem r_mul (P Q : Pack C I J) (j : J) : (P*Q).r j = P.r j * Q.r j := rfl

variable (P : Pack C I J)

/-- The object of the pair `(i, j)`: the tensor product of the left and right site objects. -/
def obj (i : I) (j : J) : C.Ob := P.l i * P.r j
/-- The full cut of the pair object. -/
def full (i : I) (j : J) : C.Cut := (P.obj i j).full

variable [C.Rectangle]

/-- The cross of the site cuts `X i` and `Y j` in the pair object. -/
def cross (X : I → C.Cut) (Y : J → C.Cut) (i : I) (j : J) : C.Cut :=
  (P.l i).cross (P.r j) (X i) (Y j)

/-- Intersection of at most m rectangle arrays. -/
inductive Simple (P : Pack C I J) : ℕ → (I → J → C.Cut) → Prop
  | full (m : ℕ) : Simple P m P.full
  | step {m U} (h : Simple P m U) {X : I → C.Cut} {Y : J → C.Cut}
      (hx : ∀ i, X i ≤ (P.l i).full) (hy : ∀ j, Y j ≤ (P.r j).full) :
      Simple P (m+1) (U ⊓ P.cross X Y)

/-- Uniform relative approximation from above. Implies `U ≤ P.full`. -/
def Approx [C.Length] (m : ℕ) (δ : ℝ) (U : I → J → C.Cut) : Prop :=
  ∃ V, P.Simple m V ∧ U ≤ V ∧
    ∀ i j, len (V i j) ≤ len (U i j) + δ * (P.obj i j).rk

variable {P} {m : ℕ} {δ : ℝ} {U : I → J → C.Cut}

theorem Simple.le_full (h : P.Simple m U) : U ≤ P.full := by
  induction h with
  | full => exact le_rfl
  | step _ _ _ ih => exact inf_le_left.trans ih

theorem Approx.le_full [C.Length] (h : P.Approx m δ U) : U ≤ P.full := by
  obtain ⟨_,hv,h,_⟩ := h
  exact h.trans hv.le_full

end Pack
end OAI.NumberTheory.BSD.RADCOM.MRP
