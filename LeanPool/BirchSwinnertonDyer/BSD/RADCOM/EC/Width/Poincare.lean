/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Gauss

/-!
# The Poincaré line and cube identities

Over an arbitrary smooth base. We use Picard classes for identities;
rigidifying gives coherent identifications (see `Width.Canon`).
Sign convention: θ(x+y) = θ(x) + θ(y) + P(x,y).

* `OAI.NumberTheory.BSD.RADCOM.CubeLaw`: additivity in Pic of P(x,-), service by #23.
* `E.pic_poincare_*`: bilinearity.
* `E.pic_theta_*`: quadraticity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

variable (E : Curve) {A B : Type} [CommRing A] [CommRing B] [E.Smooth A]
variable {Y Z : Space A}

namespace Curve

variable (x y : Y ⟶ E.X A)

/-- Poincaré line on a test space. -/
def poincare : Line Y :=
  (E.theta A).pull (x + y) - ((E.theta A).pull x + (E.theta A).pull y)

theorem poincare_comm : E.poincare x y = E.poincare y x := by
  rw [poincare,poincare, add_comm x, add_comm ((E.theta A).pull x)]

@[simp] theorem poincare_zero_left : E.poincare 0 y = 0 := by simp [poincare]

@[simp] theorem poincare_zero_right : E.poincare x 0 = 0 := by simp [poincare]

theorem pull_theta_add :
    (E.theta A).pull (x + y) =
      (E.theta A).pull x + (E.theta A).pull y + E.poincare x y :=
  (add_sub_cancel ..).symm

theorem pic_poincare :
    (E.poincare x y).pic =
      (x + y).pic (E.theta A).pic - (x.pic (E.theta A).pic + y.pic (E.theta A).pic) := by
  rw [poincare, map_sub, map_add, Line.pic_pull, Line.pic_pull, Line.pic_pull]

theorem pull_poincare (f : Z ⟶ Y) :
    (E.poincare x y).pull f = E.poincare (f ≫ x) (f ≫ y) := by
  rw [poincare, Line.pull_sub, Line.pull_add, ← Line.pull_comp, ← Line.pull_comp,
      ← Line.pull_comp, Hom.comp_add, poincare]

theorem pic_pull_poincare (f : Z ⟶ Y) :
    f.pic (E.poincare x y).pic = (E.poincare (f ≫ x) (f ≫ y)).pic := by
  rw [← Line.pic_pull, pull_poincare]

theorem base_poincare [E.Smooth B] (φ : A →+* B) :
    (E.poincare x y).base φ = E.poincare (A := B) (x.base φ) (y.base φ) := by
  rw [poincare, Line.base_sub, Line.base_add, Line.base_pull, Line.base_pull,
      Line.base_pull, Hom.base_add]
  rfl

@[simp] theorem pic_theta_zero :
    (0 : Y ⟶ E.X A).pic (E.theta A).pic = 0 := by
  rw [← Line.pic_pull, pull_zero_theta, map_zero]

theorem pic_theta_add :
    (x + y).pic (E.theta A).pic =
      x.pic (E.theta A).pic + y.pic (E.theta A).pic + (E.poincare x y).pic := by
  rw [pic_poincare, add_sub_cancel]

@[simp] theorem pic_theta_neg :
    (-x).pic (E.theta A).pic = x.pic (E.theta A).pic := by
  have hn : -x = x ≫ (-1 : Rot E A).hom :=
    Hom.ext _ _ fun _ => (Rot.neg_one_hom_apply _).symm
  rw [hn, comp_pic, Rot.pic_theta]

end Curve

/-- The theorem of the cube, in bilinearity form. -/
class CubeLaw : Prop where
  pic_add_right (E : Curve) {A : Type} [CommRing A] [E.Smooth A]
    {Y : Space A} (x y z : Y ⟶ E.X A) :
    (E.poincare x (y + z)).pic = (E.poincare x y).pic + (E.poincare x z).pic

namespace RootI

open Curve

variable [aux.Smooth A] (i : RootI A) (x y : Y ⟶ aux.X A)

theorem pic_poincare_hom_hom :
    (aux.poincare (x ≫ i.hom) (y ≫ i.hom)).pic = (aux.poincare x y).pic := by
  rw [pic_poincare, ← i.additive.add_comp, comp_pic, comp_pic, comp_pic,
      i.pic_theta, pic_poincare]

theorem pic_poincare_adjoint :
    (aux.poincare (x ≫ i.hom) y).pic =
      (aux.poincare x (-(y ≫ i.hom))).pic := by
  rw [← i.pic_poincare_hom_hom x, i.additive.neg_comp, hom_comp_hom, neg_neg]

end RootI
end OAI.NumberTheory.BSD.RADCOM
