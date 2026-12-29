/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Gauss
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Width.Poincare
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.EC.Ell.Cube

/-! # Consequences of `CubeLaw` -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM

open CategoryTheory AG AG.Space

variable (E : Curve) {A B : Type} [CommRing A] [CommRing B] [E.Smooth A]
variable {Y Z : Space A}

namespace Curve

variable (x y z : Y ⟶ E.X A)

theorem pic_poincare_add_right :
    (E.poincare x (y + z)).pic = (E.poincare x y).pic + (E.poincare x z).pic :=
  CubeLaw.pic_add_right ..

theorem pic_poincare_add_left :
    (E.poincare (x + y) z).pic = (E.poincare x z).pic + (E.poincare y z).pic := by
  rw [poincare_comm, pic_poincare_add_right, poincare_comm, E.poincare_comm z y]

private def poincareRight : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun y => (E.poincare x y).pic) (E.pic_poincare_add_right x)

private def poincareLeft : (Y ⟶ E.X A) →+ Y.Pic :=
  .mk' (fun x => (E.poincare x y).pic) (fun x x' => E.pic_poincare_add_left x x' y)

theorem pic_poincare_neg_right :
    (E.poincare x (-y)).pic = -(E.poincare x y).pic :=
  map_neg (poincareRight E x) y

theorem pic_poincare_nsmul_right (n : ℕ) :
    (E.poincare x (n • y)).pic = n • (E.poincare x y).pic :=
  map_nsmul (poincareRight E x) n y

theorem pic_poincare_zsmul_right (n : ℤ) :
    (E.poincare x (n • y)).pic = n • (E.poincare x y).pic :=
  map_zsmul (poincareRight E x) n y

theorem pic_poincare_sum_right {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ E.X A)) :
    (E.poincare x (∑ i ∈ s, f i)).pic = ∑ i ∈ s, (E.poincare x (f i)).pic :=
  map_sum (poincareRight E x) f s

theorem pic_poincare_neg_left :
    (E.poincare (-x) y).pic = -(E.poincare x y).pic :=
  map_neg (poincareLeft E y) x

theorem pic_poincare_nsmul_left (n : ℕ) :
    (E.poincare (n • x) y).pic = n • (E.poincare x y).pic :=
  map_nsmul (poincareLeft E y) n x

theorem pic_poincare_zsmul_left (n : ℤ) :
    (E.poincare (n • x) y).pic = n • (E.poincare x y).pic :=
  map_zsmul (poincareLeft E y) n x

theorem pic_poincare_sum_left {ι : Type*} (s : Finset ι) (f : ι → (Y ⟶ E.X A)) :
    (E.poincare (∑ i ∈ s, f i) y).pic = ∑ i ∈ s, (E.poincare (f i) y).pic :=
  map_sum (poincareLeft E y) f s

theorem pic_poincare_sub_left :
    (E.poincare (x - y) z).pic = (E.poincare x z).pic - (E.poincare y z).pic :=
  map_sub (poincareLeft E z) x y

theorem pic_poincare_sub_right :
    (E.poincare x (y - z)).pic = (E.poincare x y).pic - (E.poincare x z).pic :=
  map_sub (poincareRight E x) y z

theorem pic_theta_sub :
    (x - y).pic (E.theta A).pic =
      x.pic (E.theta A).pic + y.pic (E.theta A).pic - (E.poincare x y).pic := by
  rw [sub_eq_add_neg, pic_theta_add, pic_theta_neg, pic_poincare_neg_right,
      sub_eq_add_neg]

theorem pic_poincare_self :
    (E.poincare x x).pic = 2 • x.pic (E.theta A).pic := by
  have h := E.pic_theta_sub x x
  rw [sub_self, pic_theta_zero, eq_comm, sub_eq_zero] at h
  rw [two_smul,h]

theorem parallelogram :
    (x + y).pic (E.theta A).pic + (x - y).pic (E.theta A).pic =
      2 • (x.pic (E.theta A).pic + y.pic (E.theta A).pic) := by
  rw [pic_theta_add, pic_theta_sub, add_assoc, add_sub_cancel, two_smul]

theorem pic_theta_nsmul (n : ℕ) :
    (n • x).pic (E.theta A).pic = (n ^ 2) • x.pic (E.theta A).pic := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul, pic_theta_add, ih, pic_poincare_nsmul_left,
        pic_poincare_self, ← mul_smul,
        show n.succ ^ 2 = n^2 + 1 + n * 2 by rw [Nat.succ_eq_add_one]; ring,
        add_smul, add_smul, one_smul]

theorem pic_theta_zsmul (n : ℤ) :
    (n • x).pic (E.theta A).pic = (n ^ 2) • x.pic (E.theta A).pic := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, ← Int.natCast_pow, natCast_zsmul,
        pic_theta_nsmul]
  | negSucc n =>
    rw [show Int.negSucc n = -(↑(n+1 : ℕ) : ℤ) from rfl, neg_smul, pic_theta_neg,
        neg_sq, natCast_zsmul, ← Int.natCast_pow, natCast_zsmul, pic_theta_nsmul]

variable (A)

theorem ready_theta_nsmul (n : ℕ) :
    ((n ^ 2) • E.theta A - (E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub]
  simp [← Line.pull_comp, pic_theta_nsmul]

theorem ready_theta_zsmul (n : ℤ) :
    ((n ^ 2) • E.theta A - (E.theta A).pull (n • 𝟙 _)).Ready 0 := by
  rw [Line.ready_sub]
  simp [← Line.pull_comp, pic_theta_zsmul]

end Curve

end OAI.NumberTheory.BSD.RADCOM
