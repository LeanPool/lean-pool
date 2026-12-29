/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.36.0 and Mathlib port.

module

public import LeanPool.EllipticCurveModularity.RankCircuits.XL.EC.Tide
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # The five-torsion of an elliptic curve and its rotations -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Star

variable {R : Type*} [CommRing R]

/-- The product `a*b*(b^10 - 11*a^5*b^5 - a^10)`. -/
def D (a b : R) := a*b*((b^5)^2-11*a^5*b^5-(a^5)^2)

/-- The binary quartic form `x^4 - 228x^3y + 494x^2y^2 + 228xy^3 + y^4`. -/
def hForm (x y : R) := x^4-228*x^3*y+494*x^2*y^2+228*x*y^3+y^4
/-- The binary sextic form `x^6 + 522x^5y - 10005x^4y^2 - 10005x^2y^4 - 522xy^5 + y^6`. -/
def gForm (x y : R) := x^6+522*x^5*y-10005*x^4*y^2-10005*x^2*y^4-522*x*y^5+y^6

/-- The quartic form `hForm` evaluated at `a^5` and `b^5`. -/
def H (a b : R) := hForm (a^5) (b^5)
/-- The sextic form `gForm` evaluated at `a^5` and `b^5`. -/
def G (a b : R) := gForm (a^5) (b^5)

lemma syzygy (a b : R) : (H a b)^3-(G a b)^2 = 1728*(D a b)^5 := by
  unfold H G D hForm gForm
  kron_eq

lemma D_scale (t a b : R) : D (t*a) (t*b) = t^12 * D a b := by unfold D; kron_eq

lemma H_scale (t a b : R) : H (t*a) (t*b) = t^20 * H a b := by
  unfold H hForm; kron_eq

lemma G_scale (t a b : R) : G (t*a) (t*b) = t^30 * G a b := by
  unfold G gForm; kron_eq

section
variable {S M : Type*} [CommRing S] [FunLike M R S] [RingHomClass M R S]
  (f : M) (a b : R)

lemma map_D : f (D a b) = D (f a) (f b) := by simp [D,map_ofNat]
lemma map_H : f (H a b) = H (f a) (f b) := by simp [H,hForm,map_ofNat]
lemma map_G : f (G a b) = G (f a) (f b) := by simp [G,gForm,map_ofNat]

end

open Reef

variable {F : Type*} [Field F] [CharZero F]

lemma no_base {a b : F} (d : D a b = 0) (h : H a b = 0) : a = 0 ∧ b = 0 := by
  have e : a^5*b^5*((b^5)^2-11*a^5*b^5-(a^5)^2) = 0 := by
    unfold D at d
    linear_combination a^4*b^4*d
  suffices a^5 = 0 ∧ b^5 = 0 by simpa using this
  unfold H hForm at h
  generalize a^5 = x, b^5 = y at *
  constructor <;> kron_ideal [e,h]

open Polynomial in
lemma cover [IsAlgClosed F] (j : F) :
    ∃ x : F, D x 1 ≠ 0 ∧ (H x 1)^3 = j*(D x 1)^5 := by
  let p : F[X] := (H X 1)^3 - C j * (D X 1)^5
  have m (x : F) : aeval x p = (H x 1)^3-j*(D x 1)^5 := by
    unfold p
    rw [map_sub,map_pow,map_H,map_mul,map_pow,map_D]
    simp
  have n : p.degree ≠ 0 := by
    intro k
    have e (x : F) : (H x 1)^3-j*(D x 1)^5 = p.coeff 0 :=
      (m x).symm.trans ((congrArg _ (eq_C_of_degree_le_zero k.le)).trans (by simp))
    have v := e 0
    have w := e 1
    have z := e 2
    unfold H hForm D at v w z
    kron_ideal [v,w,z]
  obtain ⟨x,h⟩ := IsAlgClosed.exists_aeval_eq_zero F p n
  rw [m,sub_eq_zero] at h
  refine ⟨x,fun d => one_ne_zero (no_base d ?_).2,h⟩
  simpa [d] using h

omit [CharZero F] in
private lemma fit [IsAlgClosed F] (u v h g : F)
    (ne : h ^ 3 - g ^ 2 ≠ 0) (e : h ^ 3 * v ^ 2 = u ^ 3 * g ^ 2) :
    ∃ s : F, s^2*h = u ∧ s^3*g = v := by
  by_cases a : h = 0
  · have b : g ≠ 0 := by kron_ideal [ne,a]
    obtain ⟨s,k⟩ := IsAlgClosed.exists_pow_nat_eq (n := 3) (v/g) (by decide)
    exact ⟨s,by kron_ideal [a,b,e],(eq_div_iff b).mp k⟩
  obtain ⟨s,k⟩ := IsAlgClosed.exists_pow_nat_eq (n := 2) (u/h) (by decide)
  rw [eq_div_iff a] at k
  have r : s^3*g = v ∨ (-s)^3*g = v := by kron_ideal [k,e,a]
  rcases r with r|r
  · exact ⟨_,k,r⟩
  · exact ⟨-s,by rwa [neg_sq],r⟩

/-- Coordinates of an actual short curve. -/
structure Pose (E : WeierstrassCurve F) (a b : F) : Prop where
  h : H a b = -48 * E.a₄
  g : G a b = 864 * E.a₆

variable {E : WeierstrassCurve F} [E.IsShortNF]

variable {a b : F}

lemma Pose.disc (p : Pose E a b) : E.Δ = (D a b)^5 := by
  rw [E.Δ_of_isShortNF]
  kron_ideal [syzygy a b,p.h,p.g]

lemma Pose.ell (p : Pose E a b) (n : D a b ≠ 0) : E.IsElliptic :=
  ⟨isUnit_iff_ne_zero.mpr (p.disc.trans_ne (pow_ne_zero _ n))⟩

variable [E.IsElliptic]

lemma Pose.d (p : Pose E a b) : D a b ≠ 0 := by
  intro h
  exact edisc E (by rw [p.disc,h]; norm_num)

lemma Pose.j (p : Pose E a b) : E.j * (D a b)^5 = (H a b)^3 := by
  rw [← p.disc,jmul,p.h,E.c₄_of_isShortNF]

lemma pose [IsAlgClosed F] (E : WeierstrassCurve F) [E.IsShortNF] [E.IsElliptic] :
    ∃ a b, Pose E a b := by
  obtain ⟨x,n,y⟩ := cover E.j
  have sy := syzygy x 1
  obtain ⟨s,h,g⟩ := fit (-48 * E.a₄) (864 * E.a₆) (H x 1) (G x 1)
    (by rw [sy]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ n))
    (by kron_ideal [short_j E,sy,y])
  obtain ⟨t,rfl⟩ := IsAlgClosed.exists_pow_nat_eq (n := 10) s (by decide)
  rw [← pow_mul] at h g
  exact ⟨t*x,t*1,(H_scale ..).trans h,(G_scale ..).trans g⟩

/-! A 5-torsion point and its rotations. -/

/-- An explicit degree-ten binary form in `a` and `b`, used in the formula for `slotY`. -/
def hop (a b : R) :=
  a^9*b-a^8*b^2+2*a^7*b^3-3*a^6*b^4+5*a^5*b^5+3*a^4*b^6+2*a^3*b^7+a^2*b^8+a*b^9

lemma hop_mul (a b : R) : hop a b * (b^2-a*b-a^2) = D a b := by
  unfold hop D; kron_eq

/-- An explicit degree-ten binary form in `a` and `b` with leading terms `a^10` and `b^10`. -/
def slot (a b : R) :=
  a^10-12*a^9*b+24*a^8*b^2-36*a^7*b^3+60*a^6*b^4-30*a^5*b^5+24*a^4*b^6+12*a^3*b^7+12*a^2*b^8+b^10

/-- The product of `hop a b` with `a^5 - 3a^4b + 4a^3b^2 - 2a^2b^3 + ab^4`. -/
def slotY (a b : R) :=
  hop a b * (a^5-3*a^4*b+4*a^3*b^2-2*a^2*b^3+a*b^4)

lemma jump_y (a b : F) :
    (slotY a b / 2)^2 = (slot a b / 12)^3+
      (H a b / -48)*(slot a b / 12)+(G a b / 864) := by
  field_simp
  unfold slotY hop slot H hForm G gForm
  kron_eq

lemma jump_x (a b : F) :
    Twice (H a b / -48) (G a b / 864) (slot a b / 12) (slot a b / 12 + hop a b) ∧
    Twice (H a b / -48) (G a b / 864) (slot a b / 12 + hop a b) (slot a b / 12) := by
  constructor <;>
    unfold Twice <;>
    field_simp <;>
    unfold hop slot H hForm G gForm <;>
    kron_eq

/-- The difference of the `x`-coordinates of `2 • P` and `P`. -/
def dex (P : Pt E) := (2 • P).x-P.x

lemma Pose.jump (p : Pose E a b) :
    ∃ P : Pt E, P ≠ 0 ∧ 5 • P = 0 ∧ dex P = hop a b := by
  have n : hop a b ≠ 0 := left_ne_zero_of_mul ((hop_mul a b).trans_ne p.d)
  have ah : H a b / -48 = E.a₄ := by rw [p.h]; field_simp
  have bg : G a b / 864 = E.a₆ := by rw [p.g]; field_simp
  have t := jump_x a b
  have y := jump_y a b
  rw [ah,bg] at t y
  let P := Pt.mk E (slot a b / 12) (slotY a b / 2) (by simpa)
  have ne : P ≠ 0 := Pt.mk_ne _ _ _ _
  change Twice _ _ P.x (P.x + hop a b) ∧ Twice _ _ (P.x+hop a b) P.x at t
  exact ⟨P,ne,five_of_turn ne (by simpa) t.1 t.2,by
    rw [dex,(of_twice ne t.1).2]; abel⟩

omit [CharZero F] [E.IsShortNF] [E.IsElliptic] in
lemma Pose.spin (p : Pose E a b) {z : F} (r : z ^ 5 = 1) :
    Pose E (a*z) b :=
  ⟨(by simpa [H,mul_pow,r] using p.h), (by simpa [G,mul_pow,r] using p.g)⟩

lemma Pose.rotor (p : Pose E a b) {z : F} (r : z ^ 5 = 1) :
    ∃ P : Pt E, P ≠ 0 ∧ 5 • P = 0 ∧
      dex P * (b^2-a*b*z-a^2*z^2) = D a b * z := by
  obtain ⟨P,n,t,x⟩ := (p.spin r).jump
  refine ⟨P,n,t,?_⟩
  rw [x,← mul_pow, mul_right_comm a b,hop_mul]
  unfold D
  rw [mul_pow,r,mul_one]
  ring

lemma Pose.a_ne (p : Pose E a b) : a ≠ 0 := fun e => p.d (by simp [e,D])
lemma Pose.b_ne (p : Pose E a b) : b ≠ 0 := fun e => p.d (by simp [e,D])

end Star
end OAI.NumberTheory.RankCircuits.XL.EC
