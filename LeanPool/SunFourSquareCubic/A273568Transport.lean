/-
Copyright (c) 2026 RuochengYan20 and QSMX816. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: RuochengYan20, QSMX816
-/
module

public import LeanPool.SunFourSquareCubic.A273568Axis

/-! # Transport -/

@[expose] public section

/- Local algebra of the integral rotation graph. Here right v M is
   the vector obtained by applying the transpose of M to v. -/
namespace Sun273568.RotationStep

/-- The orthogonal at condition used in the transport argument. -/
def OrthogonalAt (M : Mat) (d : ℤ) : Prop :=
  ∀ u, right (act M u) M = scale (d ^ 2) u

theorem right_scale (a : ℤ) (u : Vec) (M : Mat) :
    right (scale a u) M = scale a (right u M) := by
  simp only [right,add,scale,Prod.mk.injEq]
  constructor
  · ring
  constructor <;> ring

theorem cancel_scale {d : ℤ} (hd : d ≠ 0) {u v : Vec}
    (h : scale d u = scale d v) : u = v := by
  simp only [scale,Prod.mk.injEq] at h
  exact Prod.ext (mul_left_cancel₀ hd h.1)
    (Prod.ext (mul_left_cancel₀ hd h.2.1) (mul_left_cancel₀ hd h.2.2))

/-- The reverse edge of an integral move is integral. -/
theorem reverse {M : Mat} {d : ℤ} {x y : Vec} (hd : d ≠ 0)
    (hM : OrthogonalAt M d) (e : act M x = scale d y) :
    right y M = scale d x := by
  have h := hM x
  rw [e,right_scale] at h
  apply cancel_scale hd
  rw [h]
  simp only [scale,sq,mul_assoc]

lemma dot_comm (u v : Vec) : dot u v = dot v u := by
  unfold dot
  ring

/-- The same identity transports a prescribed perpendicular line at
    any other modulus. -/
theorem transport {M : Mat} {d : ℤ} {x y : Vec} (hd : d ≠ 0)
    (hM : OrthogonalAt M d) (e : act M x = scale d y) (v : Vec) :
    dot y (act M v) = d * dot x v := by
  rw [← right_dot, reverse hd hM e, dot_scale]

theorem norm {M : Mat} {d : ℤ} {x y : Vec} (hd : d ≠ 0)
    (hM : OrthogonalAt M d) (e : act M x = scale d y) :
    dot y y = dot x x := by
  have h := transport hd hM e x
  rw [e,scale_dot] at h
  exact mul_left_cancel₀ hd h

theorem transport_line {M : Mat} {d q : ℤ} {x y v : Vec} (hd : d ≠ 0)
    (hM : OrthogonalAt M d) (e : act M x = scale d y) (hq : IsCoprime q d) :
    q ∣ dot y (act M v) ↔ q ∣ dot x v := by
  rw [transport hd hM e]
  exact ⟨fun h => hq.dvd_of_dvd_mul_left h,fun h => dvd_mul_of_dvd_right h d⟩

theorem right_divides {q : ℤ} {y : Vec} (M : Mat)
    (ha : q ∣ y.1) (hb : q ∣ y.2.1) (hc : q ∣ y.2.2) :
    q ∣ (right y M).1 ∧ q ∣ (right y M).2.1 ∧ q ∣ (right y M).2.2 := by
  have h (a b c : ℤ) : q ∣ y.1 * a + y.2.1 * b + y.2.2 * c :=
    dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hc _)
  exact ⟨h _ _ _, h _ _ _, h _ _ _⟩

/-- At a fixed split prime p the norm is prime to p. A common prime
    divisor of the successor would divide the starting vector. -/
theorem primitive {M : Mat} {p : ℕ} {x y : Vec} (hp : p.Prime)
    (hM : OrthogonalAt M p) (e : act M x = scale p y)
    (hn : ¬ (p : ℤ) ∣ dot x x) (h : Primitive x.1 x.2.1 x.2.2) :
    Primitive y.1 y.2.1 y.2.2 := by
  have hd : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro q hq ha hb hc
  by_cases eq : q = p
  · subst q
    apply hn
    rw [← norm hd hM e]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _))
      (dvd_mul_of_dvd_left hc _)
  have ht := right_divides M ha hb hc
  rw [reverse hd hM e] at ht
  have hnq : ¬ (q : ℤ) ∣ (p : ℤ) := by
    intro hqp
    exact eq ((hp.eq_one_or_self_of_dvd q (Int.natCast_dvd_natCast.mp hqp)).resolve_left hq.ne_one)
  have pull (v : ℤ) (hv : (q : ℤ) ∣ (p : ℤ) * v) : (q : ℤ) ∣ v :=
    ((Nat.prime_iff_prime_int.mp hq).dvd_mul.mp hv).resolve_left hnq
  exact h q hq (pull _ ht.1) (pull _ ht.2.1) (pull _ ht.2.2)

end Sun273568.RotationStep
