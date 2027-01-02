/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Transport

/-!
# Reflection symmetry of the sine quotient
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev.Spectrum
open Finset Filter Topology unitInterval Real

variable {A B S H V : ℝ → ℝ} {D : ℤ}

lemma reduce (a : Loop A) (b : Loop B) (s : Loop S) (h : Loop H) (v : Loop V)
    (ma : ∀ x, A (2 * π - x) = A x) (mb : ∀ x, B (2 * π - x) = B x)
    (sign : ∀ t, A t * S t = 0 → 0 < V t * (B t * S t + A t * H t))
    (nz : ∀ t, S t = 0 → H t ≠ 0) :
    Winds (w (fun t => A t * S t) V) D ↔ Winds (w S H) D := by
  have nd (x : ℝ) (hx : A x = 0) : B x ≠ 0 := by
    intro hy
    have := sign x (by rw [hx, zero_mul])
    simp [hx, hy] at this
  have hm := mirror_zero a b ma mb nd
  have step (x : ℝ) (hx : B x * S x + A x * H x = 0) :
      0 < A x * S x * (A x * S x - B x * H x) := by
    have hh : A x * S x ≠ 0 := by
      intro h0; have := sign x h0;simp [hx] at this
    have Eq : A x * S x * (A x * S x - B x * H x) = (A x * S x) ^ 2 + (B x * S x) ^ 2 := by
      linear_combination -B x * S x * hx
    rw [Eq];positivity
  rw [replaceY (a.mul s) v ((b.mul s).add (a.mul h)) sign,
    replaceX ((b.mul s).add (a.mul h)) (a.mul s) ((a.mul s).sub (b.mul h)) step]
  have E :
      w (fun x => A x * S x - B x * H x) (fun x => B x * S x + A x * H x) =
        fun t => w A B t * w S H t := by
    funext t
    apply Complex.ext <;> simp [w, add_comm]
  rw [E]
  have C : Continuous (w S H) := joined_cont (s.1.comp (by fun_prop)) (h.1.comp (by fun_prop))
  have L : w S H 1 = w S H 0 := by simp [w, s.2, h.2]
  have N : ∀ t, w S H t ≠ 0 :=
    fun t e => nz _ (congrArg Complex.re e) (congrArg Complex.im e)
  let γ : Boundary := ⟨⟨w S H, C⟩, L, N⟩
  have w0 : Winds (w S H) γ.degree := Winds.of_boundary γ
  have prod : Winds (fun t => w A B t * w S H t) γ.degree := by simpa using hm.mul w0
  let δ : Boundary := ⟨⟨fun t => w A B t * w S H t,
    (show Continuous (w A B) from joined_cont (a.1.comp (by fun_prop))
       (b.1.comp (by fun_prop))).mul C⟩, by
         change w A B 1 * w S H 1 = w A B 0 * w S H 0
         simp [w, a.2, b.2, s.2, h.2], prod.1⟩
  constructor
  · intro h
    rw [← h.eq_degree δ, prod.eq_degree δ]
    exact w0
  intro t;simpa using hm.mul t

/-- Continuous sine quotient, including the removable zeros of the denominator. -/
def ratio : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, x => ratio k x * cos x + cos (k * x)

theorem ratio_cont (k : ℕ) : Continuous (ratio k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (ih.mul continuous_cos).add (continuous_cos.comp (continuous_const.mul continuous_id))

theorem ratio_eq (k : ℕ) (x : ℝ) : ratio k x * sin x = sin (k * x) := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    rw [ratio, Nat.cast_succ, add_mul (k : ℝ) 1 x, one_mul, sin_add, add_mul, mul_right_comm, ih]

theorem ratio_special (k : ℕ) {x : ℝ} (h : sin x = 0) :
    ratio k x * cos x = k * cos (k * x) := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    rw [ratio, ih, Nat.cast_succ, add_mul (k : ℝ) 1 x, one_mul, cos_add, h]
    ring

theorem ratio_mirror (k d : ℕ) (x : ℝ) :
    ratio k (d * (2 * π) - x) = ratio k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ratio, ih, cos_nat_mul_two_pi_sub, show (k : ℝ) * (d * (2 * π) - x) =
      (↑(k * d) : ℝ) * (2 * π) - k * x by push_cast; ring, cos_nat_mul_two_pi_sub, ratio]

lemma sn_loop (k : ℕ) : Loop (sn k) :=
  ⟨by unfold sn;fun_prop, by simpa [sn] using Real.sin_add_nat_mul_two_pi 0 k⟩
lemma rot_loop (p : ℕ) (u : ℝ) : Loop (rot p u) :=
  ⟨by unfold rot;fun_prop, by simp [rot, cos_nat_mul_two_pi_sub]⟩
lemma sn_mirror (k : ℕ) (x : ℝ) : sn k (2 * π - x) = -sn k x := by
  rw [sn, mul_sub, sin_nat_mul_two_pi_sub];rfl

/-- An odd sign pattern away from a subgroup can be discarded. -/
theorem reflect {k d : ℕ} (hk : k > 0) (hd : d ∣ k) (v : Loop V) (h : Loop H)
    (out : ∀ x, sn k x = 0 → sn d x ≠ 0 → V x * V (2 * π - x) < 0)
    (inc : ∀ x, sn d x = 0 → 0 < V x * (cos (k * x) * cos (d * x) * H x)) :
    Winds (w (sn k) V) D ↔ Winds (w (sn d) H) D := by
  obtain ⟨a, ha⟩ := hd
  have ap : 0 < a := Nat.pos_of_ne_zero (by intro h;rw [ha, h, mul_zero] at hk;omega)
  let A (t : ℝ) := ratio a (d * t)
  let B (t : ℝ) := sn d t * (V t - V (2 * π - t))
  have eg (t : ℝ) : (a : ℝ) * (d * t) = k * t := by rw [ha];push_cast;ring
  have eq (t) : A t * sn d t = sn k t := by rw [sn, sn, ←eg t];exact ratio_eq _ _
  have ea : sn k = fun t => A t * sn d t := funext fun t => (eq t).symm
  have ma (x) : A (2 * π - x) = A x := by unfold A;rw [mul_sub, ratio_mirror]
  have mb (x) : B (2 * π - x) = B x := by unfold B;rw [sn_mirror, sub_sub_cancel];ring
  have aL : Loop A := ⟨(ratio_cont a).comp (by fun_prop), by simpa using ma 0⟩
  have bL : Loop B :=
    ⟨(sn_loop d).1.mul (v.1.sub (v.1.comp (by fun_prop))), by simpa using mb 0⟩
  rw [ea]
  apply reduce aL bL (sn_loop d) h v ma mb
  · intro t ht
    by_cases hs : sn d t = 0
    · have R : A t * cos (d * t) = a * cos (k * t) := by rw [←eg];exact ratio_special a hs
      have hc : cos (d * t) ^ 2 = 1 := by unfold sn at hs;simpa [hs] using sin_sq_add_cos_sq (d * t)
      have R' : A t = a * (cos (k * t) * cos (d * t)) := by
        linear_combination cos (d * t) * R - A t * hc
      rw [hs, mul_zero, zero_add, R', mul_assoc, mul_left_comm (V t)]
      exact mul_pos (by positivity) (inc t hs)
    have ht' := (mul_eq_zero.mp ht).resolve_right hs
    have hp := out t ((eq t).symm.trans ht) hs
    rw [ht', zero_mul, add_zero]
    have hh : 0 < V t * (V t - V (2 * π - t)) := by nlinarith [sq_nonneg (V t)]
    convert mul_pos (sq_pos_of_ne_zero hs) hh using 1
    unfold B; ring
  intro t ht hz
  have hi := inc t ht;simp [hz] at hi

end ForgetDB.Harmonics.Signed.Gichev.Spectrum
