/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Arcs.PoleDegree

/-!
# Loops attaining the gcd winding bound
-/

@[expose] public section

noncomputable section
namespace ForgetDB.Harmonics.Signed.Gichev
open Finset Filter Topology unitInterval Real

/-- Continuous sine quotient, including the removable zeros of the denominator. -/
private def ratio : ℕ → ℝ → ℝ
  | 0, _ => 0
  | k + 1, x => ratio k x * cos x + cos (k * x)

private theorem ratio_cont (k : ℕ) : Continuous (ratio k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (ih.mul continuous_cos).add (continuous_cos.comp (continuous_const.mul continuous_id))

private theorem ratio_eq (k : ℕ) (x : ℝ) : ratio k x * sin x = sin (k * x) := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    rw [ratio, Nat.cast_succ, add_mul (k : ℝ) 1 x, one_mul, sin_add, add_mul, mul_right_comm, ih]

private theorem ratio_special (k : ℕ) {x : ℝ} (h : sin x = 0) :
    ratio k x * cos x = k * cos (k * x) := by
  induction k with
  | zero => simp [ratio]
  | succ k ih =>
    rw [ratio, ih, Nat.cast_succ, add_mul (k : ℝ) 1 x, one_mul, cos_add, h]
    ring

private theorem ratio_mirror (k d : ℕ) (x : ℝ) :
    ratio k (d * (2 * π) - x) = ratio k x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [ratio, ih, cos_nat_mul_two_pi_sub, show (k : ℝ) * (d * (2 * π) - x) =
      (↑(k * d) : ℝ) * (2 * π) - k * x by push_cast; ring, cos_nat_mul_two_pi_sub, ratio]

private def vec (a b : ℕ) (x : ℝ) : ℂ := ⟨ratio a x, ratio b x⟩

private theorem vec_cont (a b : ℕ) : Continuous (vec a b) :=
  joined_cont (ratio_cont a) (ratio_cont b)

private theorem sin_common {a b : ℕ} (h : Nat.Coprime a b) {x : ℝ}
    (hu : sin (a * x) = 0) (hv : sin (b * x) = 0) : sin x = 0 := by
  obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp hu
  obtain ⟨i, hi⟩ := Real.sin_eq_zero_iff.mp hv
  have he := Nat.gcd_eq_gcd_ab a b
  rw [h.gcd_eq_one] at he
  have hr : (1 : ℝ) = a * (a.gcdA b : ℝ) + b * (a.gcdB b : ℝ) := by exact_mod_cast he
  apply Real.sin_eq_zero_iff.mpr
  refine ⟨j * a.gcdA b + i * a.gcdB b, ?_⟩
  push_cast
  linear_combination -x * hr + (a.gcdA b : ℝ) * hj + (a.gcdB b : ℝ) * hi

private theorem vec_ne {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b) (x : ℝ) :
    vec a b x ≠ 0 := by
  intro he
  have h₁ : ratio a x = 0 := congrArg Complex.re he
  have h₂ : ratio b x = 0 := congrArg Complex.im he
  have hu : sin (a * x) = 0 := by rw [← ratio_eq, h₁, zero_mul]
  have hv : sin (b * x) = 0 := by rw [← ratio_eq, h₂, zero_mul]
  have he' := ratio_special a (sin_common hc hu hv)
  rw [h₁, zero_mul] at he'
  have := Real.sin_sq_add_cos_sq (a * x)
  simp [hu, (mul_eq_zero.mp he'.symm).resolve_left (by positivity)] at this

private theorem vec_winds {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b) (d : ℕ) :
    Winds (fun t : I => vec a b (d * (2 * π * t))) 0 := by
  let L (s t : I) := vec a b (d * π + (s : ℝ) * (d * (2 * π * t) - d * π))
  have hcont : Continuous (Function.uncurry L) := (vec_cont a b).comp
    (show Continuous (fun w : I × I => (d : ℝ) * π + (w.1 : ℝ) * (d * (2 * π * w.2) - d * π))
      by fun_prop)
  have he (s : I) : L s 1 = L s 0 := by
    unfold L vec
    rw [show (d : ℝ) * π + s * (d * (2 * π * ↑(1 : I)) - d * π) =
      d * (2 * π) - (d * π + s * (d * (2 * π * ↑(0 : I)) - d * π)) by simp; ring,
        ratio_mirror, ratio_mirror]
  have h0 : L 0 = fun _ => vec a b (d * π) := by funext t; simp [L]
  have h1 : L 1 = fun t : I => vec a b (d * (2 * π * t)) := by funext t; simp [L]
  rw [← h1, ← winds_homotopy L hcont he (fun _ _ => vec_ne ha hc _), h0]
  exact Winds.const (vec_ne ha hc _)

private def model (a b m : ℕ) (e : ℝ) (u : I) (x : ℝ) : ℂ :=
  let v := vec a b x
  let y := cos (((2 : ℝ) * m + 1) * (a * x))
  v * (⟨sin x, (1 - (u : ℝ)) * e * cos x⟩ : ℂ) + ⟨0, (u : ℝ) * e * y⟩

private theorem model_cont (a b m : ℕ) :
    Continuous (fun w : ℝ × (I × ℝ) => model a b m w.1 w.2.1 w.2.2) := by
  unfold model
  exact (((vec_cont _ _).comp (continuous_snd.comp continuous_snd)).mul
    (joined_cont (by fun_prop) (by fun_prop))).add (joined_cont continuous_const (by fun_prop))

private theorem model_clear {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b) (m : ℕ)
    (u : I) {x : ℝ} (hx : sin x = 0) : 0 < cos x * cross (vec a b x) (model a b m 1 u x) := by
  have he : sin (a * x) = 0 := by rw [← ratio_eq, hx, mul_zero]
  have hc' : cos (a * x) ^ 2 = 1 := by simpa [he] using sin_sq_add_cos_sq (a * x)
  have he' : cos (((2 : ℝ) * m + 1) * (a * x)) = cos (a * x) := by
    obtain ⟨j, hj⟩ := Real.sin_eq_zero_iff.mp he
    rw [← hj, show ((2 : ℝ) * m + 1) * (j * π) = j * π + (↑((m : ℤ) * j) : ℝ) * (2 * π)
        by push_cast; ring,
      cos_add_int_mul_two_pi]
  have hv := dot_self (vec_ne ha hc x)
  have ht : cos x * cross (vec a b x) (model a b m 1 u x) =
      (1 - (u : ℝ)) * dot (vec a b x) (vec a b x) + u * (a : ℝ) := by
    have hh : cos x * ratio a x * cos (a * x) = a := by
      rw [mul_comm (cos x), ratio_special a hx, mul_assoc, ← sq, hc', mul_one]
    have hcc : cos x ^ 2 = 1 := by simpa [hx] using sin_sq_add_cos_sq x
    simp only [model, vec, cross, dot, Complex.mul_re, Complex.mul_im,
      Complex.add_re, Complex.add_im, he']
    linear_combination (u : ℝ) * hh + (1 - (u : ℝ)) * (ratio a x ^ 2 + ratio b x ^ 2) * hcc
  rw [ht]
  rcases u.property.1.eq_or_lt with h|h
  · rw [← h]; simpa
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr u.property.2) hv.le)
      (mul_pos h (by positivity))

private theorem model_stable {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b) (m d : ℕ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), ∀ u t : I, model a b m e u (d * (2 * π * t)) ≠ 0 := by
  let X (w : I × I) := (d : ℝ) * (2 * π * w.2)
  let Z (e : ℝ) (w : I × I) := model a b m e w.1 (X w)
  have cX : Continuous X := by unfold X; fun_prop
  have cZ : Continuous (Function.uncurry Z) := by
    have hu : Continuous (fun w : ℝ × (I × I) => (w.1, w.2.1, X w.2)) := by fun_prop
    have hh := (model_cont a b m).comp hu
    exact hh
  let B (w : I × I) := cos (X w) * cross (vec a b (X w)) (Z 1 w)
  have cB : Continuous B := by
    have h1 := (vec_cont a b).comp cX
    have h2 : Continuous (Z 1) := by
      have hh := cZ.comp (show Continuous (fun w : I × I => ((1 : ℝ), w)) by fun_prop)
      exact hh
    exact (continuous_cos.comp cX).mul ((h1.re.mul h2.im).sub (h1.im.mul h2.re))
  have hs : ∀ᶠ e in 𝓝 (0 : ℝ), ∀ w ∈ Set.univ, 0 < e → Z e w ≠ 0 := by
    apply uniform_compact isCompact_univ
    intro w _
    by_cases h : sin (X w) = 0
    · have hB : 0 < B w := model_clear ha hc m w.1 h
      filter_upwards [((cB.comp (continuous_snd (X := ℝ))).continuousAt
        (x := (0, w))).eventually (eventually_gt_nhds hB)] with y hy
      intro hp he
      have hh : cos (X y.2) * cross (vec a b (X y.2)) (Z y.1 y.2) = y.1 * B y.2 := by
        simp only [B, Z, cross, model, Complex.mul_re, Complex.mul_im,
          Complex.add_re, Complex.add_im]
        ring
      have ht : 0 < y.1 * B y.2 := mul_pos hp hy
      rw [← hh, he] at ht
      simp [cross] at ht
    · have he : Function.uncurry Z (0, w) ≠ 0 := by
        have hn : (⟨sin (X w), 0⟩ : ℂ) ≠ 0 := fun h' => h (congrArg Complex.re h')
        have hz : (⟨0, 0⟩ : ℂ) = 0 := rfl
        simpa [Function.uncurry, Z, model, hz] using mul_ne_zero (vec_ne ha hc (X w)) hn
      exact (cZ.continuousAt.eventually_ne he).mono fun _ hu _ => hu
  filter_upwards [hs.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with e h he
  exact fun u t => h (u, t) trivial he

private theorem full_turn_sin (d : ℕ) : sin (d * (2 * π)) = 0 := by
  simpa using sin_add_nat_mul_two_pi 0 d

private def oval (d : ℕ) (e : ℝ) (t : I) : ℂ :=
  ⟨sin (d * (2 * π * t)), e * cos (d * (2 * π * t))⟩

private theorem oval_winds (d : ℕ) {e : ℝ} (he : 0 < e) :
    Winds (oval d e) (-(d : ℤ)) := by
  let A (t : I) := π / 2 - d * (2 * π * t)
  have heq (t) : oval d 1 t = Complex.exp ((A t : ℂ) * Complex.I) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]
    apply Complex.ext <;> simp only [oval, A, cos_pi_div_two_sub, sin_pi_div_two_sub,
      Complex.add_re, Complex.add_im,
      Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
        neg_zero, add_zero, zero_add, one_mul]
  have h1 : Winds (oval d 1) (-(d : ℤ)) := by
    refine ⟨fun t => (heq t).trans_ne (Complex.exp_ne_zero _), A, by unfold A; fun_prop,
      by simp [A], fun t => ?_⟩
    rw [heq, Complex.arg_exp_mul_I, Angle.coe_toIocMod]
  have hcont (x) : Continuous (oval d x) := joined_cont (by fun_prop) (by fun_prop)
  have hloop (x) : oval d x 1 = oval d x 0 := by
    simp [oval, full_turn_sin, cos_nat_mul_two_pi]
  apply h1.close (hcont 1) (hcont e) (hloop 1) (hloop e)
  intro t
  let x := d * (2 * π * (t : ℝ))
  change 0 < sin x * sin x + e * cos x * (1 * cos x)
  rw [one_mul, mul_assoc, ← sq, ← sq]
  by_cases h : sin x = 0
  · have hh : cos x ^ 2 = 1 := by simpa [h] using sin_sq_add_cos_sq x
    simpa [h, hh] using he
  · exact add_pos_of_pos_of_nonneg (by positivity) (by positivity)

private theorem model_closed (a b m d : ℕ) (e : ℝ) (u : I) :
    model a b m e u (d * (2 * π * ↑(1 : I))) = model a b m e u (d * (2 * π * ↑(0 : I))) := by
  have hh (k : ℕ) : ratio k (d * (2 * π)) = ratio k 0 := by
    simpa using ratio_mirror k d 0
  have hc : cos ((2 * (m : ℝ) + 1) * (a * (d * (2 * π)))) = 1 := by
    convert cos_nat_mul_two_pi ((2 * m + 1) * a * d) using 2
    push_cast; ring
  simp [model, vec, hh, full_turn_sin, cos_nat_mul_two_pi, hc]

private theorem model_winds {a b : ℕ} (ha : 0 < a) (hc : Nat.Coprime a b) (m d : ℕ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Winds (fun t : I => model a b m e 1 (d * (2 * π * t))) (-(d : ℤ)) := by
  filter_upwards [model_stable ha hc m d, self_mem_nhdsWithin] with e h he
  let L (u t : I) := model a b m e u (d * (2 * π * t))
  have hcont : Continuous (Function.uncurry L) := by
    have hu : Continuous (fun w : I × I => (e, w.1, (d : ℝ) * (2 * π * w.2))) := by fun_prop
    have hh := (model_cont a b m).comp hu
    exact hh
  have hw := (vec_winds ha hc d).mul (oval_winds d he)
  rw [zero_add] at hw
  refine (winds_homotopy L hcont (model_closed a b m d e) h).mp ?_
  have h0 : L 0 = (fun t : I => vec a b (d * (2 * π * t)) * oval d e t) := by
    funext t
    apply Complex.ext <;> simp [L, model, oval]
  rwa [h0]

/-- Every pair of orders attains the upper bound. An odd multiple of the
first frequency breaks all common directions with compatible signs. -/
theorem sharp_loop (k l m : ℕ) (hk : 0 < k) (_hl : 0 < l) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ), Winds (fun t : I =>
      (⟨sin (k * (2 * π * t)), sin (l * (2 * π * t)) +
        e * cos (↑((2 * m + 1) * k) * (2 * π * t))⟩ : ℂ))
        (-(Nat.gcd k l : ℤ)) := by
  let d := Nat.gcd k l
  let a := k / d
  let b := l / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left l hk
  have hk' : a * d = k := Nat.div_mul_cancel (Nat.gcd_dvd_left k l)
  have hl' : b * d = l := Nat.div_mul_cancel (Nat.gcd_dvd_right k l)
  have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at hk'; omega)
  have hc : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  filter_upwards [model_winds ha hc m d] with e hw
  have ha' (x : ℝ) : (a : ℝ) * (d * x) = k * x := by rw [← mul_assoc, ← Nat.cast_mul, hk']
  have hb' (x : ℝ) : (b : ℝ) * (d * x) = l * x := by rw [← mul_assoc, ← Nat.cast_mul, hl']
  have he : (fun t : I => model a b m e 1 (d * (2 * π * t))) = (fun t : I =>
      (⟨sin (k * (2 * π * t)), sin (l * (2 * π * t)) +
        e * cos (↑((2 * m + 1) * k) * (2 * π * t))⟩ : ℂ)) := by
    funext t
    apply Complex.ext <;> simp [model, vec, ratio_eq, ha', hb', mul_assoc]
  rwa [he] at hw

end ForgetDB.Harmonics.Signed.Gichev
end
