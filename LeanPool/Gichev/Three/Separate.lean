/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Three.Jets

/-!
# Separation of perturbed roots near a common latitude
-/

@[expose] public section

noncomputable section
namespace SplitRoots
open Polynomial ForgetDB.Harmonics.Angular Filter Topology

variable {n m : ℕ} {r : ℝ}

/-- The determinant of the second-order corrections and the two first derivatives at `r`. -/
def gap (n m : ℕ) (r e t R x : ℝ) :=
  let u := rescale (L n) r e t R x
  corr (L n) r e t R x u * (L m).derivative.eval r -
  corr (L m) r e t R 0 u * (L n).derivative.eval r

lemma gap_ne (hnm : n ≠ m) (hr : r ≠ 0) (hn : (L n).eval r = 0)
    (hm : (L m).eval r = 0) (R x : ℝ) : gap n m r 0 r R x ≠ 0 := by
  have U : rescale (L n) r 0 r R x = -R * a r := by
    rw [rescale, sec_at, div_eq_iff (simple hn), twist, j2 hn]
    ring
  have E : spec n - spec m ≠ 0 := sub_ne_zero.mpr (fun h => hnm (eigen_injective 0 h))
  unfold gap
  rw [U]
  dsimp only
  rw [at_limit hn, at_limit hm]
  convert mul_ne_zero (mul_ne_zero (mul_ne_zero hr E) (simple hn)) (simple hm) using 1
  linear_combination (L n).derivative.eval r * (L m).derivative.eval r *
    split_gap (interior hn) R (spec n) (spec m)

lemma gap_zero (hn : (L n).eval r = 0) (hm : (L m).eval r = 0)
    {e t R x : ℝ} (he : e ≠ 0) (hD : (sec (L n) r).eval t ≠ 0)
    (h : deform (L n) e t R x = 0) (f : deform (L m) e t R 0 = 0) :
    gap n m r e t R x = 0 := by
  let u := rescale (L n) r e t R x
  have hu : t - r = e * u := by
    unfold u rescale
    rw [←mul_div_assoc, eq_div_iff hD]
    rw [deform, diff (L n) r t, hn] at h
    linear_combination h
  rw [exact_expansion hn e t R x u hu] at h
  rw [exact_expansion hm e t R 0 u hu] at f
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  change e ^ 2 * (corr (L n) r e t R x u * _ - corr (L m) r e t R 0 u * _) = _
  linear_combination (L m).derivative.eval r * h - (L n).derivative.eval r * f

/-- The factor left after removing the height from the perturbed odd mode with `x = 0`. -/
def slope (p : ℝ[X]) (e t R : ℝ) :=
  (sec p 0).eval t + e * (R * (sec p.derivative.derivative 0).eval t +
    e / 8 * quad t R * (sec p.derivative.derivative.derivative.derivative 0).eval t)

lemma factor (h : (L n).eval 0 = 0) (e t R x : ℝ) :
    deform (L n) e t R x = t * slope (L n) e t R + e ^ 3 * x * (L n).derivative.eval t := by
  unfold deform twist slope
  rw [diff (L n) 0 t, diff (L n).derivative.derivative 0 t,
    diff (L n).derivative.derivative.derivative.derivative 0 t, j2 h, j4 h, h]
  simp [a, b]
  ring

/-- Root separation parameters in the order of perturbation size, height, second mode and
horizontal input. -/
abbrev W := ℝ × ℝ × ℝ × ℝ
/-- When `e ≠ 0`, a common root forces both degrees to be odd, `t = x = 0` and a nonzero slope
for the second mode. -/
def safe (n m : ℕ) (w : W) : Prop :=
  let (e, t, R, x) := w
  e ≠ 0 → deform (L n) e t R x = 0 → deform (L m) e t R 0 = 0 →
    Odd n ∧ Odd m ∧ t = 0 ∧ x = 0 ∧ slope (L m) e 0 R ≠ 0

lemma near (h : n ≠ m) (r A B : ℝ) : ∀ᶠ w in 𝓝 ((0, r, A, B) : W), safe n m w := by
  by_cases hn : (L n).eval r = 0
  case neg =>
    have c : Continuous (fun w : W => deform (L n) w.1 w.2.1 w.2.2.1 w.2.2.2) := by
      unfold deform twist quad; fun_prop
    filter_upwards [c.continuousAt.eventually_ne (x:=(0, r, A, B)) (y:=0)
      (by simpa [deform] using hn)] with w hw
    exact fun _ hz => absurd hz hw
  by_cases hm : (L m).eval r = 0
  case neg =>
    have c : Continuous (fun w : W => deform (L m) w.1 w.2.1 w.2.2.1 0) := by
      unfold deform twist quad; fun_prop
    filter_upwards [c.continuousAt.eventually_ne (x:=(0, r, A, B)) (y:=0)
      (by simpa [deform] using hm)] with w hw
    exact fun _ _ hz => absurd hz hw
  by_cases hr : r = 0
  · subst r
    have c : Continuous (fun w : W => slope (L m) w.1 w.2.1 w.2.2.1) := by
      unfold slope quad; fun_prop
    filter_upwards [c.continuousAt.eventually_ne (x:=(0, 0, A, B)) (y:=0)
      (by simpa [slope] using simple hm)] with w hw
    rcases w with ⟨e, t, R, x⟩
    change slope (L m) e t R ≠ 0 at hw
    intro he hp hq
    rw [factor hm] at hq
    simp only [mul_zero, zero_mul, add_zero] at hq
    have ht := (mul_eq_zero.mp hq).resolve_right hw
    subst t
    rw [factor hn, zero_mul, zero_add] at hp
    exact ⟨zero_odd hn, zero_odd hm, rfl,
      (mul_eq_zero.mp ((mul_eq_zero.mp hp).resolve_right (simple hn))).resolve_left
        (pow_ne_zero 3 he), hw⟩
  have D : Continuous (fun w : W => (sec (L n) r).eval w.2.1) := by fun_prop
  have D0 : (sec (L n) r).eval r ≠ 0 := by rw [sec_at];exact simple hn
  have C : ContinuousAt (fun w : W => gap n m r w.1 w.2.1 w.2.2.1 w.2.2.2)
      (0, r, A, B) := by
    unfold gap rescale corr twist quad
    fun_prop (disch := exact D0)
  filter_upwards [D.continuousAt.eventually_ne (x:=(0, r, A, B)) (y:=0) D0,
    C.eventually_ne (gap_ne h hr hn hm A B)] with w hD hg
  exact fun he hp hq => absurd (gap_zero hn hm he hD hp hq) hg

end SplitRoots
