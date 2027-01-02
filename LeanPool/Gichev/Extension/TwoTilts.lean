/-
Copyright (c) 2027 Contributors to arturfse/math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: arturfse/math contributors with OpenAI Codex
-/
module

public import LeanPool.Gichev.Extension.UnitSystem

/-!
# Separation of roots for two different tilts
-/

@[expose] public section

noncomputable section
namespace SplitRoots.Joint
open Filter Topology Finset

open Polynomial ForgetDB.Harmonics.Angular
variable {n m : ℕ} {r : ℝ}
/-- Difference of the two root corrections weighted by the opposite polynomial derivatives. -/
def gap (n m : ℕ) (r e t R x y : ℝ) :=
  let u := rescale (L n) r e t R x
  corr (L n) r e t R x u * (L m).derivative.eval r -
  corr (L m) r e t R y u * (L n).derivative.eval r

lemma gap_ne (hnm : n ≠ m) (hr : r ≠ 0) (hn : (L n).eval r = 0)
    (hm : (L m).eval r = 0) (R x y : ℝ) : gap n m r 0 r R x y ≠ 0 := by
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
    {e t R x y : ℝ} (he : e ≠ 0) (hD : (sec (L n) r).eval t ≠ 0)
    (h : deform (L n) e t R x = 0) (f : deform (L m) e t R y = 0) :
    gap n m r e t R x y = 0 := by
  let u := rescale (L n) r e t R x
  have hu : t - r = e * u := by
    unfold u rescale
    rw [←mul_div_assoc, eq_div_iff hD]
    rw [deform, diff (L n) r t, hn] at h
    linear_combination h
  rw [exact_expansion hn e t R x u hu] at h
  rw [exact_expansion hm e t R y u hu] at f
  apply mul_left_cancel₀ (pow_ne_zero 2 he)
  change e ^ 2 * (corr (L n) r e t R x u * _ - corr (L m) r e t R y u * _) = _
  linear_combination (L m).derivative.eval r * h - (L n).derivative.eval r * f

/-- Determinant comparing the weighted root derivatives with the two deformed slopes. -/
def sepSlope (n m : ℕ) (c d e t R : ℝ) :=
  c * (L n).derivative.eval t * slope (L m) e t R -
  d * (L m).derivative.eval t * slope (L n) e t R

lemma sepSlope_nonzero {c d : ℝ} (h : c ≠ d) (hn : Odd n) (hm : Odd m) (R : ℝ) :
    sepSlope n m c d 0 0 R ≠ 0 := by
  simp only [sepSlope, slope, zero_mul, add_zero, sec_at]
  convert mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h) (simple (vanishes hn)))
    (simple (vanishes hm)) using 1
  ring

lemma zero_forced {c d x e t R : ℝ} (hn : Odd n) (hm : Odd m) (he : e ≠ 0)
    (hs : sepSlope n m c d e t R ≠ 0) (hn' : slope (L n) e t R ≠ 0)
    (hz : deform (L n) e t R (c * x) = 0) (hz' : deform (L m) e t R (d * x) = 0) :
    t = 0 ∧ x = 0 := by
  rw [factor (vanishes hn)] at hz
  rw [factor (vanishes hm)] at hz'
  have H : e ^ 3 * sepSlope n m c d e t R * x = 0 := by
    unfold sepSlope
    linear_combination slope (L m) e t R * hz - slope (L n) e t R * hz'
  have hx := (mul_eq_zero.mp H).resolve_left (mul_ne_zero (pow_ne_zero 3 he) hs)
  rw [hx, mul_zero, mul_zero, zero_mul, add_zero] at hz
  exact ⟨(mul_eq_zero.mp hz).resolve_right hn', hx⟩

end SplitRoots.Joint
end
