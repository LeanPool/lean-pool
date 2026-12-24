/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Algebra.Order.Group.MinMax

/-!
# The localizing tilt of Dauvergne–Zhang §3.4

DZ (arXiv:2412.13032, §3.4) shift the Brownian inputs `B_j` of the stationary horizon by
deterministic Cameron–Martin profiles that make the `j`-th horizon component peak at a prescribed
point `x_j`. We use the profiles (with the clipped identity `clip_T t = max (-T) (min t T)`)

`φ_j(t) = j S clip_T(t) + N (|x_j| - |clip_T(t) - x_j|)`,

which are continuous, vanish at `0`, are constant outside `[-T, T]`, and satisfy:

* `monotone_tiltProfile_sub`: for `i ≤ j`, `x_i ≤ x_j`, `S, N ≥ 0`, the difference `φ_j - φ_i`
  is nondecreasing;
* `tiltProfile_sub_steep`: on `[-T, T]` it increases with slope at least `(j - i) S`;
* `tiltProfile_peak`: if `|x_j| + 2 ≤ T` and `0 ≤ j S ≤ N`, then
  `φ_j(t) - φ_j(x_j) ≤ -(N - j S) min(|t - x_j|, 2)`.

The steep common slope `j S` decouples the levels of the last-passage problem; the spike of
height `N` localizes the `j`-th component at `x_j` (DZ (29), (30)).
-/

public section

open Set

namespace KPZIdentification.DZ.Tilt

/-- The clipped identity `t ↦ max (-T) (min t T)`. -/
@[expose] def clipT (T t : ℝ) : ℝ := max (-T) (min t T)

theorem continuous_clipT (T : ℝ) : Continuous (clipT T) :=
  continuous_const.max (continuous_id.min continuous_const)

theorem monotone_clipT (T : ℝ) : Monotone (clipT T) :=
  fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)

theorem clipT_of_mem {T t : ℝ} (h1 : -T ≤ t) (h2 : t ≤ T) : clipT T t = t := by
  unfold clipT; rw [min_eq_left h2, max_eq_right h1]

theorem clipT_zero {T : ℝ} (hT : 0 ≤ T) : clipT T 0 = 0 :=
  clipT_of_mem (by linarith) hT

/-- A modification of DZ §3.4's tilt, at level `j` and peaked at `x`:
`j S clip_T(t) + N (|x| - |clip_T(t) - x|)`. DZ's own profile is `ϕ_{ε,j}`; erratum candidate
DZ-2 in `ledger/ERRATA-CANDIDATES.md` explains why the profile was changed. -/
@[expose] noncomputable def tiltProfile (T S N x j : ℝ) : C(ℝ, ℝ) :=
  ⟨fun t => j * S * clipT T t + N * (|x| - |clipT T t - x|),
    (continuous_const.mul (continuous_clipT T)).add
      (continuous_const.mul (continuous_const.sub
        (((continuous_clipT T).sub continuous_const).abs)))⟩

theorem tiltProfile_apply (T S N x j t : ℝ) :
    tiltProfile T S N x j t = j * S * clipT T t + N * (|x| - |clipT T t - x|) := rfl

theorem tiltProfile_zero {T : ℝ} (hT : 0 ≤ T) (S N x j : ℝ) : tiltProfile T S N x j 0 = 0 := by
  rw [tiltProfile_apply, clipT_zero hT, zero_sub, abs_neg]; ring

private theorem abs_sub_sub_abs_mono {a b c c' : ℝ} (hab : a ≤ b) (hc : c ≤ c') :
    |c - a| - |c - b| ≤ |c' - a| - |c' - b| := by
  simp only [abs_eq_max_neg, max_def]
  split_ifs <;> linarith

/-- For `i ≤ j`, `x_i ≤ x_j` and `S, N ≥ 0`, the difference of the tilts is nondecreasing. -/
theorem monotone_tiltProfile_sub {T S N xi xj i j : ℝ} (hS : 0 ≤ S) (hN : 0 ≤ N) (hij : i ≤ j)
    (hx : xi ≤ xj) : Monotone (⇑(tiltProfile T S N xj j) - ⇑(tiltProfile T S N xi i)) := by
  intro t t' htt'
  simp only [Pi.sub_apply, tiltProfile_apply]
  have hc := monotone_clipT T htt'
  have h1 := abs_sub_sub_abs_mono (c := clipT T t) (c' := clipT T t') hx hc
  have h2 : 0 ≤ (j - i) * S * (clipT T t' - clipT T t) :=
    mul_nonneg (mul_nonneg (by linarith) hS) (by linarith)
  have h3 : 0 ≤ N * ((|clipT T t' - xi| - |clipT T t' - xj|) - (|clipT T t - xi| - |clipT T t -
    xj|)) :=
    mul_nonneg hN (by linarith)
  nlinarith

/-- On `[-T, T]` the difference of the tilts increases with slope at least `(j - i) S`. -/
theorem tiltProfile_sub_steep {T S N xi xj i j : ℝ} (hN : 0 ≤ N) (hx : xi ≤ xj)
    {y z : ℝ} (hy : -T ≤ y) (hyz : y ≤ z) (hz : z ≤ T) :
    (j - i) * S * (z - y) ≤ (tiltProfile T S N xj j z - tiltProfile T S N xi i z) -
      (tiltProfile T S N xj j y - tiltProfile T S N xi i y) := by
  simp only [tiltProfile_apply, clipT_of_mem hy (hyz.trans hz), clipT_of_mem (hy.trans hyz) hz]
  have h1 := abs_sub_sub_abs_mono (c := y) (c' := z) hx hyz
  have h3 : 0 ≤ N * ((|z - xi| - |z - xj|) - (|y - xi| - |y - xj|)) := mul_nonneg hN (by linarith)
  nlinarith

private theorem abs_clipT_sub_ge {T t x : ℝ} (hx : |x| + 2 ≤ T) :
    min |t - x| 2 ≤ |clipT T t - x| := by
  have hx1 := neg_abs_le x
  have hx2 := le_abs_self x
  rcases le_or_gt t T with htT | htT
  · rcases le_or_gt (-T) t with htT' | htT'
    · rw [clipT_of_mem htT' htT]; exact min_le_left _ _
    · have : clipT T t = -T := by
        unfold clipT; rw [min_eq_left htT, max_eq_left htT'.le]
      have habs : |-T - x| = T + x := by rw [abs_of_nonpos (by linarith : -T - x ≤ 0)]; ring
      rw [this, habs]
      exact (min_le_right _ _).trans (by linarith)
  · have : clipT T t = T := by
      unfold clipT; rw [min_eq_right htT.le, max_eq_right (by linarith)]
    have habs : |T - x| = T - x := abs_of_nonneg (by linarith)
    rw [this, habs]
    exact (min_le_right _ _).trans (by linarith)

/-- **The tilt peaks at `x`** (DZ (29), (30)): if `|x| + 2 ≤ T` and `0 ≤ j S ≤ N`, then
`φ_j(t) - φ_j(x) ≤ -(N - j S) min(|t - x|, 2)`. -/
theorem tiltProfile_peak {T S N x j : ℝ} (hx : |x| + 2 ≤ T) (hjS0 : 0 ≤ j * S) (hjS : j * S ≤ N)
    (t : ℝ) :
    tiltProfile T S N x j t - tiltProfile T S N x j x ≤ -(N - j * S) * min |t - x| 2 := by
  have hxT : clipT T x = x :=
    clipT_of_mem (by linarith [neg_abs_le x]) (by linarith [le_abs_self x])
  simp only [tiltProfile_apply, hxT, sub_self, abs_zero, sub_zero]
  have h1 := abs_clipT_sub_ge (t := t) hx
  have h3 : (clipT T t - x) ≤ |clipT T t - x| := le_abs_self _
  have h4 : -|clipT T t - x| ≤ (clipT T t - x) := neg_abs_le _
  have h5 : 0 ≤ N - j * S := by linarith
  have h6 : (N - j * S) * min |t - x| 2 ≤ (N - j * S) * |clipT T t - x| :=
    mul_le_mul_of_nonneg_left h1 h5
  have : j * S * (clipT T t - x) ≤ j * S * |clipT T t - x| := mul_le_mul_of_nonneg_left h3 hjS0
  nlinarith

end KPZIdentification.DZ.Tilt

end
