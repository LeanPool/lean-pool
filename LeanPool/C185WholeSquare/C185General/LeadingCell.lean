/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185General.Collision
public import Mathlib.Algebra.Polynomial.Div

/-!
# Leading Cell in general
-/

@[expose] public section
noncomputable section
open Polynomial C185Grade C185Physical MeasureTheory Filter
open scoped Topology
namespace C185General
private theorem poly_run_low {μ ν c b} (M : MatchTo 3 μ ν c b) {m} (w : Word m) :
    X^4 ∣ runPoly w μ c-runPoly w ν b := by
  by_cases hm : m=0
  · simp [runPoly,hm]
  by_cases z : e w≤4
  · have div {a : ℝ} : (X:ℝ[X])^4 ∣ C a*X^4 := dvd_mul_left ..
    have corr (ρ : Measure ℝ) (v : ℝ) : (X:ℝ[X])^4 ∣ (if exceptional w then C (alpha mate ρ
      v/3)*X^4 else 0) := by
      split <;> first | apply div | apply dvd_zero
    have lead : X^4 ∣ C (alpha w μ c)*X^(e w)-C (alpha w ν b)*X^(e w) := by
      by_cases he : e w=4
      · rw [he];exact dvd_sub (div ..) (div ..)
      · rw [M m (by omega) w (by omega),sub_self];exact dvd_zero _
    simp only [runPoly,ite_eq_right hm,ite_eq_left z]
    convert dvd_sub lead (dvd_sub (corr μ c) (corr ν b)) using 1; ring
  · simp [runPoly,hm,z]
private theorem poly_test_low {μ ν c b} (M : MatchTo 3 μ ν c b) :
    ∀ m (a : Cell m), X^4 ∣ testPoly μ c a-testPoly ν b a := by
  intro m;induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a;rw [testPoly,testPoly];split
    next h =>
      let k := h.choose
      have l := ih _ k.isLt (leftPart a k)
      have r := ih _ (by have := k.isLt;omega : m-k.val-1<m) (rightPart a k)
      let p := testPoly μ c (leftPart a k)
      let q := testPoly ν b (leftPart a k)
      let u := testPoly μ c (rightPart a k)
      let v := testPoly ν b (rightPart a k)
      change X^4 ∣ p*u-q*v
      rw [show p*u-q*v=(p-q)*u+q*(u-v) by ring]
      exact dvd_add (dvd_mul_of_dvd_left l _) (dvd_mul_of_dvd_right r _)
    next => exact poly_run_low M _
theorem cell_low_equal {μ ν c b} (M : MatchTo 3 μ ν c b) {m} (y : Cell m) (j : ℕ) (hj : j < 4) :
    (cellPoly μ c y).coeff j=(cellPoly ν b y).coeff j := by
  apply sub_eq_zero.mp;rw [←Polynomial.coeff_sub]
  apply (Polynomial.X_pow_dvd_iff.mp ?_) j hj
  simp only [cellPoly,←Finset.sum_sub_distrib,←mul_sub]
  exact Finset.dvd_sum fun a _ => dvd_mul_of_dvd_right (poly_test_low M m a) _

theorem fitted_limit {r : ℝ} {f : ℝ → ℝ} {p : ℝ[X]} (F : Fits r f p) (hr : 0 < r)
    (j : ℕ) (hj : j ≤ 4)
    (hz : ∀ i < j, p.coeff i = 0) : Tendsto (fun s : ℝ => f s/s^j) (𝓝[>] 0) (𝓝 (p.coeff j)) := by
  obtain ⟨q,hq⟩ := Polynomial.X_pow_dvd_iff.mpr hz
  obtain ⟨A,hA,g⟩ := F
  have z : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have cont := q.continuous.continuousAt.tendsto.comp z
  have v : q.eval 0=p.coeff j := by
    rw [hq,Polynomial.coeff_X_pow_mul',←Polynomial.coeff_zero_eq_eval_zero]
    simp
  rw [←v]
  have powL : Tendsto (fun s : ℝ => A*s^(5-j)) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (by omega : 5-j≠0)] using (z.pow (5-j)).const_mul A
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using cont.sub powL) (by simpa using cont.add powL)
  all_goals
    filter_upwards [self_mem_nhdsWithin,z.eventually_lt_const zero_lt_one,
      z.eventually_lt_const hr] with s hs h1 hr
    have u : 0<s := hs
    have t := abs_le.mp (g s u h1.le hr.le)
    have hpow : s^5 = s^(5-j) * s^j := by
      rw [← pow_add, Nat.sub_add_cancel (by omega)]
    rw [hq, eval_mul, eval_pow, eval_X, hpow] at t
  · apply (le_div_iff₀ (pow_pos u _)).mpr;nlinarith only [t.1]
  · apply (div_le_iff₀ (pow_pos u _)).mpr;nlinarith only [t.2]

theorem leading_cell {m} (y : Cell m) {μ : Measure ℝ} [IsProbabilityMeasure μ]
  [NullSingletonClass μ]
    {c r : ℝ} (H : LinearTail μ c r) (j : ℕ) (hj : j ≤ 4) (hz : ∀ i < j,
      (cellPoly μ c y).coeff i = 0) :
    Tendsto (fun s : ℝ => C185Square.cellMass m μ s y/s^j) (𝓝[>] 0) (𝓝 ((cellPoly μ c y).coeff
      j)) :=
  fitted_limit (cell_fits H y) H.radius j hj hz
theorem coeff_nonnegative {m} (y : Cell m) {μ : Measure ℝ} [IsProbabilityMeasure μ]
  [NullSingletonClass μ]
    {c r : ℝ} (H : LinearTail μ c r) (j : ℕ) (hj : j ≤ 4) (hz : ∀ i < j,
      (cellPoly μ c y).coeff i = 0) :
    0≤(cellPoly μ c y).coeff j := by
  apply ge_of_tendsto (leading_cell y H j hj hz)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact div_nonneg measureReal_nonneg (pow_nonneg (show 0<s from hs).le _)
end C185General
