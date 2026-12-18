/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.HorizontalForm
public import LeanPool.OrdinaryChowla.Lift.Packing

/-!
# The comparison window and logarithmic time

The opposite vertex stays in a fixed logarithmic window on the
original comparison interval. Required samples at larger bounded times
lie within a fixed enlargement.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open Chowla.Lift

variable {ι : Type*} {X : ι → ℝ} {E : Edges ι} {P : Finset ℕ} {h Y Q u t x Z : ℝ}
  {i j : ι} {p q : ℕ}

theorem chartPoint_window (hy : 0 < Y) (hx : 0 < x) (hx' : x ≤ 2 * Y)
    (hh : 0 < h) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h x Y u - h * x| ≤ 4 * Z * h := by
  have hZ₀ := (abs_nonneg _).trans hu
  have hu' : |u / Y| ≤ Z / Y := by
    rw [abs_div, abs_of_pos hy]
    exact div_le_div_of_nonneg_right hu hy.le
  have h₁ := hu'.trans ((div_le_one hy).mpr hZ)
  have he := (Real.abs_exp_sub_one_le h₁).trans
    (mul_le_mul_of_nonneg_left hu' (by norm_num))
  have hid : chartPoint h x Y u - h * x = h * x * (Real.exp (u / Y) - 1) := by
    unfold chartPoint; ring
  rw [hid, abs_mul, abs_of_pos (by positivity : 0 < h * x)]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hx' hh.le) he (abs_nonneg _)
    (by positivity)).trans ?_
  exact le_of_eq (by field_simp; ring)

theorem chartPoint_div_window (hp : Positions E X P Y Q) (hh : 0 < h)
    (hq : q ∈ P) (i : ι) (hu : |u| ≤ Z) (hZ : Z ≤ Y) :
    |chartPoint h (X i) Y u / q - h * X i / q| ≤ 4 * Z * (h / Q) := by
  have hQ := hp.qpos
  have hq' := (hp.band q hq).1
  have hZ₀ := (abs_nonneg _).trans hu
  rw [← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) q), ← mul_div_assoc]
  exact div_le_div₀ (by positivity)
    (chartPoint_window hp.ypos (hp.xpos i) (hp.scale i).2 hh hu hZ) hQ hq'

theorem opposite_window (hp : Positions E X P Y Q) (hh : 0 < h) (he : (p, q) ∈ E i j)
    (ht : |t - h * X i / q| ≤ h / Q) : |p * t - h * X j| ≤ 3 * h := by
  obtain ⟨hp', hq'⟩ := hp.labels he
  have hQ := hp.qpos
  have hq₀ := hQ.trans_le (hp.band q hq').1
  have ha : |(p : ℝ) * (t - h * X i / q)| ≤ 2 * h := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul (hp.band p hp').2 ht (abs_nonneg _) (by positivity)).trans
      (le_of_eq (by field_simp))
  have hb : |h * ((p : ℝ) * X i - q * X j) / q| ≤ h := by
    rw [abs_div, abs_mul, abs_of_pos hh, abs_of_pos hq₀, div_le_iff₀ hq₀]
    exact mul_le_mul_of_nonneg_left ((hp.loc he).trans (by linarith [(hp.band q hq').1])) hh.le
  have hid : p * t - h * X j =
      (p : ℝ) * (t - h * X i / q) + h * ((p : ℝ) * X i - q * X j) / q := by
    field_simp
    ring
  rw [hid]
  exact (abs_add_le _ _).trans (by linarith)

theorem localTime_extended (hY : 12 ≤ Y) (hx : Y ≤ x) (hh : 0 < h)
    (ht : |t - h * x| ≤ 3 * h) :
    |localTime h x Y t| ≤ 4 ∧ chartPoint h x Y (localTime h x Y t) = t := by
  have hY₀ : 0 < Y := by linarith
  have hx₀ := hY₀.trans_le hx
  have htx : h * (3 * Y / 4) ≤ t := by
    rw [abs_le] at ht
    nlinarith [mul_le_mul_of_nonneg_left hx hh.le]
  have hxx : h * (3 * Y / 4) ≤ h * x := mul_le_mul_of_nonneg_left (by linarith) hh.le
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) htx
  constructor
  · rw [localTime, abs_mul, abs_of_pos hY₀, Real.log_div ht₀.ne' (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((abs_log_sub_le (by positivity) htx hxx).trans
      (div_le_div_of_nonneg_right ht (by positivity))) hY₀.le).trans ?_
    exact le_of_eq (by field_simp)
  · rw [chartPoint, localTime, mul_div_cancel_left₀ _ hY₀.ne', Real.exp_log (by positivity),
      mul_div_cancel₀ _ (by positivity)]

theorem edge_center_le (hp : Positions E X P Y Q) (hh : 0 < h) (hh' : h ≤ Y)
    (hq : q ∈ P) (i : ι) :
    |h * X i / q| ≤ 2 * Y ^ 2 := by
  have hq' : 1 ≤ (q : ℝ) := hp.hQ.trans (hp.band q hq).1
  have hx := hp.xpos i
  rw [abs_of_nonneg (by positivity : 0 ≤ h * X i / q)]
  refine (div_le_self (by positivity) hq').trans ?_
  exact (mul_le_mul hh' (hp.scale i).2 hx.le hp.ypos.le).trans (le_of_eq (by ring))

end Chowla.PrimeTwist.Spectrum
