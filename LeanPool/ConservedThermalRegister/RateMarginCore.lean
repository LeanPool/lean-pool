/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.NativeDyadic
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
public import Mathlib.Topology.Order.MonotoneConvergence

/-! # Rate Margin Core -/

@[expose] public section

namespace C200.Physical
open Finset U3 Filter
open scoped Topology
noncomputable section

variable {Z H : Type*} [Fintype Z] [Fintype H] [AddCommGroup Z] [AddCommGroup H]

/-- One new independent rotor is appended to the embedded old charge, with any
finite-group law for its new address contribution. -/
def appendLaw (ι : Z →+ H) (p : Z → ℝ) (r : H → ℝ) (y : H) : ℝ :=
  ∑ g, p g * r (y - ι g)

/-- TV between a charge law and its half-shift cannot increase under a genuine
append-and-convolve channel. The shift on the larger register is the embedded old shift. -/
theorem append_variation (ι : Z →+ H) (p : Z → ℝ) (r : H → ℝ) (t : Z)
    (hr : ∀ x, 0 ≤ r x) (rn : ∑ x, r x = 1) :
    variation (appendLaw ι p r) (fun y => appendLaw ι p r (y + ι t)) ≤
      variation p (fun g => p (g + t)) := by
  classical
  have shift (y : H) : appendLaw ι p r (y + ι t) =
      ∑ g, p (g + t) * r (y - ι g) := by
    unfold appendLaw
    rw [← Equiv.sum_comp (Equiv.addRight t) (fun g => p g * r (y + ι t - ι g))]
    apply sum_congr rfl; intro g _
    change p (g + t) * r (y + ι t - ι (g + t)) = _
    rw [map_add, show y + ι t - (ι g + ι t) = y - ι g by abel]
  have h (y : H) : |appendLaw ι p r y - appendLaw ι p r (y + ι t)| ≤
      ∑ g, |p g - p (g + t)| * r (y - ι g) := by
    rw [shift]; unfold appendLaw
    rw [←sum_sub_distrib]
    calc
      _ ≤ ∑ g, |p g * r (y - ι g) - p (g + t) * r (y - ι g)| := abs_sum_le_sum_abs _ _
      _ = _ := by
        apply sum_congr rfl; intro g _
        rw [←sub_mul, abs_mul, abs_of_nonneg (hr _)]
  unfold variation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc
    _ ≤ ∑ y, ∑ g, |p g - p (g + t)| * r (y - ι g) := sum_le_sum (fun y _ => h y)
    _ = ∑ g, |p g - p (g + t)| := by
      rw [sum_comm]; apply sum_congr rfl; intro g _
      rw [←mul_sum, show (∑ y : H, r (y - ι g)) = ∑ y, r y from Equiv.sum_comp (Equiv.subRight (ι
        g)) r, rn, mul_one]

/-- A single address's integer numerator doubles when embedded in the next native group. -/
def doubleLift (d : ℕ) : G d →+ G (d + 1) :=
  ZMod.lift (2 ^ d) ⟨(2 : ℕ) • Int.castAddHom (G (d + 1)), by
    change (2 : ℕ) • (((2 ^ d : ℕ) : ℤ) : G (d + 1)) = 0
    rw [two_nsmul, ←Int.cast_add]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    push_cast; rw [pow_succ]; exact ⟨1, by ring⟩⟩

/-- Readback of the native spatial embedding on every integer representative. -/
theorem doubleLift_int (d : ℕ) (z : ℤ) :
    doubleLift d (z : G d) = ((2 * z : ℤ) : G (d + 1)) := by
  unfold doubleLift; rw [ZMod.lift_coe]
  change (2 : ℕ) • (z : G (d + 1)) = _
  push_cast; rw [two_nsmul]; ring

/-- Appending the last raw dry-site digit really is native embedding plus its
own independent arithmetic weight, before any quotient-law formalization. -/
theorem Q_snoc (d : ℕ) (x : Fin d → ℤ) (a : ℤ) :
    Q (Fin.snoc x a) = doubleLift d (Q x) + ((F (d + 1) * a : ℤ) : G (d + 1)) := by
  change ((raw (d + 1) (Fin.snoc x a) : ℤ) : G (d + 1)) = doubleLift d (↑(raw d x)) + _
  rw [doubleLift_int]; simp [raw, Fin.snoc_castSucc, Fin.snoc_last]

/-- Telescoping the normalized entropy increments needs only zero entropy at
depth zero; logarithm bases or sign assumptions are not added. -/
theorem increments_sum (h : ℕ → ℝ) (h0 : h 0 = 0) (n : ℕ) :
    ∑ i ∈ range n, (1 + h i - h (i + 1)) = (n : ℝ) - h n := by
  induction n with
  | zero => simp [h0]
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

/-- If the physical entropy rate is 1−C and the actual shifted TVs decrease,
then every level has TV margin at least C. No monotonicity of entropy increments
is assumed: each increment is simply bounded by its level TV. -/
theorem rate_margin (h tv : ℕ → ℝ) (C : ℝ) (h0 : h 0 = 0)
    (lim : Tendsto (fun n : ℕ => h n / n) atTop (𝓝 (1 - C)))
    (anti : Antitone tv) (pos : ∀ i, 0 ≤ tv i)
    (step : ∀ i, 1 + h i - h (i + 1) ≤ tv i) (j : ℕ) : C ≤ tv j := by
  have bd : BddBelow (Set.range tv) := ⟨0, by rintro x ⟨i, rfl⟩; exact pos i⟩
  have tvmean := (tendsto_atTop_ciInf anti bd).cesaro
  have hmean : Tendsto (fun n : ℕ => (n⁻¹ : ℝ) * ∑ i ∈ range n,
    (1 + h i - h (i + 1))) atTop (𝓝 C) := by
    have hh := (tendsto_const_nhds (x := (1 : ℝ))).sub lim
    rw [show (1 : ℝ) - (1 - C) = C by ring] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [increments_sum h h0 n]; have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    field_simp
  have hci : C ≤ ⨅ i, tv i := le_of_tendsto_of_tendsto' hmean tvmean (fun n =>
    mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => step i)) (by positivity))
  exact hci.trans (ciInf_le bd j)
end
end C200.Physical
