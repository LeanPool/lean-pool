/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.ScCell.Geometry
public import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Summation along dyadic chains

The polynomial loss in the trial parameter is summable against the geometric
decrease of the longitudinal scale. The terminal layer has a bounded number
of extra lattice offsets per dyadic cell.
-/

@[expose] public section

namespace FPPLattice

open CurvatureVariance MeasureTheory Set
open scoped ENNReal BigOperators

/-- The finite two-coordinate index for rounding a cell endpoint. -/
abbrev ScCellOffset := Fin 801 × Fin 801

/-- A branch choice at each scale together with a final rounded-offset index. -/
abbrev ScCellTrial (j : ℕ) := (Fin (j + 1) → ScCellBranch) × ScCellOffset

/-- The lattice displacement corresponding to the centered offset index. -/
def scCellOffset (e : ScCellOffset) : Vertex 1 := vtx ((e.1 : ℤ) - 400) ((e.2 : ℤ) - 400)

theorem scCell_offset_exists (d : Vertex 1) (hx : |(d.1 : ℝ)| ≤ 400)
    (hy : |(d.2 0 : ℝ)| ≤ 400) : ∃ e : ScCellOffset, scCellOffset e = d := by
  have aux (k : ℤ) (hk : |(k : ℝ)| ≤ 400) :
      ∃ i : Fin 801, (i : ℤ) - 400 = k := by
    obtain ⟨hl, hh⟩ := abs_le.mp hk
    have hl' : -400 ≤ k := by exact_mod_cast hl
    have hh' : k ≤ 400 := by exact_mod_cast hh
    refine ⟨⟨(k + 400).toNat, by omega⟩, ?_⟩
    change ((k + 400).toNat : ℤ) - 400 = k
    omega
  obtain ⟨i, hi⟩ := aux d.1 hx
  obtain ⟨j, hj⟩ := aux (d.2 0) hy
  exact ⟨(i, j), by rw [scCellOffset, hi, hj, scCell_vtx_self]⟩

/-- Number of single-stage branch and endpoint-offset combinations. -/
def scCellTrialBase : ℕ := 4 * (801 * 801)

/-- Counting rate including both directions of a cell trial. -/
noncomputable def scCellTrialRate : ℝ := 2 * (scCellTrialBase : ℝ)

theorem scCellTrialRate_nonneg : 0 ≤ scCellTrialRate := by
  unfold scCellTrialRate
  positivity

theorem scCell_trial_parameter_ge {v : ℝ} (hv : 1 ≤ v) (j : ℕ) :
    1 ≤ v + scCellTrialRate * (j + 1) :=
  hv.trans (le_add_of_nonneg_right (by positivity [scCellTrialRate_nonneg]))

private theorem scCell_trial_card (j : ℕ) :
    Fintype.card (ScCellTrial j) ≤ scCellTrialBase ^ (j + 1) := by
  simp only [ScCellTrial, ScCellOffset, ScCellBranch, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_bool]
  change 4 ^ (j + 1) * (801 * 801) ≤ (4 * (801 * 801)) ^ (j + 1)
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (by
    simpa only [pow_one] using Nat.pow_le_pow_right (by norm_num : 0 < 801 * 801)
      (Nat.succ_le_succ (Nat.zero_le j)))

theorem scCell_measure_trials {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (B : (j : ℕ) → ScCellTrial j → Set Ω) (v : ℝ)
    (hB : ∀ j i, P (B j i) ≤ ENNReal.ofReal (Real.exp (-(v + scCellTrialRate * (j + 1))))) :
    P (⋃ j, ⋃ i, B j i) ≤ ENNReal.ofReal (Real.exp (-v)) := by
  have hrate : (scCellTrialBase : ℝ) * Real.exp (-scCellTrialRate) ≤ 1 / 2 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have h := Real.add_one_le_exp scCellTrialRate
    unfold scCellTrialRate at h ⊢
    linarith only [h]
  have hbound (j : ℕ) :
      P (⋃ i, B j i) ≤ ENNReal.ofReal (Real.exp (-v) / 2 * (1 / 2 : ℝ) ^ j) := by
    refine (measure_iUnion_fintype_le P (B j)).trans ?_
    refine (Finset.sum_le_sum fun i _ => hB j i).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    have hcard : (Fintype.card (ScCellTrial j) : ℝ) ≤ (scCellTrialBase : ℝ) ^ (j + 1) := by
      exact_mod_cast scCell_trial_card j
    calc
      _ ≤ (scCellTrialBase : ℝ) ^ (j + 1) * Real.exp (-(v + scCellTrialRate * (j + 1))) :=
        mul_le_mul_of_nonneg_right hcard (Real.exp_nonneg _)
      _ = Real.exp (-v) * ((scCellTrialBase : ℝ) * Real.exp (-scCellTrialRate)) ^ (j + 1) := by
        rw [mul_pow, ← Real.exp_natCast_mul, mul_left_comm (Real.exp (-v)), ← Real.exp_add]
        push_cast
        congr 2
        ring
      _ ≤ Real.exp (-v) * (1 / 2 : ℝ) ^ (j + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrate _) (Real.exp_nonneg _)
      _ = _ := by rw [pow_succ]; ring
  refine (measure_iUnion_le _).trans ((tsum_le_tsum hbound).trans ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
    (summable_geometric_two.mul_left _), tsum_mul_left, tsum_geometric_two]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private theorem scCell_trial_tail {x v : ℝ} (hx : 0 < x) (hv : 1 ≤ v) (j : ℕ) :
    scCellTail x (v + scCellTrialRate * (j + 1)) ≤
      (1 + scCellTrialRate) ^ 2 * (j + 1) ^ 2 * scCellTail x v := by
  let R := scCellTrialRate
  let m := (1 + R) * ((j : ℝ) + 1)
  let q := v / x
  let q' := (v + R * ((j : ℝ) + 1)) / x
  have hR : 0 ≤ R := scCellTrialRate_nonneg
  have hm : 1 ≤ m := one_le_mul_of_one_le_of_one_le (by linarith only [hR]) (le_add_of_nonneg_left
    (Nat.cast_nonneg _))
  have hq : 0 ≤ q := div_nonneg (zero_le_one.trans hv) hx.le
  have hq' : 0 ≤ q' := by dsimp only [q']; positivity
  have hle : q' ≤ m * q := by
    dsimp only [q', q, m]
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hx.le
    have hj : 0 ≤ (j : ℝ) := Nat.cast_nonneg _
    have h₁ := mul_le_mul_of_nonneg_left hv (show 0 ≤ R * ((j : ℝ) + 1) by positivity)
    have h₂ := mul_nonneg hj (zero_le_one.trans hv)
    linarith only [h₁, h₂]
  change max q' (q' ^ 2) ≤ (1 + R) ^ 2 * (j + 1) ^ 2 * max q (q ^ 2)
  rw [← mul_pow]
  refine max_le (hle.trans ?_) ?_
  · calc
      m * q ≤ m ^ 2 * q := mul_le_mul_of_nonneg_right (by nlinarith only [hm]) hq
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _)
  · exact (pow_le_pow_left₀ hq' hle 2).trans (by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))

/-- The sum includes the final edge from the terminal cell anchor to the site. -/
theorem scCell_sum_thresholds {ρ K : ℝ} (hρ : 0 < ρ) (hK : 0 < K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {a θ Q x v : ℝ}, 0 < a → 0 ≤ θ → 0 < Q → 1 ≤ x → 1 ≤ v →
      ∀ J : ℕ,
        (∑ j ∈ Finset.range (J + 1),
          (2 * θ * scCellScale a j * Q + K * (scCellScale a j) ^ ρ *
            Q * scCellTail x (v + scCellTrialRate * (j + 1)))) ≤
          (C * θ * a + C * a ^ ρ * scCellTail x v) * Q := by
  let r := (1 / 2 : ℝ) ^ ρ
  have hr : 0 ≤ r := by positivity
  have hr' : r < 1 := Real.rpow_lt_one (by norm_num) (by norm_num) hρ
  let g (j : ℕ) : ℝ := (j + 1) ^ 2 * r ^ j
  have hg : Summable g := by
    have h := summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) 2
      (show ‖r‖ < 1 by simpa only [Real.norm_of_nonneg hr] using hr')
    have h' := (summable_nat_add_iff 1).2 h
    have h'' := h'.mul_left r⁻¹
    have hr₀ : r ≠ 0 := (by dsimp only [r]; positivity : 0 < r).ne'
    convert h'' using 1
    ext j
    simp only [g, Nat.cast_add, Nat.cast_one, pow_succ r]
    field_simp
  have hg₀ (j : ℕ) : 0 ≤ g j := by dsimp only [g]; positivity
  let D := K * (1 + scCellTrialRate) ^ 2
  have hD : 0 ≤ D := by positivity
  let T := ∑' j, g j
  have hT : 0 ≤ T := tsum_nonneg hg₀
  refine ⟨max 4 (D * T), (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left ..), ?_⟩
  intro a θ Q x v ha hθ hQ hx hv J
  have hax : 0 ≤ a ^ ρ := by positivity
  have hB := scCellTail_nonneg x v
  have hsum₁ : ∑ j ∈ Finset.range (J + 1), (1 / 2 : ℝ) ^ j ≤ 2 := by
    simpa only [tsum_geometric_two] using
      summable_geometric_two.sum_le_tsum (Finset.range (J + 1)) (fun _ _ => by positivity)
  have hsum₂ : ∑ j ∈ Finset.range (J + 1), g j ≤ T :=
    hg.sum_le_tsum _ (fun j _ => hg₀ j)
  have hterm (j : ℕ) : (scCellScale a j) ^ ρ = a ^ ρ * r ^ j := by
    rw [scCellScale, Real.mul_rpow ha.le (by positivity)]
    congr 1
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    nth_rw 1 [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    rw [mul_comm (j : ℝ) ρ]
  calc
    _ ≤ ∑ j ∈ Finset.range (J + 1),
        (2 * θ * a * Q * (1 / 2 : ℝ) ^ j + D * a ^ ρ * Q * scCellTail x v * g j) := by
      apply Finset.sum_le_sum
      intro j _
      have h := mul_le_mul_of_nonneg_left
        (scCell_trial_tail (zero_lt_one.trans_le hx) hv j)
        (show 0 ≤ K * (scCellScale a j) ^ ρ * Q by rw [hterm]; positivity)
      rw [hterm] at h
      rw [hterm]
      dsimp only [scCellScale, D, g]
      linarith only [h]
    _ ≤ 4 * θ * a * Q + (D * T) * a ^ ρ * Q * scCellTail x v := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have h₁ := mul_le_mul_of_nonneg_left hsum₁ (show 0 ≤ 2 * θ * a * Q by positivity)
      have h₂ := mul_le_mul_of_nonneg_left hsum₂
        (show 0 ≤ D * a ^ ρ * Q * scCellTail x v by positivity)
      linarith only [h₁, h₂]
    _ ≤ _ := by
      have h₁ := mul_le_mul_of_nonneg_right (le_max_left (4 : ℝ) (D * T))
        (show 0 ≤ θ * a * Q by positivity)
      have h₂ := mul_le_mul_of_nonneg_right (le_max_right (4 : ℝ) (D * T))
        (show 0 ≤ a ^ ρ * Q * scCellTail x v by positivity)
      linarith only [h₁, h₂]

end FPPLattice
