/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith

/-! Internal finite covers of coordinate boxes in the sup metric. -/

public section

namespace KPZDirectedLandscape.FieldProbability

open Set
open scoped NNReal

private theorem dist_le_of_floor_eq {u v b r : ℝ} (hr : 0 < r)
    (h : ⌊(u + b) / r⌋ = ⌊(v + b) / r⌋) : dist u v ≤ r := by
  let k := ⌊(u + b) / r⌋
  have hu : ⌊(u + b) / r⌋ = k := rfl
  have hv : ⌊(v + b) / r⌋ = k := h.symm
  obtain ⟨hu₁, hu₂⟩ := Int.floor_eq_iff.mp hu
  obtain ⟨hv₁, hv₂⟩ := Int.floor_eq_iff.mp hv
  have huLower := (le_div_iff₀ hr).mp hu₁
  have huUpper := (div_lt_iff₀ hr).mp hu₂
  have hvLower := (le_div_iff₀ hr).mp hv₁
  have hvUpper := (div_lt_iff₀ hr).mp hv₂
  rw [Real.dist_eq, abs_le]
  exact ⟨by linarith only [huLower, hvUpper], by linarith only [huUpper, hvLower]⟩

/-- Internal covering numbers of subsets bounded coordinatewise in the sup metric. -/
theorem exists_finset_cover_of_isometry_pi {K : Type*} [MetricSpace K] {d : ℕ}
    (e : K → (Fin d → ℝ)) (he : Isometry e) (b : ℝ) (hb : 0 < b)
    (hbox : ∀ x i, |e x i| ≤ b) (r : ℝ≥0) (hr : 0 < r)
    (hrD : (r : ℝ) ≤ Metric.diam (univ : Set K)) :
    ∃ s : Finset K, (s.card : ℝ) ≤ (4 * b) ^ d * (r : ℝ) ^ (-(d : ℝ)) ∧
      ∀ x : K, ∃ y ∈ s, dist x y ≤ r := by
  classical
  have hr' : 0 < (r : ℝ) := hr
  have hb' : 0 ≤ 2 * b := mul_nonneg zero_le_two hb.le
  have hdiam : Metric.diam (univ : Set K) ≤ 2 * b := by
    refine Metric.diam_le_of_forall_dist_le hb' fun x _ y _ => ?_
    rw [← he.dist_eq x y]
    refine (dist_pi_le_iff hb').2 fun i => ?_
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp (hbox x i)
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp (hbox y i)
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith only [hx₁, hy₂], by linarith only [hx₂, hy₁]⟩
  have hrle : (r : ℝ) ≤ 2 * b := hrD.trans hdiam
  let topLabel := ⌊2 * b / (r : ℝ)⌋
  let labels : Finset ℤ := Finset.Icc 0 topLabel
  let label (x : K) (i : Fin d) : labels := by
    refine ⟨⌊(e x i + b) / (r : ℝ)⌋, Finset.mem_Icc.mpr ⟨?_, ?_⟩⟩
    · exact Int.floor_nonneg.mpr (div_nonneg (by linarith only [(abs_le.mp (hbox x i)).1])
        hr'.le)
    · apply Int.floor_le_floor
      exact div_le_div_of_nonneg_right (by linarith only [(abs_le.mp (hbox x i)).2]) hr'.le
  have same_cell (x y : K) (h : label x = label y) : dist x y ≤ r := by
    rw [← he.dist_eq x y]
    refine (dist_pi_le_iff hr'.le).2 fun i => dist_le_of_floor_eq (b := b) hr' ?_
    exact congrArg (fun v : Fin d → labels => (v i : ℤ)) h
  let occupied : Finset (Fin d → labels) := Finset.univ.filter fun v => ∃ x, label x = v
  have hasPoint (v : occupied) : ∃ x, label x = v.val :=
    (Finset.mem_filter.mp v.property).2
  choose representative hrep using hasPoint
  let cover := occupied.attach.image representative
  refine ⟨cover, ?_, ?_⟩
  · have hcard : cover.card ≤ labels.card ^ d := by
      calc
        cover.card ≤ occupied.attach.card := Finset.card_image_le
        _ = occupied.card := Finset.card_attach
        _ ≤ Fintype.card (Fin d → labels) := Finset.card_le_univ _
        _ = labels.card ^ d := by rw [Fintype.card_pi_const, Fintype.card_coe]
    have htop : 0 ≤ topLabel := Int.floor_nonneg.mpr (div_nonneg hb' hr'.le)
    have hcount : (labels.card : ℤ) = topLabel + 1 := by
      have h := Int.card_Icc_of_le (a := 0) (b := topLabel) (by omega)
      simpa only [sub_zero] using h
    have hcountReal : (labels.card : ℝ) = (topLabel : ℝ) + 1 := by
      rw [← Int.cast_natCast, hcount, Int.cast_add, Int.cast_one]
    have hlabelBound : (labels.card : ℝ) ≤ 4 * b / (r : ℝ) := by
      have hone : 1 ≤ 2 * b / (r : ℝ) := (le_div_iff₀ hr').2 (by simpa only [one_mul])
      calc
        (labels.card : ℝ) = (topLabel : ℝ) + 1 := hcountReal
        _ ≤ 2 * b / (r : ℝ) + 1 := add_le_add (Int.floor_le (2 * b / (r : ℝ))) le_rfl
        _ ≤ 4 * b / (r : ℝ) := by
          rw [show (4 : ℝ) * b = 2 * b + 2 * b by ring, add_div]
          exact add_le_add le_rfl hone
    calc
      (cover.card : ℝ) ≤ (labels.card : ℝ) ^ d := by exact_mod_cast hcard
      _ ≤ (4 * b / (r : ℝ)) ^ d := pow_le_pow_left₀ (Nat.cast_nonneg _) hlabelBound _
      _ = (4 * b) ^ d * (r : ℝ) ^ (-(d : ℝ)) := by
        rw [← Real.rpow_natCast, Real.div_rpow (mul_nonneg (by norm_num) hb.le) hr'.le,
          Real.rpow_neg hr'.le, Real.rpow_natCast (4 * b), div_eq_mul_inv]
  · intro x
    have hx : label x ∈ occupied :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, rfl⟩⟩
    let v : occupied := ⟨label x, hx⟩
    exact ⟨representative v, Finset.mem_image.mpr ⟨v, Finset.mem_attach _ _, rfl⟩,
      same_cell x (representative v) (hrep v).symm⟩

end KPZDirectedLandscape.FieldProbability
