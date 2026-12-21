/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.CHRisingBridgeCorridors

/-! # CH three cell corridor parameters -/

@[expose] public section
open Set
namespace PathLaws.DL

/-- Corwin–Hammond Lemma 5.13, Figure 6: the translated center is affine on
all three cells. The outer slopes are ±(K+n+3/2), unlike the printed ±K. -/
theorem ch_corridor_three_chords {T : ℝ} (hT : 3 ≤ T)
    (n : ℕ) (K lWall rWall : ℝ) (i : Fin (n + 1))
    (t : Icc (0 : ℝ) T) :
    let a : ℝ := lWall - 1/2 - n + i.val
    let b : ℝ := lWall + K + 1 + i.val
    let c : ℝ := rWall + K + 1 + i.val
    let d : ℝ := rWall - 1/2 - n + i.val
    (t.val ≤ 1 → chCorridorCenters T n K lWall rWall i t = a + (b-a)*t.val) ∧
    (1 ≤ t.val → t.val ≤ T-1 → chCorridorCenters T n K lWall rWall i t =
      b + (c-b)/(T-2)*(t.val-1)) ∧
    (T-1 ≤ t.val → chCorridorCenters T n K lWall rWall i t =
      c + (d-c)*(t.val-(T-1))) := by
  dsimp only
  -- Evaluate the clipped ramps separately on each cell.
  have ht := t.property
  have hd : T - 2 ≠ 0 := by linarith
  constructor
  · intro h
    simp only [chCorridorCenters, ContinuousMap.coe_mk, chCorridorCenterline]
    rw [max_eq_right ht.1, min_eq_right h, max_eq_left (by linarith : t.val-1 ≤ 0),
      min_eq_right (by linarith : (0:ℝ) ≤ T-2), max_eq_left (by linarith : t.val-(T-1) ≤ 0)]
    ring
  constructor
  · intro h h'
    simp only [chCorridorCenters, ContinuousMap.coe_mk, chCorridorCenterline]
    rw [max_eq_right (by linarith : 0 ≤ t.val), min_eq_left h,
      max_eq_right (by linarith : 0 ≤ t.val-1), min_eq_right (by linarith : t.val-1 ≤ T-2),
      max_eq_left (by linarith : t.val-(T-1) ≤ 0)]
    ring
  · intro h
    simp only [chCorridorCenters, ContinuousMap.coe_mk, chCorridorCenterline]
    rw [max_eq_right (by linarith : 0 ≤ t.val), min_eq_left (by linarith : 1 ≤ t.val),
      max_eq_right (by linarith : 0 ≤ t.val-1), min_eq_left (by linarith : T-2 ≤ t.val-1),
      max_eq_right (by linarith : 0 ≤ t.val-(T-1))]
    field_simp
    ring

/-- Corwin–Hammond Lemma 5.13, Figure 6: cell durations, slopes and
conditional Gaussian variances for the translated centers. -/
theorem ch_corridor_numeric_parameters {T K lWall rWall : ℝ} {n : ℕ}
    (hT : 3 ≤ T) (hK : 0 ≤ K) (hΔ : |rWall - lWall| ≤ K * T)
    (i : Fin (n + 1)) :
    let a : ℝ := lWall - 1/2 - n + i.val
    let b : ℝ := lWall + K + 1 + i.val
    let c : ℝ := rWall + K + 1 + i.val
    let d : ℝ := rWall - 1/2 - n + i.val
    let A : ℝ := K + n + 3/2
    0 < (1:ℝ) ∧ 0 < T-2 ∧ 0 < T-1 ∧ 0 < T ∧
    b-a = A ∧ d-c = -A ∧ (c-b)/(T-2) = (rWall-lWall)/(T-2) ∧
    |(c-b)/(T-2)| ≤ 3*K ∧
    (2:ℝ)/3 ≤ (T-1)/T ∧ (T-1)/T ≤ 1 ∧
    (1:ℝ)/2 ≤ (T-2)/(T-1) ∧ (T-2)/(T-1) ≤ 1 := by
  dsimp only
  have ht : 0 < T := by linarith
  have ht1 : 0 < T-1 := by linarith
  have ht2 : 0 < T-2 := by linarith
  -- The middle slope uses |Δ| ≤ KT and T/(T-2) ≤ 3.
  have habs : |rWall-lWall| ≤ 3*K*(T-2) := by
    have hp : 0 ≤ K*(T-3) := mul_nonneg hK (by linarith)
    nlinarith
  have hm : |(rWall-lWall)/(T-2)| ≤ 3*K := by
    rw [abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
    nlinarith
  refine ⟨by norm_num, ht2, ht1, ht, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ring
  · ring
  · congr 1; ring
  · convert hm using 1; congr 2; ring
  · apply (le_div_iff₀ ht).2; linarith
  · apply (div_le_iff₀ ht).2; linarith
  · apply (le_div_iff₀ ht1).2; linarith
  · apply (div_le_iff₀ ht1).2; linarith

/-- Corwin–Hammond Lemma 5.13 and Lemma 2.8: the offsets of
the first target and the conditional second target from their chord means. -/
theorem ch_corridor_mean_offsets {T : ℝ} (hT : 3 ≤ T)
    (n : ℕ) (K lWall rWall e : ℝ) (i : Fin (n + 1)) :
    let a : ℝ := lWall - 1/2 - n + i.val
    let b : ℝ := lWall + K + 1 + i.val
    let c : ℝ := rWall + K + 1 + i.val
    let d : ℝ := rWall - 1/2 - n + i.val
    let A : ℝ := K+n+3/2
    b - (a + (1/T)*(d-a)) = A - (rWall-lWall)/T ∧
    c - ((b+e) + ((T-2)/(T-1))*(d-(b+e))) =
      A*(T-2)/(T-1) + (rWall-lWall-e)/(T-1) := by
  dsimp only
  -- Substitute the four knot heights into the two chord means.
  have ht : T ≠ 0 := by linarith
  have ht1 : T-1 ≠ 0 := by linarith
  constructor <;> field_simp <;> ring

/-- Corwin–Hammond Lemma 5.13 and Lemma 2.8: a common
bound for both target offsets, uniformly for the first-height band. -/
theorem ch_corridor_mean_offset_bounds {T K lWall rWall η e : ℝ} {n : ℕ}
    (hT : 3 ≤ T) (hK : 0 ≤ K) (hΔ : |rWall - lWall| ≤ K * T)
    (he : |e| < η) :
    let A : ℝ := K+n+3/2
    |A - (rWall-lWall)/T| ≤ 2*A+2*K+η ∧
    |A*(T-2)/(T-1)+(rWall-lWall-e)/(T-1)| ≤ 2*A+2*K+η := by
  dsimp only
  have ht : 0 < T := by linarith
  have ht1 : 0 < T-1 := by linarith
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hA : 0 ≤ K + (n : ℝ) + 3/2 := by linarith
  have hη : 0 ≤ η := le_trans (abs_nonneg e) (le_of_lt he)
  -- Bound Δ/T and the conditional suffix contribution separately.
  have hfirst : |(rWall-lWall)/T| ≤ K := by
    rw [abs_div, abs_of_pos ht, div_le_iff₀ ht]
    exact hΔ
  have hratio : 0 ≤ (T-2)/(T-1) ∧ (T-2)/(T-1) ≤ 1 := by
    constructor
    · exact div_nonneg (by linarith) ht1.le
    · apply (div_le_iff₀ ht1).2; linarith
  have hterm : |(rWall-lWall-e)/(T-1)| ≤ 2*K+η := by
    rw [abs_div, abs_of_pos ht1, div_le_iff₀ ht1]
    have htri := abs_sub (rWall-lWall) e
    have hp : 0 ≤ K*(T-2) := mul_nonneg hK (by linarith)
    have hq : 0 ≤ η*(T-2) := mul_nonneg hη (by linarith)
    nlinarith [le_of_lt he]
  -- Combine the term bounds by the triangle inequality.
  have hfirsttri := abs_sub (K + (n:ℝ) + 3/2) ((rWall-lWall)/T)
  have hsecondtri := abs_add_le ((K + (n:ℝ) + 3/2)*(T-2)/(T-1))
    ((rWall-lWall-e)/(T-1))
  have hprod : 0 ≤ (K + (n:ℝ) + 3/2)*(T-2)/(T-1) ∧
      (K + (n:ℝ) + 3/2)*(T-2)/(T-1) ≤ K + (n:ℝ) + 3/2 := by
    have hp := mul_le_mul_of_nonneg_left hratio.2 hA
    constructor
    · exact div_nonneg (mul_nonneg hA (by linarith)) ht1.le
    · convert hp using 1 <;> ring
  rw [abs_of_nonneg hA] at hfirsttri
  rw [abs_of_nonneg hprod.1] at hsecondtri
  constructor <;> linarith

/-- Corwin–Hammond Lemma 5.13: an assumed upper bound on the total duration
also bounds each of the three cell durations. -/
theorem ch_corridor_duration_upper {T U : ℝ} (hT : 3 ≤ T) (hU : T ≤ U) :
    (1:ℝ) ≤ U ∧ T-2 ≤ U ∧ (1:ℝ) ≤ U := by
  constructor <;> [linarith; constructor <;> linarith]

end PathLaws.DL
