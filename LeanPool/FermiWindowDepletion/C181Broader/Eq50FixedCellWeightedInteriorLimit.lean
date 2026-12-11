/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq50FixedCellWeightedRayTube
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Eq50 Fixed Cell Weighted Interior Limit -/

public section
noncomputable section

open Filter Set Metric
open scoped Topology

namespace C181Broader

private def eq50_weighted_floor_mode {d : ℕ} (p : Fin d → ℝ) (n : ℕ) : LaurentModes d :=
  fun i => ⌊(n : ℝ) * p i⌋

/-- The original angular slope of the actual coordinatewise floor is within
one lattice step in the finite product norm. -/
private theorem eq50_weighted_floor_slope_error {d n : ℕ} (p : Fin d → ℝ)
    (hn : 0 < n) {δ : ℝ} (hδ : 0 < δ) (hu : (1 : ℝ) / (n : ℝ) < δ) :
    dist (eq50FixedCellWeightedRaySlope n (eq50_weighted_floor_mode p n)) p < δ := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [dist_eq_norm]
  apply (pi_norm_lt_iff hδ).2
  intro i
  change ‖((⌊(n : ℝ) * p i⌋:ℤ) : ℝ) / (n : ℝ)-p i‖ < δ
  rw [Real.norm_eq_abs]
  apply lt_of_le_of_lt _ hu
  have lo := Int.lt_floor_add_one ((n : ℝ) * p i)
  have hi := Int.floor_le ((n : ℝ) * p i)
  have a : ((⌊(n : ℝ) * p i⌋:ℤ) : ℝ) / (n : ℝ) ≤ p i :=
    (div_le_iff₀ np).2 (by linarith only [hi])
  have b : p i ≤ (((⌊(n : ℝ) * p i⌋:ℤ) : ℝ) + 1) / (n : ℝ) :=
    (le_div_iff₀ np).2 (by linarith only [lo])
  rw [add_div] at b
  exact abs_le.mpr ⟨by linarith only [b], by linarith only [a, (div_pos zero_lt_one np).le]⟩

private theorem eq50_weighted_approx_floor_threshold {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ n ≥ N, 0 < n ∧ (1 : ℝ) / (n : ℝ) < δ := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((1 : ℝ) / δ))
  refine ⟨N, fun n hn => ?_⟩
  have ht : max 1 ((1 : ℝ) / δ) < (n : ℝ) := hN.trans_le (Nat.cast_le.mpr hn)
  have np : 0 < (n : ℝ) := zero_lt_one.trans ((le_max_left _ _).trans_lt ht)
  refine ⟨Nat.cast_pos.mp np, (div_lt_iff₀ np).2 ?_⟩
  exact ((div_lt_iff₀ hδ).1 ((le_max_right _ _).trans_lt ht)).trans_eq (mul_comm _ _)

private theorem eq50_weighted_floor_slope_tendsto {d : ℕ} (p : Fin d → ℝ) :
    Tendsto (fun n : ℕ => eq50FixedCellWeightedRaySlope n (eq50_weighted_floor_mode p n))
      atTop (𝓝 p) := by
  apply Metric.tendsto_nhds.2
  intro δ hδ
  obtain ⟨N, hN⟩ := eq50_weighted_approx_floor_threshold hδ
  filter_upwards [eventually_ge_atTop N] with n hn
  exact eq50_weighted_floor_slope_error p (hN n hn).1 hδ (hN n hn).2

/-- For each accuracy, any actual graded sequence approaching the given
interior point lies eventually near one common true rational-ray limit. -/
private theorem eq50_weighted_common_interior_tube {d : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    {p : Fin d → ℝ} (hp : p ∈ interior F) {ε : ℝ} (hε : 0 < ε) :
    ∃ A : ℝ, ∀ k : ℕ → LaurentModes d,
      (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
      Tendsto (fun n => eq50FixedCellWeightedRaySlope n (k n)) atTop (𝓝 p) →
      ∀ᶠ n : ℕ in atTop,
        dist (eq50FixedCellWeightedPrintedT F I w s n (k n) / (n : ℝ)) A < ε / 3 := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
  let C := w * s / 2
  have hC : 0 ≤ C := div_nonneg (mul_nonneg hw hs) (by norm_num)
  let η := min (1 / 4 : ℝ) (ε / (16 * (C + 1)))
  let τ := ε / 16
  have ηp : 0 < η := lt_min (by norm_num) (div_pos hε (by positivity))
  have ηb : η ≤ 1 / 4 := min_le_left _ _
  have ηh : η ≤ 1 / 2 := by linarith only [ηb]
  have τp : 0 < τ := by dsimp only [τ]; positivity
  have budget : 2 * η * (w * s / 2) + 2 * τ < ε / 3 := by
    change 2 * η * C + 2 * τ < _
    have h := (le_div_iff₀ (show 0 < (16 : ℝ) * (C + 1) by positivity)).1
      (min_le_right (1 / 4 : ℝ) (ε / (16 * (C + 1))))
    change η * (16 * (C + 1)) ≤ ε at h
    dsimp only [τ]
    nlinarith only [h, ηp, hε]
  let δ := η * ρ / 4
  have δp : 0 < δ := by dsimp only [δ]; positivity
  obtain ⟨r, hr⟩ := eq50_weighted_approx_floor_threshold δp
  let g := eq50_weighted_floor_mode p r
  let q := eq50FixedCellWeightedRaySlope r g
  have dq : dist q p < δ := eq50_weighted_floor_slope_error p (hr r le_rfl).1 δp (hr r le_rfl).2
  have δh : δ < ρ / 2 := by
    dsimp only [δ]
    nlinarith only [mul_le_mul_of_nonneg_right ηb hρ.le, hρ]
  have hq : Metric.ball q (ρ / 2) ⊆ F := by
    intro y hy
    apply interior_subset
    apply hball
    change dist y q < ρ / 2 at hy
    change dist y p < ρ
    exact (dist_triangle y q p).trans_lt (by linarith only [hy, dq.trans δh])
  have pq : dist p q < η * (ρ / 2) := by
    rw [dist_comm]
    apply dq.trans_le
    dsimp only [δ]
    nlinarith only [mul_pos ηp hρ]
  obtain ⟨A, _, _, hA⟩ := eq50_fixed_cell_weighted_eventually_in_rational_ray_tube cF I hw hs
    (hr r le_rfl).1 g ηp ηh (half_pos hρ) τp hq pq
  exact ⟨A, fun k hk hc => (hA k hk hc).mono (fun _ h => h.trans budget)⟩

/-- The actual weighted directional profile exists at every point of the
interior. No admissible sequence is supplied: the reference is the original
coordinatewise floor at every grade. Both limits and the range are for the
exact normalized weighted printed log with no grade shift. -/
theorem eq50_fixed_cell_weighted_interior_directional_limit {d : ℕ} {F : Set (Fin d → ℝ)}
    (cF : Convex ℝ F) (I : Set (UnitAddTorus (Fin d))) {w s : ℝ} (hw : 0 ≤ w) (hs : 0 ≤ s)
    {p : Fin d → ℝ} (hp : p ∈ interior F) :
    ∃ L : ℝ, L ∈ Icc (-(w * s) / 2) 0 ∧ ∀ k : ℕ → LaurentModes d,
      (∀ᶠ n : ℕ in atTop, k n ∈ fixedCellLaurentGrade F n) →
      Tendsto (fun n => eq50FixedCellWeightedRaySlope n (k n)) atTop (𝓝 p) →
      Tendsto (fun n => eq50FixedCellWeightedPrintedT F I w s n (k n) / (n : ℝ)) atTop (𝓝 L) := by
  let seed := eq50_weighted_floor_mode p
  have sc : Tendsto (fun n => eq50FixedCellWeightedRaySlope n (seed n)) atTop (𝓝 p) :=
    eq50_weighted_floor_slope_tendsto p
  have sg : ∀ᶠ n : ℕ in atTop, seed n ∈ fixedCellLaurentGrade F n := by
    obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p hp
    filter_upwards [eventually_gt_atTop (0 : ℕ), Metric.tendsto_nhds.mp sc ρ hρ] with n hn hx
    exact (eq50_fixed_cell_weighted_ray_slope_mem_iff hn _).mp (interior_subset (hball hx))
  let u (n : ℕ) := eq50FixedCellWeightedPrintedT F I w s n (seed n) / (n : ℝ)
  have cu : CauchySeq u := by
    apply Metric.cauchySeq_iff.2
    intro ε hε
    obtain ⟨A, hA⟩ := eq50_weighted_common_interior_tube cF I hw hs hp hε
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hA seed sg sc)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hm' : dist (u m) A < ε / 3 := hN m hm
    have hn' : dist (u n) A < ε / 3 := hN n hn
    have t := dist_triangle (u m) A (u n)
    rw [dist_comm A (u n)] at t
    linarith only [t, hm', hn', hε]
  obtain ⟨L, conv⟩ := cauchySeq_tendsto_of_complete cu
  have hRange : ∀ᶠ n : ℕ in atTop, -(w * s) / 2 ≤ u n ∧ u n ≤ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℕ), sg] with n hn hkn
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    obtain ⟨lo, hi⟩ := eq50_fixed_cell_weighted_t_linear_bounds I hw hs hkn
    refine ⟨(le_div_iff₀ np).2 ?_, div_nonpos_of_nonpos_of_nonneg hi np.le⟩
    calc
      (-(w * s) / 2) * (n : ℝ) = -(w * s * (n : ℝ)) / 2 := by ring
      _ ≤ _ := lo
  refine ⟨L, ⟨ge_of_tendsto conv (hRange.mono fun _ h => h.1),
    le_of_tendsto conv (hRange.mono fun _ h => h.2)⟩, ?_⟩
  intro k hk hc
  apply Metric.tendsto_nhds.2
  intro ε hε
  obtain ⟨A, hA⟩ := eq50_weighted_common_interior_tube cF I hw hs hp hε
  have la : dist L A ≤ ε / 3 := le_of_tendsto (conv.dist tendsto_const_nhds)
    ((hA seed sg sc).mono fun _ h => h.le)
  filter_upwards [hA k hk hc] with n hn
  have t := dist_triangle (eq50FixedCellWeightedPrintedT F I w s n (k n) / (n : ℝ)) A L
  rw [dist_comm A L] at t
  linarith only [t, hn, la, hε]

end C181Broader
