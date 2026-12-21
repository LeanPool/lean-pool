/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationaryCellFixedMean

/-! Exact prescribed mobility on the stationary path laws of the smooth tilted cells. -/
@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Function Set
open scoped NNReal BoundedContinuousFunction Topology ContDiff

namespace C201.AppendixB.StationaryExp

/-- At fixed density choose a single positive relative noise for both modes
and reduce the common noise to preserve the specified mean exactly. -/
theorem exists_fixedMean_noise {L m : ℝ} [Fact (0 < L)] (hm : 0 < m) (d : AddCircle L →ᵇ ℝ)
    {lo : ℝ} (lp : 0 < lo) (dl : ∀ x, lo ≤ d x)
    (mass : (∫ y in 0..L, d (y : AddCircle L)) = L) (u : ℝ) :
    ∃ e : ℝ,
      0 < e ∧
        e < m ∧
          e ≤ m ^ 2 ∧
            ∀ n : ℕ,
              n = 1 ∨ n = 2 →
                |nativeStationaryCorrelation L d lp dl (Cell.drift (m - e) L u) (m - e) e
                        (n : ℤ) -
                      nativeStationaryCorrelation L d lp dl (Cell.drift m L u) m 0 (n : ℤ)| <
                  m ^ 2 := by
  have hit (n : ℕ) :
    ∀ᶠ e in 𝓝[>] (0 : ℝ),
      |nativeStationaryCorrelation L d lp dl (Cell.drift (m - e) L u) (m - e) e (n : ℤ) -
            nativeStationaryCorrelation L d lp dl (Cell.drift m L u) m 0 (n : ℤ)| <
        m ^ 2 := by
    have c :=
      (stationaryCorrelation_fixedMean_continuous L d lp dl mass m u (n : ℤ)).tendsto 0
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.mp c (m ^ 2) (sq_pos_of_pos hm)).filter_mono
        (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have bounds : ∀ᶠ e in 𝓝[>] (0 : ℝ), 0 < e ∧ e < m ∧ e ≤ m ^ 2 := by
    filter_upwards [self_mem_nhdsWithin,
      (gt_mem_nhds hm : Iio m ∈ 𝓝 (0 : ℝ)).filter_mono nhdsWithin_le_nhds,
      (gt_mem_nhds (sq_pos_of_pos hm) : Iio (m ^ 2) ∈ 𝓝 (0 : ℝ)).filter_mono
        nhdsWithin_le_nhds] with
      e h₁ h₂ h₃
    exact ⟨h₁, h₂, le_of_lt h₃⟩
  obtain ⟨e, ⟨he, he', he''⟩, h₁, h₂⟩ := (bounds.and ((hit 1).and (hit 2))).exists
  refine ⟨e, he, he', he'', ?_⟩
  rintro n (rfl | rfl)
  · exact h₁
  · exact h₂

theorem stationary_exact_mean_cell_frontier {L u : ℝ} [hL : Fact (0 < L)] (hu : 0 ≤ u)
    {m : ℕ → ℝ} (hm : ∀ k, 0 < m k) (hm0 : Tendsto m atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (d : ℕ → AddCircle L →ᵇ ℝ) (lo : ℕ → ℝ) (lp : ∀ k, 0 < lo k)
      (dl : ∀ k x, lo k ≤ d k x),
      (∀ k,
          ContDiff ℝ ∞ (ρ k) ∧
            Periodic (ρ k) L ∧
              (∫ t in 0..L, ρ k t) = L ∧
                0 < ε k ∧
                  ε k < m k ∧
                    ε k ≤ (m k) ^ 2 ∧
                      (∀ x : ℝ, d k (x : AddCircle L) = ρ k x) ∧
                        (∀ t,
                            0 < ρ k t ∧
                              (Cell.tiltedCellMobility (ρ k t) (m k - ε k) (ε k)).PosDef) ∧
                          SmoothCell.visibleMean L (m k - ε k) (ε k) (ρ k) = m k) ∧
        (∀ k,
            TorusLiftedStationary (upperCellPeriod L)
              (nativeUpperCellTimeChangedTrajectoryLaw L (d k) (lp k) (dl k)
                (Cell.drift (m k - ε k) L u) (m k - ε k) (ε k))) ∧
          Tendsto
              (fun k =>
                SmoothCell.coefficientEntropy L (m k - ε k) (ε k) (Cell.drift (m k - ε k) L u)
                    (ρ k) /
                  m k)
              atTop (𝓝 (frontierEnergy L u)) ∧
            ∀ n : ℕ,
              n = 1 ∨ n = 2 →
                Tendsto
                  (fun k =>
                    (1 -
                        nativeStationaryCorrelation L (d k) (lp k) (dl k)
                          (Cell.drift (m k - ε k) L u) (m k - ε k) (ε k) (n : ℤ)) /
                      m k)
                  atTop (𝓝 (frontierMoment n L u)) := by
  obtain ⟨ρ, f, p, hρ, href⟩ := SmoothCell.smooth_cells_frontier_diagonal hL.out hu hm hm0
  choose lo hi lp rlo rhi using fun k =>
    Quasiperiodic.density_bounds hL.out (hρ k).1.continuous (hρ k).2.1
      (fun t _ => (hρ k).2.2.1 t)
  let d (k : ℕ) :=
    circleDensityOfPeriodic (hρ k).1.continuous (hρ k).2.1 (lp k) (rlo k) (rhi k)
  have read (k : ℕ) (x : ℝ) : d k (x : AddCircle L) = ρ k x := rfl
  have dl (k : ℕ) (x : AddCircle L) : lo k ≤ d k x :=
    circleDensityOfPeriodic_lower _ _ _ _ _ x
  have mass (k : ℕ) : (∫ y in 0..L, d k (y : AddCircle L)) = L := (hρ k).2.2.2.1
  choose ε ep em es err using fun k =>
    exists_fixedMean_noise (hm k) (d k) (lp k) (dl k) (mass k) u
  have pos (k : ℕ) := sub_pos.mpr (em k)
  refine ⟨ρ, ε, d, lo, lp, dl, ?_, ?_, ?_, ?_⟩
  · intro k
    exact
      ⟨(hρ k).1, (hρ k).2.1, mass k, ep k, em k, es k, read k, fun t =>
        ⟨(hρ k).2.2.1 t, Cell.tiltedCellMobility_posDef ((hρ k).2.2.1 t) (pos k) (ep k)⟩,
        (SmoothCell.visibleMean_eq hL.out (fun t _ => (hρ k).2.2.1 t)).trans
          (sub_add_cancel _ _)⟩
  · exact fun k =>
      nativeUpperCellTimeChangedTrajectoryLaw_stationary L (d k) (lp k) (dl k) _ _ _
  · have hratio : Tendsto (fun k => ε k / m k) atTop (𝓝 0) := by
      refine squeeze_zero (fun k => div_nonneg (ep k).le (hm k).le) (fun k => ?_) hm0
      exact (div_le_iff₀ (hm k)).mpr (by simpa only [pow_two] using es k)
    have lim :=
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hratio).mul
        (tendsto_const_nhds (x := frontierEnergy L u))
    rw [sub_zero, one_mul] at lim
    refine lim.congr' (Eventually.of_forall fun k => ?_)
    dsimp only
    rw [SmoothCell.coefficientEntropy_eq hL.out (pos k) (ep k) (fun t _ => (hρ k).2.2.1 t), ←
      (Cell.atomic_normalized_energy (u := u) (pos k).ne' hL.out.ne').2]
    field_simp [(hm k).ne', (pos k).ne']
  · intro n hn
    let C (k : ℕ) (e : ℝ) :=
      nativeStationaryCorrelation L (d k) (lp k) (dl k) (Cell.drift (m k - e) L u) (m k - e) e
        (n : ℤ)
    have read0 (k : ℕ) : C k 0 = (SmoothCell.observable n L (ρ k) (f k n)).re := by
      unfold C
      rw [sub_zero]
      obtain ⟨hs, hf, hp⟩ := (href n hn).1 k
      exact
        stationaryCorrelation_eq_smoothObservable L _ _ _ (hm k) le_rfl (d k) (lp k) (dl k)
          (hρ k).1.continuous (read k) (mass k) n
          (by simpa only [zero_mul, add_zero] using hs) hf hp
    have small : Tendsto (fun k => (C k 0 - C k (ε k)) / m k) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      refine squeeze_zero (fun k => norm_nonneg _) (fun k => ?_) hm0
      rw [norm_div, Real.norm_of_nonneg (hm k).le, Real.norm_eq_abs, abs_sub_comm]
      apply (div_le_iff₀ (hm k)).mpr
      simpa only [C, sub_zero, pow_two] using (err k n hn).le
    have lim := ((href n hn).2).add small
    rw [add_zero] at lim
    refine lim.congr' (Eventually.of_forall fun k => ?_)
    change
      (1 - (SmoothCell.observable n L (ρ k) (f k n)).re) / m k + (C k 0 - C k (ε k)) / m k =
        (1 - C k (ε k)) / m k
    rw [← read0 k, ← add_div, sub_add_sub_cancel]

end C201.AppendixB.StationaryExp
