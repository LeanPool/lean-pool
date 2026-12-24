/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.StationaryCellExpReadback
public import LeanPool.TwoHarmonicPrice.CellNoiseFrontier

/-! # The two positive-noise moment limits on the native stationary path laws -/
@[expose] public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped NNReal BoundedContinuousFunction Topology ComplexConjugate ContDiff

namespace C201.AppendixB.StationaryExp

theorem phase_int_of_nat (n : ℕ) (t : ℝ) : CellEnergy.phase (n : ℤ) t = Cell.phase n t := by
  simp [CellEnergy.phase, Cell.phase]

theorem phase_int_neg (n : ℕ) (t : ℝ) :
    CellEnergy.phase (n : ℤ) (-t) = conj (Cell.phase n t) := by
  rw [phase_int_of_nat]
  unfold Cell.phase
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, mul_neg, Complex.ofReal_neg]
  ring

/-- A true bounded continuous density on the original hidden circle. -/
def circleDensityOfPeriodic {L : ℝ} {ρ : ℝ → ℝ} (ρc : Continuous ρ) (ρper : Periodic ρ L)
    {lo hi : ℝ} (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x) (ρhi : ∀ x, ρ x ≤ hi) :
    AddCircle L →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup ρper.lift
    (isQuotientMap_quotient_mk'.continuous_iff.mpr ρc) hi
    (fun y => by
      refine Quotient.inductionOn' y fun x => ?_
      change ‖ρ x‖ ≤ hi
      rw [Real.norm_eq_abs, abs_of_nonneg (lo_pos.le.trans (ρlo x))]
      exact ρhi x)

@[simp]
theorem circleDensityOfPeriodic_coe {L : ℝ} {ρ : ℝ → ℝ} (ρc : Continuous ρ)
    (ρper : Periodic ρ L) {lo hi : ℝ} (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x)
    (ρhi : ∀ x, ρ x ≤ hi) (y : ℝ) :
    circleDensityOfPeriodic ρc ρper lo_pos ρlo ρhi (y : AddCircle L) = ρ y :=
  rfl

theorem circleDensityOfPeriodic_lower {L : ℝ} {ρ : ℝ → ℝ} (ρc : Continuous ρ)
    (ρper : Periodic ρ L) {lo hi : ℝ} (lo_pos : 0 < lo) (ρlo : ∀ x, lo ≤ ρ x)
    (ρhi : ∀ x, ρ x ≤ hi) (y : AddCircle L) :
    lo ≤ circleDensityOfPeriodic ρc ρper lo_pos ρlo ρhi y :=
  Quotient.inductionOn' y ρlo

/-- The output uses exactly the established analytic observable, including its
real part, initial density normalization, and sign of the complex twist. -/
theorem stationaryCorrelation_eq_smoothObservable (L b m eps : ℝ) [hL : Fact (0 < L)]
    (hm : 0 < m) (he : 0 ≤ eps) (d : AddCircle L →ᵇ ℝ) {lo : ℝ} (lo_pos : 0 < lo)
    (dlo : ∀ x, lo ≤ d x) {ρ : ℝ → ℝ} (ρc : Continuous ρ)
    (ρread : ∀ y : ℝ, d (y : AddCircle L) = ρ y) (hmass : (∫ y in 0..L, ρ y) = L) (n : ℕ)
    {f p : ℝ → ℂ}
    (solves :
      CellEnergy.Solves m b (fun t => ρ t + eps * (n : ℝ) ^ 2) (fun t => ρ t • Cell.phase n t)
        L f p)
    (ft : f L = Cell.phase n L * f 0) (pt : p L = Cell.phase n L * p 0) :
    nativeStationaryCorrelation L d lo_pos dlo b m eps (n : ℤ) =
      (SmoothCell.observable n L ρ f).re := by
  have mass : (∫ y in 0..L, d (y : AddCircle L)) = L := by simpa only [ρread] using hmass
  have native :=
    stationaryCorrelation_eq_closedCell L b m eps hm he d lo_pos dlo mass (n : ℤ) (f := f)
      (p := p)
  have nativeS :
    CellEnergy.Solves m b (fun t => d (t : AddCircle L) + eps * ((n : ℤ) : ℝ) ^ 2)
      (fun t => d (t : AddCircle L) • CellEnergy.phase (n : ℤ) t) L f p :=
    by simpa only [ρread, phase_int_of_nat, Int.cast_natCast] using solves
  rw [native nativeS (by simpa only [phase_int_of_nat] using ft)
      (by simpa only [phase_int_of_nat] using pt),
    SmoothCell.observable]
  let g (t : ℝ) := ρ t • (f t * conj (Cell.phase n t))
  have fc : ContinuousOn f (Icc 0 L) := fun t ht => (solves.1 t ht).continuousWithinAt
  have pc : Continuous (Cell.phase n) := by unfold Cell.phase; fun_prop
  have gc : ContinuousOn g (Icc 0 L) :=
    ρc.continuousOn.smul (fc.mul (Complex.continuous_conj.comp pc).continuousOn)
  have gI : IntervalIntegrable g volume 0 L := gc.intervalIntegrable_of_Icc hL.out.le
  have reInt := Complex.reCLM.intervalIntegral_comp_comm gI
  have mulRe : ((L : ℂ)⁻¹ * (∫ t in 0..L, g t)).re = L⁻¹ * (∫ t in 0..L, g t).re := by
    rw [← Complex.ofReal_inv]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  change
    (1 / L) * (∫ y in 0..L, d (y : AddCircle L) * (f y * CellEnergy.phase (n : ℤ) (-y)).re) =
      ((L : ℂ)⁻¹ * (∫ t in 0..L, g t)).re
  rw [mulRe, one_div]
  change _ = L⁻¹ * Complex.reCLM (∫ t in 0..L, g t)
  rw [← reInt]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  change
    d (t : AddCircle L) * (f t * CellEnergy.phase (n : ℤ) (-t)).re =
      (ρ t • (f t * conj (Cell.phase n t))).re
  rw [ρread, phase_int_neg, Complex.real_smul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Simultaneous limits for the two actual stationary-law Exp(1) moments
of smooth positive-noise cells, with the checked coefficient normalizations. -/
theorem stationary_positive_noise_cell_frontier_diagonal {L u : ℝ} [hL : Fact (0 < L)]
    (hu : 0 ≤ u) {m : ℕ → ℝ} (hm : ∀ k, 0 < m k) (hm0 : Tendsto m atTop (𝓝 0)) :
    ∃ (ρ : ℕ → ℝ → ℝ) (ε : ℕ → ℝ) (d : ℕ → AddCircle L →ᵇ ℝ) (lo : ℕ → ℝ) (lp : ∀ k, 0 < lo k)
      (dl : ∀ k x, lo k ≤ d k x),
      (∀ k,
          ContDiff ℝ ∞ (ρ k) ∧
            Periodic (ρ k) L ∧
              (∫ t in 0..L, ρ k t) = L ∧
                0 < ε k ∧
                  ε k ≤ (m k) ^ 2 ∧
                    (∀ x : ℝ, d k (x : AddCircle L) = ρ k x) ∧
                      (∀ t,
                          0 < ρ k t ∧ (Cell.tiltedCellMobility (ρ k t) (m k) (ε k)).PosDef) ∧
                        SmoothCell.visibleMean L (m k) (ε k) (ρ k) = m k + ε k) ∧
        (∀ k,
            TorusLiftedStationary (upperCellPeriod L)
              (nativeUpperCellTimeChangedTrajectoryLaw L (d k) (lp k) (dl k)
                (Cell.drift (m k) L u) (m k) (ε k))) ∧
          Tendsto
              (fun k =>
                SmoothCell.coefficientEntropy L (m k) (ε k) (Cell.drift (m k) L u) (ρ k) /
                  SmoothCell.visibleMean L (m k) (ε k) (ρ k))
              atTop (𝓝 (frontierEnergy L u)) ∧
            ∀ n : ℕ,
              n = 1 ∨ n = 2 →
                Tendsto
                  (fun k =>
                    (1 -
                        nativeStationaryCorrelation L (d k) (lp k) (dl k)
                          (Cell.drift (m k) L u) (m k) (ε k) (n : ℤ)) /
                      SmoothCell.visibleMean L (m k) (ε k) (ρ k))
                  atTop (𝓝 (frontierMoment n L u)) := by
  obtain ⟨ρ, ε, f, p, hρ, hE, hn⟩ :=
    SmoothCell.positive_noise_cell_frontier_diagonal hL.out hu hm hm0
  have data (k : ℕ) :=
    Quasiperiodic.density_bounds hL.out (hρ k).1.continuous (hρ k).2.1
      (fun t _ => ((hρ k).2.2.2.2.2.1 t).1)
  choose lo hi lp rlo rhi using data
  let d (k : ℕ) :=
    circleDensityOfPeriodic (hρ k).1.continuous (hρ k).2.1 (lp k) (rlo k) (rhi k)
  have read (k : ℕ) (x : ℝ) : d k (x : AddCircle L) = ρ k x := rfl
  have dl (k : ℕ) (x : AddCircle L) : lo k ≤ d k x :=
    circleDensityOfPeriodic_lower _ _ _ _ _ x
  refine ⟨ρ, ε, d, lo, lp, dl, ?_, ?_, hE, ?_⟩
  · intro k
    rcases hρ k with ⟨hc, hper, hmass, he, hbound, hp, hmean⟩
    exact ⟨hc, hper, hmass, he, hbound, read k, hp, hmean⟩
  · intro k
    exact
      nativeUpperCellTimeChangedTrajectoryLaw_stationary L (d k) (lp k) (dl k)
        (Cell.drift (m k) L u) (m k) (ε k)
  · intro n hmode
    have h (k : ℕ) :
      nativeStationaryCorrelation L (d k) (lp k) (dl k) (Cell.drift (m k) L u) (m k) (ε k)
          (n : ℤ) =
        (SmoothCell.observable n L (ρ k) (f k n)).re := by
      rcases hρ k with ⟨hc, _, hmass, he, _, _, _⟩
      rcases (hn n hmode).1 k with ⟨hs, hft, hpt⟩
      exact
        stationaryCorrelation_eq_smoothObservable L (Cell.drift (m k) L u) (m k) (ε k) (hm k)
          he.le (d k) (lp k) (dl k) hc.continuous (read k) hmass n hs hft hpt
    simpa only [h] using (hn n hmode).2

end C201.AppendixB.StationaryExp
