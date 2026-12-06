/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.WindowLpTransport
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.Approximation
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.PolynomialGrowth
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.SmoothVersion.GaussianVariance
public import LeanPool.DynamicalPhi43.Phi43.ClassicalSolution.PeriodiseSupport
public import LeanPool.DynamicalPhi43.Phi43.RegularisedNoise.Combined
import LeanPool.DynamicalPhi43.Phi43.Stochastic.StochasticHeatConvergenceWindowIdentification

/-!
# The smooth modification for a periodised mollifier

This module assembles the finite-window Fourier certificates into Armstrong's Lemma 4.1 (W2),
using the regularised-noise predicate from Definition 2.4 of his statement. The proof constructs
the smooth version by patching the Fourier expansions on a countable family of time windows.
-/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped BigOperators ComplexConjugate ENNReal Topology

namespace RegularityStructures.Phi43

private theorem smoothVersion_window_measure_ne_top {a b : ℝ} (_hab : a < b) :
    (volume : Measure SpaceTime) (windowInterval a b) ≠ (⊤ : ENNReal) := by
  have hcompact : IsCompact (Icc a b ×ˢ (Set.univ : Set Torus3)) :=
    isCompact_Icc.prod isCompact_univ
  have hfinite : (volume : Measure SpaceTime)
      (Icc a b ×ˢ (Set.univ : Set Torus3)) < (⊤ : ENNReal) :=
    hcompact.measure_lt_top
  apply (lt_of_le_of_lt (measure_mono (μ := (volume : Measure SpaceTime)) ?_) hfinite).ne
  exact Set.prod_mono Ioc_subset_Icc_self subset_rfl

private theorem smoothVersion_windowPhysicalMode_abs_le {a b : ℝ} (_hab : a < b)
    (i : Sum WindowFrequency WindowFrequency) (w : SpaceTime) :
    |smoothVersionWindowPhysicalMode a b i w| ≤ 1 := by
  cases i with
  | inl k =>
      simp only [smoothVersionWindowPhysicalMode]
      unfold windowFourierRealTestMode
      by_cases hw : w ∈ windowInterval a b
      · rw [Set.indicator_of_mem hw]
        unfold windowFourierRealModeShift
        exact (Complex.abs_re_le_norm (windowFourierModeShift a b k w)).trans_eq
          (norm_windowFourierModeShift k w)
      · simp [hw]
  | inr k =>
      simp only [smoothVersionWindowPhysicalMode]
      unfold windowFourierImagTestMode
      by_cases hw : w ∈ windowInterval a b
      · rw [Set.indicator_of_mem hw]
        unfold windowFourierImagModeShift
        exact (Complex.abs_im_le_norm (windowFourierModeShift a b k w)).trans_eq
          (norm_windowFourierModeShift k w)
      · simp [hw]

private theorem smoothVersion_windowPhysicalMode_integral_sq_le {a b : ℝ} (hab : a < b)
    (i : Sum WindowFrequency WindowFrequency) :
    ∫ w, smoothVersionWindowPhysicalMode a b i w *
      smoothVersionWindowPhysicalMode a b i w ≤
        ENNReal.toReal ((volume : Measure SpaceTime) (windowInterval a b)) := by
  have hmeas : MeasurableSet (windowInterval a b) :=
    measurableSet_Ioc.prod MeasurableSet.univ
  have hupper : Integrable ((windowInterval a b).indicator
      (fun _ : SpaceTime => (1 : ℝ))) := by
    exact (integrableOn_const (μ := (volume : Measure SpaceTime))
      (smoothVersion_window_measure_ne_top hab)).integrable_indicator hmeas
  have hlower : Integrable (fun w => smoothVersionWindowPhysicalMode a b i w *
      smoothVersionWindowPhysicalMode a b i w) := by
    cases i with
    | inl k =>
        exact (memLp_windowFourierRealTestMode hab k).integrable_mul
          (memLp_windowFourierRealTestMode hab k)
    | inr k =>
        exact (memLp_windowFourierImagTestMode hab k).integrable_mul
          (memLp_windowFourierImagTestMode hab k)
  have hmono : ∫ w, smoothVersionWindowPhysicalMode a b i w *
      smoothVersionWindowPhysicalMode a b i w ≤
        ∫ w, (windowInterval a b).indicator (fun _ : SpaceTime => (1 : ℝ)) w := by
    apply integral_mono_ae hlower hupper
    filter_upwards [] with w
    by_cases hw : w ∈ windowInterval a b
    · cases i with
      | inl k =>
          simp only [smoothVersionWindowPhysicalMode]
          rw [Set.indicator_of_mem hw]
          have h := smoothVersion_windowPhysicalMode_abs_le hab (Sum.inl k) w
          have hsq := (sq_le_one_iff_abs_le_one _).2 h
          simpa only [pow_two, smoothVersionWindowPhysicalMode] using hsq
      | inr k =>
          simp only [smoothVersionWindowPhysicalMode]
          rw [Set.indicator_of_mem hw]
          have h := smoothVersion_windowPhysicalMode_abs_le hab (Sum.inr k) w
          have hsq := (sq_le_one_iff_abs_le_one _).2 h
          simpa only [pow_two, smoothVersionWindowPhysicalMode] using hsq
    · cases i <;>
        simp [smoothVersionWindowPhysicalMode, windowFourierRealTestMode,
          windowFourierImagTestMode, hw]
  change (∫ w, smoothVersionWindowPhysicalMode a b i w *
      smoothVersionWindowPhysicalMode a b i w) ≤
      ∫ w, (windowInterval a b).indicator (1 : SpaceTime → ℝ) w at hmono
  rw [integral_indicator_one hmeas] at hmono
  simpa [Measure.real] using hmono

theorem regularisedNoise_exists_unique {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (W : (SpaceTime → ℝ) → Ω → ℝ) (hW : IsWhiteNoise P W)
    (rho : ℝ × (Fin 3 → ℝ) → ℝ) (hρ : IsMollifier rho) {eps : ℝ}
    (hε : eps ∈ Ioc (0 : ℝ) 1) :
    (∃ xi, IsRegularisedNoise P W rho eps xi) ∧
      (∀ xi xi', IsRegularisedNoise P W rho eps xi →
        IsRegularisedNoise P W rho eps xi' → ∀ᵐ ω ∂P, xi ω = xi' ω) ∧
      ∀ xi, IsRegularisedNoise P W rho eps xi →
        Measurable fun p : Ω × SpaceTime => xi p.1 p.2 := by
  have hPhi : IsSmoothOnSpaceTime (periodise rho eps) :=
    isSmoothOnSpaceTime_periodise rho hρ hε.1
  obtain ⟨R₀, hR₀⟩ := timeSupport_periodise rho hρ hε.1
  let R : ℝ := max R₀ 0
  have hRnonneg : 0 ≤ R := by
    exact le_max_right _ _
  have hR : ∀ z : SpaceTime, R < |z.1| → periodise rho eps z = 0 := by
    intro z hz
    exact hR₀ z (lt_of_le_of_lt (le_max_left _ _) hz)
  let N : ℕ → ℝ := fun n => (n : ℝ) + 1
  let a : ℕ → ℝ := fun n => -N n - R - 1
  let b : ℕ → ℝ := fun n => N n + R + 1
  let U : ℕ → Set SpaceTime := fun n => {z | |z.1| < (n : ℝ)}
  let e : ℕ → Sum WindowFrequency WindowFrequency → SpaceTime → ℝ :=
    fun n i => smoothVersionWindowPhysicalMode (a n) (b n) i
  let f : ℕ → Sum WindowFrequency WindowFrequency → SpaceTime → ℝ :=
    fun n i z => smoothVersionWindowSeriesTerm (periodise rho eps) (a n) (b n) i z
  let X : ℕ → Sum WindowFrequency WindowFrequency → Ω → ℝ :=
    fun n i w => W (e n i) w
  let Y : SpaceTime → Ω → ℝ :=
    fun z w => W (fun q => periodise rho eps (z - q)) w
  let B : Sum WindowFrequency WindowFrequency → ℝ := fun i =>
    smoothVersionFrequencyNormSq (match i with
      | Sum.inl k => k
      | Sum.inr k => k) ^ 3
  have hab : ∀ n, a n < b n := by
    intro n
    dsimp [a, b, N]
    nlinarith [hRnonneg]
  have hN : ∀ n, 0 < N n := by
    intro n
    dsimp [N]
    positivity
  have he : ∀ n i, MemLp (e n i) 2 (volume : Measure SpaceTime) := by
    intro n i
    cases i with
    | inl k => exact memLp_windowFourierRealTestMode (hab n) k
    | inr k => exact memLp_windowFourierImagTestMode (hab n) k
  have hXmeas : ∀ n i, Measurable (X n i) := by
    intro n i
    exact hW.1 (e n i) (he n i)
  have hBpos : ∀ i, 0 < B i := by
    intro i
    cases i <;> dsimp [B, smoothVersionFrequencyNormSq]
    all_goals positivity
  have hbase : Summable (fun k : WindowFrequency =>
      (smoothVersionFrequencyNormSq k ^ 6)⁻¹) := by
    simpa [smoothVersionFrequencyNormSq] using
      (summable_smoothVersion_inv_one_add_normSq_pow (d := 4) (r := 6) (by norm_num))
  have hBsum : Summable (fun i : Sum WindowFrequency WindowFrequency =>
      (B i)⁻¹ ^ 2) := by
    refine Summable.sum (fun i : Sum WindowFrequency WindowFrequency => (B i)⁻¹ ^ 2) ?_ ?_
    · apply hbase.congr
      intro k
      dsimp [B]
      rw [inv_pow, ← pow_mul]
    · apply hbase.congr
      intro k
      dsimp [B]
      rw [inv_pow, ← pow_mul]
  let V : ℕ → ℝ := fun n => ENNReal.toReal
    ((volume : Measure SpaceTime) (windowInterval (a n) (b n)))
  have hVnonneg : ∀ n, 0 ≤ V n := by
    intro n
    dsimp [V]
    exact ENNReal.toReal_nonneg
  have hvariance : ∀ n i, ∫ z, e n i z * e n i z ≤ V n := by
    intro n i
    simpa [e, V] using (smoothVersion_windowPhysicalMode_integral_sq_le (hab n) i)
  have hBsumV : ∀ n, (∑' i, ENNReal.ofReal ((B i)⁻¹ ^ 2 * V n)) ≠ (⊤ : ENNReal) := by
    intro n
    have hs : Summable (fun i : Sum WindowFrequency WindowFrequency =>
        (B i)⁻¹ ^ 2 * V n) := by
      simpa [mul_comm] using hBsum.mul_left (V n)
    exact hs.tsum_ofReal_ne_top
  let Gₙ : ℕ → Set Ω := fun n => ⋃ m : ℕ, ⋂ i,
    {w | |X n i w| ≤ (m : ℝ) * B i}
  have hGₙ_meas : ∀ n, MeasurableSet (Gₙ n) := by
    intro n
    apply MeasurableSet.iUnion
    intro m
    apply MeasurableSet.iInter
    intro i
    simpa [B, Real.norm_eq_abs] using
      measurableSet_le (hXmeas n i).norm (measurable_const.mul measurable_const)
  have hGₙ_ae : ∀ n, ∀ᵐ w ∂P, w ∈ Gₙ n := by
    intro n
    have hgrowth₀ := whiteNoise_ae_eventually_bound_of_integral_sq_le hW
      (he n) (hvariance n) B hBpos (hBsumV n)
    have hgrowth := ae_exists_mul_bound_of_ae_eventually_le hBpos hgrowth₀
    filter_upwards [hgrowth] with w hw
    rcases hw with ⟨C, hC, hbound⟩
    obtain ⟨m, hm⟩ := exists_nat_ge C
    refine Set.mem_iUnion.mpr ⟨m, ?_⟩
    refine Set.mem_iInter.mpr fun i => ?_
    exact (hbound i).trans (mul_le_mul_of_nonneg_right hm (le_of_lt (hBpos i)))
  let G : Set Ω := ⋂ n, Gₙ n
  have hG : MeasurableSet G := by
    apply MeasurableSet.iInter
    intro n
    exact hGₙ_meas n
  have hGae : ∀ᵐ w ∂P, w ∈ G := by
    have hAll : ∀ᵐ w ∂P, ∀ n, w ∈ Gₙ n := ae_all_iff.2 fun n => hGₙ_ae n
    simpa [G] using hAll
  have hU_open : ∀ n, IsOpen (U n) := by
    intro n
    dsimp [U]
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hU_cover : ⋃ n, U n = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    obtain ⟨n, hn⟩ := exists_nat_gt |z.1|
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  have hX : ∀ n i, Measurable (X n i) := hXmeas
  have hSmooth : ∀ n w, w ∈ G → IsSmoothOnSpaceTime
      (fun z => ∑' i, X n i w * f n i z) := by
    intro n w hw
    have hwn : w ∈ Gₙ n := Set.mem_iInter.mp hw n
    rcases Set.mem_iUnion.mp hwn with ⟨m, hm⟩
    have hbound : ∀ i, |X n i w| ≤ (m : ℝ) *
        smoothVersionFrequencyNormSq (match i with
          | Sum.inl k => k
          | Sum.inr k => k) ^ 3 := by
      intro i
      simpa [B] using (Set.mem_iInter.mp hm i)
    have hsm := isSmoothOnSpaceTime_tsum_smoothVersionWindowSeries_of_polynomial_growth
      (Phi := periodise rho eps) hPhi hR hRnonneg (hN n)
      (a := a n) (b := b n) (by simp [a]) (by simp [b])
      (by dsimp [a, b]; nlinarith [hN n, hRnonneg]) (X := fun i => X n i w)
      (p := 3) (C₀ := (m : ℝ)) (by exact_mod_cast (Nat.zero_le m)) hbound
    simpa [X, f, e] using hsm
  have hEq : ∀ n z, z ∈ U n →
      (fun w => ∑' i, X n i w * f n i z) =ᵐ[P] Y z := by
    intro n z hzn
    have hz : |z.1| < N n := by
      dsimp [U, N] at hzn ⊢
      exact lt_trans hzn (by norm_num)
    have hseries := whiteNoise_fixedWindowSeries_eq_ae hW hPhi hR hRnonneg
      (a := a n) (b := b n) (by simp [a]) (by simp [b]) hz
    simpa only [X, f, e, Y, mul_comm] using hseries
  obtain ⟨xi, hxi_smooth, hxi_eq⟩ :=
    exists_smoothVersion_of_windowed_series_certificate_patched
      hU_open hU_cover hG hGae hX hSmooth hEq
  have hversion : ∃ xi : Ω → SpaceTime → ℝ,
      (∀ w, IsSmoothOnSpaceTime (xi w)) ∧
        ∀ z, Measurable (fun w => xi w z) ∧
          (fun w => xi w z) =ᵐ[P] W (fun w => periodise rho eps (z - w)) :=
    ⟨xi, hxi_smooth, by
      intro z
      simpa [Y] using hxi_eq z⟩
  exact regularisedNoise_exists_unique_of_smoothVersion P W rho eps hversion

end RegularityStructures.Phi43

end
