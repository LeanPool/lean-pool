/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Talbot.Spatial
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # A quantitative committed-tick Talbot limit -/

@[expose] public section

open LeanDirac C19SpeedLimit C19Wigner Filter Set
open scoped Topology

namespace C19Talbot
noncomputable section

/-- Cosine of the centered phase as a function of the native squared rate. -/
def phaseCosine (h K : ℝ) : ℝ := 1 - h^2*K/2

/-- Slope of the centered frequency on the stable branch. -/
def frequencySlope (h K : ℝ) : ℝ :=
  h / (2 * Real.sqrt (1 - phaseCosine h K^2))

private theorem phaseCosine_derivative (h K : ℝ) :
    HasDerivAt (phaseCosine h) (-(h^2/2)) K := by
  unfold phaseCosine
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id K).const_mul (h^2)).div_const (2 : ℝ)).const_sub 1

theorem frequencySlope_hasDerivAt {h K : ℝ} (hh : 0 < h)
    (hlo : -1 < phaseCosine h K) (hhi : phaseCosine h K < 1) :
    HasDerivAt (frequency h) (frequencySlope h K) K := by
  have hd := ((Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp K
    (phaseCosine_derivative h K)).div_const h
  have hrad : 0 < 1 - phaseCosine h K^2 := by
    nlinarith [mul_pos (show 0 < 1 + phaseCosine h K by linarith) (sub_pos.2 hhi)]
  convert hd using 1
  · rfl
  unfold frequencySlope
  field_simp [hh.ne', (Real.sqrt_pos.2 hrad).ne']

private theorem stable_rest_cosine {h : ℝ} (hs : StableBand h) :
    -1 < phaseCosine h 361 ∧ phaseCosine h 361 < 1 := by
  have hsmall := (mul_le_mul_of_nonneg_left (by norm_num : (361 : ℝ) ≤ 425)
    (sq_nonneg h)).trans_lt hs.2
  have hpos := mul_pos (sq_pos_of_pos hs.1) (by norm_num : (0 : ℝ) < 361)
  unfold phaseCosine
  constructor <;> linarith

private theorem frequencySlope_differentiableAt_rest {h : ℝ} (hs : StableBand h) :
    DifferentiableAt ℝ (frequencySlope h) 361 := by
  obtain ⟨hlo, hhi⟩ := stable_rest_cosine hs
  have hrad : 0 < 1 - phaseCosine h 361^2 := by
    nlinarith [mul_pos (show 0 < 1 + phaseCosine h 361 by linarith) (sub_pos.2 hhi)]
  have hc := (phaseCosine_derivative h 361).differentiableAt
  have hd := (hc.pow 2).const_sub 1
  have hz := (Real.hasDerivAt_sqrt hrad.ne').differentiableAt.comp 361 hd
  exact DifferentiableAt.div (differentiableAt_const h) (hz.const_mul 2)
    (mul_ne_zero (by norm_num) (Real.sqrt_pos.2 hrad).ne')

/-- A fixed native timestep determines the frequency curvature cap.
The added unit bounds the local derivative remainder. -/
def temporalCap (h : ℝ) : ℝ := |deriv (frequencySlope h) 361| + 1

theorem temporalCap_nonneg (h : ℝ) : 0 ≤ temporalCap h :=
  add_nonneg (abs_nonneg _) zero_le_one

/-- The native rest-subtracted frequency has a quadratic remainder in
the native squared-rate increment. The prefactor is independent of the
packet, the time horizon, and the spatial grid. -/
theorem native_frequency_remainder {h : ℝ} (hs : StableBand h) :
    ∃ δ > 0, ∀ Q : ℝ, 0 ≤ Q → Q < δ →
      |frequency h (361+Q) - frequency h 361 - restSlope h * Q| ≤ temporalCap h * Q^2 := by
  obtain ⟨hlo, hhi⟩ := stable_rest_cosine hs
  have hc := (phaseCosine_derivative h 361).continuousAt
  have hcl := continuousAt_const.eventually_lt hc hlo
  have hch := hc.eventually_lt continuousAt_const hhi
  have hlocal := ((frequencySlope_differentiableAt_rest hs).hasDerivAt.isLittleO.bound
    (by norm_num : (0 : ℝ) < 1))
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.mp (hcl.and (hch.and hlocal))
  refine ⟨δ, hδ, ?_⟩
  intro Q hQ hsmall
  rcases eq_or_lt_of_le hQ with rfl | hQpos
  · simp
  have hball (K : ℝ) (hK : K ∈ Icc (361 : ℝ) (361+Q)) : dist K 361 < δ := by
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hK.1)]
    linarith [hK.2]
  have hderiv (K : ℝ) (hK : K ∈ Icc (361 : ℝ) (361+Q)) :
      HasDerivAt (frequency h) (frequencySlope h K) K :=
    frequencySlope_hasDerivAt hs.1 (hb (hball K hK)).1 (hb (hball K hK)).2.1
  obtain ⟨K, hK, hmean⟩ := exists_hasDerivAt_eq_slope (frequency h) (frequencySlope h)
    (show (361 : ℝ) < 361+Q by linarith)
    (fun K hK => (hderiv K hK).continuousAt.continuousWithinAt)
    (fun K hK => hderiv K (Ioo_subset_Icc_self hK))
  have hlink : frequency h (361+Q) - frequency h 361 = frequencySlope h K * Q := by
    rw [show (361 : ℝ)+Q-361 = Q by ring] at hmean
    exact (eq_div_iff hQpos.ne').mp hmean |>.symm
  have herr := (hb (hball K (Ioo_subset_Icc_self hK))).2.2
  change ‖frequencySlope h K - frequencySlope h 361 -
    (K-361) • deriv (frequencySlope h) 361‖ ≤ 1 * ‖K-361‖ at herr
  simp only [Real.norm_eq_abs, smul_eq_mul, one_mul] at herr
  have hslope : |frequencySlope h K - frequencySlope h 361| ≤ temporalCap h * |K-361| := by
    refine le_trans ?_ (add_le_add herr (le_refl (|(K-361) * deriv (frequencySlope h) 361|)))
      |>.trans_eq ?_
    · convert abs_add_le (frequencySlope h K - frequencySlope h 361 -
        (K-361)*deriv (frequencySlope h) 361) ((K-361)*deriv (frequencySlope h) 361) using 2; ring
    · rw [abs_mul, temporalCap]
      ring
  rw [hlink, ← show frequencySlope h 361 = restSlope h from rfl,
    ← sub_mul, abs_mul, abs_of_nonneg hQ, pow_two, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right (hslope.trans ?_) hQ
  apply mul_le_mul_of_nonneg_left _ (temporalCap_nonneg h)
  rw [abs_of_nonneg (sub_nonneg.2 hK.1.le)]
  linarith [hK.2]

/-- The spatial fourth-order cap uses the proved C19 remainder theorem. -/
def spatialCap (p : LatticeMomentum) : ℝ := 40 * (‖p‖ + 1)^4

/-- Upper bound on the C19 transport symbol divided by the grid scale squared
when the scale is at most one. -/
def transportCap (p : LatticeMomentum) : ℝ := 12 * momentumSq p + spatialCap p

theorem native_spatial_remainder (ε : ℝ) (p : LatticeMomentum)
    (hs : 2 * (|ε| * (‖p‖ + 1)) ≤ 1) :
    |c19TransportSymbol (fun i => ε*p i) - ε^2 * (12 * momentumSq p)| ≤ spatialCap p * ε^4 := by
  have hb (i : Fin 3) : |ε*p i| ≤ |ε| *(‖p‖ + 1) := by
    rw [abs_mul]
    have hi : |p i| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
    exact mul_le_mul_of_nonneg_left (hi.trans (by linarith)) (abs_nonneg _)
  have hq : c19QuadraticSymbol (fun i => ε*p i) = ε^2 * (12 * momentumSq p) := by
    unfold c19QuadraticSymbol momentumSq
    simp [Fin.sum_univ_three, mul_pow]
    ring
  rw [c19_symbol_exact_quadratic_plus_remainder, hq, add_sub_cancel_left]
  refine (c19_spatial_remainder_bound _ _ (by positivity) hb hs).trans_eq ?_
  unfold spatialCap
  rw [mul_pow, (show Even (4 : ℕ) by decide).pow_abs]
  ring

/-- Modewise coefficient for the slow-time, second-order grid error. -/
def scaledRateCap (h : ℝ) (p : LatticeMomentum) : ℝ :=
  temporalCap h * transportCap p^2 + |restSlope h| * spatialCap p

theorem scaledRateCap_nonneg (h : ℝ) (p : LatticeMomentum) : 0 ≤ scaledRateCap h p :=
  add_nonneg (mul_nonneg (temporalCap_nonneg h) (sq_nonneg _))
    (mul_nonneg (abs_nonneg _) (by unfold spatialCap; positivity))

/-- The difference between the actual native mode rate and its quadratic
limit is at most an explicit constant times the squared grid scale. -/
theorem scaledRate_quadratic_error {h : ℝ} (hs : StableBand h) (p : LatticeMomentum) :
    ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      |scaledRate h ε p - limitRate h p| ≤ scaledRateCap h p * ε^2 := by
  let Q (ε : ℝ) := c19TransportSymbol (fun i => ε*p i)
  obtain ⟨δ, hδ, hb⟩ := native_frequency_remainder hs
  have hR : 0 < ‖p‖ + 1 := by positivity
  have hC : 0 < transportCap p := by
    have hp : 0 ≤ momentumSq p := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    unfold transportCap spatialCap
    positivity
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      |ε| < min (1/(2*(‖p‖ + 1))) (min 1 (Real.sqrt (δ / transportCap p))) := by
    apply nhdsWithin_le_nhds
    exact continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by
        rw [abs_zero]
        exact lt_min (by positivity) (lt_min zero_lt_one (Real.sqrt_pos.2 (div_pos hδ hC))))
  filter_upwards [hsmall, show ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 from self_mem_nhdsWithin]
    with ε hε hn
  have hε1 := (lt_min_iff.mp (lt_min_iff.mp hε).2).1
  have hεR := (lt_div_iff₀ (by positivity : 0 < 2*(‖p‖ + 1))).mp (lt_min_iff.mp hε).1
  have hεd := (lt_min_iff.mp (lt_min_iff.mp hε).2).2
  have hRbound : 2 * (|ε| * (‖p‖ + 1)) ≤ 1 := by
    calc
      _ = |ε| * (2 * (‖p‖ + 1)) := by ring
      _ ≤ _ := hεR.le
  have hrad := native_spatial_remainder ε p hRbound
  have hpow : ε^4 ≤ ε^2 := by
    have e2 := abs_lt.mp hε1
    nlinarith only [sq_nonneg ε, mul_nonneg (sq_nonneg ε)
      (show 0 ≤ 1 - ε^2 by nlinarith [mul_pos (sub_pos.2 e2.2) (show 0 < 1+ε by linarith [e2.1])])]
  have hsp : 0 ≤ spatialCap p := by unfold spatialCap; positivity
  have hQ : 0 ≤ Q ε := c19_transport_symbol_nonnegative _
  have hBound : Q ε ≤ transportCap p * ε^2 := by
    have ha := (abs_le.mp hrad).2
    change Q ε - _ ≤ _ at ha
    unfold transportCap
    nlinarith only [ha, mul_le_mul_of_nonneg_left hpow hsp]
  have hLt : Q ε < δ := by
    have hsq := Real.sq_sqrt (div_nonneg hδ.le hC.le)
    have hx := mul_pos (sub_pos.2 hεd)
      (add_pos_of_nonneg_of_pos (abs_nonneg ε) (Real.sqrt_pos.2 (div_pos hδ hC)))
    rw [show (Real.sqrt (δ/transportCap p) - |ε|) *
        (|ε| + Real.sqrt (δ/transportCap p)) =
        Real.sqrt (δ/transportCap p)^2 - |ε|^2 by ring, hsq, sq_abs] at hx
    have hd := (lt_div_iff₀ hC).mp (sub_pos.mp hx)
    exact hBound.trans_lt (by linarith only [hd, mul_comm (transportCap p) (ε^2)])
  have hf := hb (Q ε) hQ hLt
  have hsqBound : Q ε^2 ≤ transportCap p^2 * ε^4 := by
    calc
      _ ≤ (transportCap p * ε^2)^2 := by gcongr
      _ = _ := by ring
  have hr : scaledRate h ε p - limitRate h p =
      ((frequency h (361+Q ε) - frequency h 361 - restSlope h * Q ε) +
        restSlope h * (Q ε - ε^2 * (12 * momentumSq p))) / ε^2 := by
    unfold scaledRate limitRate kineticCoefficient nativeRate Q
    field_simp [hn]
    ring
  rw [hr, abs_div, abs_of_nonneg (sq_nonneg ε)]
  apply (div_le_iff₀ (sq_pos_of_ne_zero hn)).2
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  calc
    _ ≤ temporalCap h * (transportCap p^2 * ε^4) +
        |restSlope h| * (spatialCap p * ε^4) :=
      add_le_add (hf.trans (mul_le_mul_of_nonneg_left hsqBound (temporalCap_nonneg _)))
        (mul_le_mul_of_nonneg_left hrad (abs_nonneg _))
    _ = _ := by unfold scaledRateCap; ring

variable {ι : Type*} [Fintype ι]

/-- One packet-wide coefficient, with dispersion and tick-floor error
both counted. The site, observation time, and grid do not enter it. -/
def packetRateCap (h T : ℝ) (m : ι → IntegerMode) (a : ι → ℂ) : ℝ :=
  ∑ i, ‖a i‖ * (T * scaledRateCap h (realMode (m i)) + h * |limitRate h (realMode (m i))|)

omit [Fintype ι] in
private theorem eventually_all_modes [Finite ι] {h : ℝ} (hs : StableBand h) (m : ι → IntegerMode) :
    ∀ᶠ L : ℕ in atTop, ∀ i : ι, |scaledRate h (gridSpacing L) (realMode (m i)) -
      limitRate h (realMode (m i))| ≤ scaledRateCap h (realMode (m i)) * gridSpacing L^2 := by
  have hz : Tendsto gridSpacing atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hg : Tendsto gridSpacing atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hz, ?_⟩
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with L hL
    have : NeZero L := ⟨by omega⟩
    exact (gridSpacing_pos L).ne'
  let _ := Fintype.ofFinite ι
  exact Filter.eventually_all.mpr fun i =>
    hg.eventually (scaledRate_quadratic_error hs (realMode (m i)))

/-- On every sufficiently fine grid, the complete wavefunction error is
bounded by an explicit coefficient times the squared grid spacing,
uniformly at all sites and slow times in the requested interval. -/
theorem spatialEnvelope_quadratic_grid_error {h : ℝ} (hs : StableBand h)
    (T : ℝ) (m : ι → IntegerMode) (a : ι → ℂ) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L →
      ∀ (j : Fin 2) (x : IntegerMode) (τ : ℝ), 0 ≤ τ → τ ≤ T →
        ‖spatialEnvelope L h m a (atTick h (gridSpacing L) τ) j x -
          spatialQuadratic m a (τ * kineticCoefficient h) (spatialSample L x)‖ ≤
          packetRateCap h T m a * gridSpacing L^2 := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all_modes hs m)
  refine ⟨N, fun L _ hL j x τ ht hT => (spatialEnvelope_bound L hs m a j x ht hT).trans ?_⟩
  unfold packetRateCap
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  conv_rhs => rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg (a i))
  calc
    _ ≤ T * (scaledRateCap h (realMode (m i)) * gridSpacing L^2) +
        h * gridSpacing L^2 * |limitRate h (realMode (m i))| :=
      add_le_add (mul_le_mul_of_nonneg_left (hN L hL i) (ht.trans hT)) le_rfl
    _ = _ := by ring

/-- Native rational revivals with an (L^{-2}) amplitude estimate. The
native observation is forward in time and may be one tick below target. -/
theorem native_spatial_rational_revival {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) (p : ℤ) (hp : 0 ≤ p) (q : ℕ) [NeZero q] :
    let T := (p : ℝ) / q * revivalTime h
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : IntegerMode),
      ‖spatialEnvelope L h m a (atTick h (gridSpacing L) T) j x -
        (∑ r : Fin 3 → ZMod q, (∏ d, gaussWeight p q (r d)) *
          spatialInitial m a (spatialSample L x + fun d => translateBy q (r d)))‖ ≤
        packetRateCap h T m a * gridSpacing L^2 := by
  let T := (p : ℝ) / q * revivalTime h
  have hT : 0 ≤ T := mul_nonneg (div_nonneg (by exact_mod_cast hp) (by positivity))
    (revivalTime_pos hs).le
  obtain ⟨N, hN⟩ := spatialEnvelope_quadratic_grid_error hs T m a
  refine ⟨N, fun L _ hL j x => ?_⟩
  have hb := hN L hL j x T hT le_rfl
  unfold T at hb
  rw [revival_angle hs, spatial_rational_revival] at hb
  exact hb

/-- At quarter time, the same uniform native estimate compares directly
to the eight translated profiles. -/
theorem native_spatial_quarter_revival {h : ℝ} (hs : StableBand h)
    (m : ι → IntegerMode) (a : ι → ℂ) :
    let T := (1/4 : ℝ) * revivalTime h
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L → ∀ (j : Fin 2) (x : IntegerMode),
      ‖spatialEnvelope L h m a (atTick h (gridSpacing L) T) j x -
        (∑ r : Fin 3 → Bool, (∏ d, quarterAxisWeight (r d)) *
          spatialInitial m a (spatialSample L x + fun d => quarterAxisShift (r d)))‖ ≤
        packetRateCap h T m a * gridSpacing L^2 := by
  let T := (1/4 : ℝ) * revivalTime h
  have hT : 0 ≤ T := mul_nonneg (by norm_num) (revivalTime_pos hs).le
  obtain ⟨N, hN⟩ := spatialEnvelope_quadratic_grid_error hs T m a
  refine ⟨N, fun L _ hL j x => ?_⟩
  have hb := hN L hL j x T hT le_rfl
  unfold T at hb
  rw [revival_angle hs, show (1/4 : ℝ) * (2 * Real.pi) = Real.pi/2 by ring,
    spatial_quarter_revival] at hb
  exact hb

end
end C19Talbot
