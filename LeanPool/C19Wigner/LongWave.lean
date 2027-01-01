/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanWignerDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.Band
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! # Long-wave symbols for the free Wigner equation -/

@[expose] public section

open LeanDirac C19SpeedLimit Filter Set Complex
open scoped Topology

namespace C19Wigner

noncomputable section

/-- The native spatial rate including the unshifted rest gap. -/
def nativeRate (p : LatticeMomentum) : ℝ := 361 + c19TransportSymbol p

/-- Euclidean squared momentum in the three unfolded real coordinates. -/
def momentumSq (p : LatticeMomentum) : ℝ := ∑ i, p i ^ 2

private theorem quadratic_scale (p : LatticeMomentum) (ε : ℝ) :
    c19QuadraticSymbol (fun i => ε * p i) = ε ^ 2 * (12 * momentumSq p) := by
  unfold c19QuadraticSymbol momentumSq
  rw [Finset.mul_sum, Finset.mul_sum]
  simp [Fin.sum_univ_three, mul_pow]
  ring

/-- Fourth-order error of the exact C19 transport symbol under spatial scaling. -/
theorem spatial_remainder_scaled (ε : ℝ) (p : LatticeMomentum)
    (hs : 2 * (|ε| * (‖p‖ + 1)) ≤ 1) :
    |c19TransportSymbol (fun i => ε * p i) - ε ^ 2 * (12 * momentumSq p)| ≤
      40 * (‖p‖ + 1) ^ 4 * ε ^ 4 := by
  have hb (i : Fin 3) : |ε * p i| ≤ |ε| * (‖p‖ + 1) := by
    rw [abs_mul]
    have hi : |p i| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
    exact mul_le_mul_of_nonneg_left (hi.trans (by linarith)) (abs_nonneg _)
  rw [c19_symbol_exact_quadratic_plus_remainder, quadratic_scale, add_sub_cancel_left]
  refine (c19_spatial_remainder_bound _ _ (by positivity) hb hs).trans_eq ?_
  rw [mul_pow, (show Even (4 : ℕ) by decide).pow_abs]
  ring

/-- The fourth-order C19 remainder vanishes after dividing by the long-wave
scale squared. This is a bound on the actual native stencil. -/
theorem native_spatial_long_wave (p : LatticeMomentum) :
    Tendsto (fun ε : ℝ => c19TransportSymbol (fun i => ε * p i) / ε ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (12 * momentumSq p)) := by
  let R := ‖p‖ + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), |ε| < 1 / (2 * R) := by
    apply nhdsWithin_le_nhds
    exact (continuous_abs.continuousAt.eventually_lt continuousAt_const
      (by simpa using (show 0 < 1 / (2 * R) by positivity)))
  have hne : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), ε ≠ 0 := self_mem_nhdsWithin
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (g := fun ε : ℝ => 40 * R ^ 4 * ε ^ 2)
    (Eventually.of_forall fun ε => norm_nonneg _) ?_ ?_
  · filter_upwards [hsmall, hne] with ε hε he
    have hrad : 2 * (|ε| * R) ≤ 1 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2 * R)).1 hε
      linarith only [show 2 * (|ε| * R) = |ε| * (2 * R) by ring, hh.le]
    have hbound := spatial_remainder_scaled ε p hrad
    rw [Real.norm_eq_abs, div_sub' (pow_ne_zero _ he), abs_div,
      abs_of_nonneg (sq_nonneg ε)]
    apply (div_le_iff₀ (sq_pos_of_ne_zero he)).2
    refine hbound.trans_eq ?_
    dsimp only [R]
    ring
  · have hcont : Continuous (fun ε : ℝ => 40 * R ^ 4 * ε ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))

/-- Cosine of the centered phase as a function of the native squared rate. -/
def nativePhaseCosine (h K : ℝ) : ℝ := 1 - h ^ 2 * K / 2

/-- Slope of the centered frequency on the stable branch. -/
def nativeFrequencySlope (h K : ℝ) : ℝ :=
  h / (2 * Real.sqrt (1 - nativePhaseCosine h K ^ 2))

theorem nativePhaseCosine_hasDerivAt (h K : ℝ) :
    HasDerivAt (nativePhaseCosine h) (-(h ^ 2 / 2)) K := by
  unfold nativePhaseCosine
  simpa only [id_eq, mul_one] using
    (((hasDerivAt_id K).const_mul (h ^ 2)).div_const (2 : ℝ)).const_sub 1

theorem nativeFrequency_hasDerivAt {h K : ℝ} (hh : 0 < h)
    (hlo : -1 < nativePhaseCosine h K) (hhi : nativePhaseCosine h K < 1) :
    HasDerivAt (frequency h) (nativeFrequencySlope h K) K := by
  have hd := ((Real.hasDerivAt_arccos hlo.ne' hhi.ne).comp K
    (nativePhaseCosine_hasDerivAt h K)).div_const h
  have hrad : 0 < 1 - nativePhaseCosine h K ^ 2 := by
    nlinarith [mul_pos (show 0 < 1 + nativePhaseCosine h K by linarith) (sub_pos.2 hhi)]
  convert hd using 1
  · rfl
  unfold nativeFrequencySlope
  field_simp [hh.ne', (Real.sqrt_pos.2 hrad).ne']

theorem stable_rest_cosine {h : ℝ} (hs : StableBand h) :
    -1 < nativePhaseCosine h 361 ∧ nativePhaseCosine h 361 < 1 := by
  have hsmall := (mul_le_mul_of_nonneg_left (by norm_num : (361 : ℝ) ≤ 425)
    (sq_nonneg h)).trans_lt hs.2
  have hpos := mul_pos (sq_pos_of_pos hs.1) (by norm_num : (0 : ℝ) < 361)
  unfold nativePhaseCosine
  constructor <;> linarith

/-- Derivative of the centered positive frequency with respect to squared
native rate, evaluated at rest. -/
def restSlope (h : ℝ) : ℝ :=
  h / (2 * Real.sqrt (1 - (1 - h ^ 2 * 361 / 2) ^ 2))

theorem frequency_hasDerivAt_rest {h : ℝ} (hs : StableBand h) :
    HasDerivAt (frequency h) (restSlope h) 361 := by
  obtain ⟨hlo, hhi⟩ := stable_rest_cosine hs
  exact nativeFrequency_hasDerivAt hs.1 hlo hhi

/-- At fixed stable native timestep the rest-subtracted mode frequency has
the quadratic long-wave coefficient obtained from the actual centered phase. -/
theorem native_frequency_long_wave {h : ℝ} (hs : StableBand h) (p : LatticeMomentum) :
    Tendsto (fun ε : ℝ =>
      (frequency h (nativeRate (fun i => ε * p i)) - frequency h 361) / ε ^ 2)
      (𝓝[≠] (0 : ℝ)) (𝓝 ((12 * restSlope h) * momentumSq p)) := by
  classical
  let F := 𝓝[≠] (0 : ℝ)
  let K (ε : ℝ) := c19TransportSymbol (fun i => ε * p i)
  let D := Function.update (fun x => (frequency h x - frequency h 361) / (x - 361))
    361 (restSlope h)
  have hK := native_spatial_long_wave p
  have hK0 : Tendsto K F (𝓝 0) := by
    have hε : Tendsto (fun ε : ℝ => ε ^ 2) F (𝓝 0) := by
      have hc : ContinuousAt (fun ε : ℝ => ε ^ 2) 0 := by fun_prop
      simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hprod := hK.mul hε
    apply (show Tendsto (fun ε : ℝ => (K ε / ε ^ 2) * ε ^ 2) F (𝓝 0) by
      simpa [K, F] using hprod).congr'
    filter_upwards [show ∀ᶠ ε : ℝ in F, ε ≠ 0 from self_mem_nhdsWithin] with ε he
    exact div_mul_cancel₀ _ (pow_ne_zero _ he)
  have harg : Tendsto (fun ε => 361 + K ε) F (𝓝 361) := by
    simpa using tendsto_const_nhds.add hK0
  have hD : Tendsto (fun ε => D (361 + K ε)) F (𝓝 (restSlope h)) := by
    have hd := (frequency_hasDerivAt_rest hs).continuousAt_div
    have hdt : Tendsto D (𝓝 (361 : ℝ)) (𝓝 (restSlope h)) := by
      convert hd.tendsto using 1
      simp
    exact hdt.comp harg
  have hprod := hD.mul hK
  have he (x : ℝ) : D (361 + x) * x = frequency h (361 + x) - frequency h 361 := by
    by_cases hx : x = 0
    · simp [hx]
    · have hne : 361 + x ≠ (361 : ℝ) := by intro hh; exact hx (by linarith)
      simp only [D, Function.update_of_ne hne]
      rw [show 361 + x - 361 = x by ring, div_mul_cancel₀ _ hx]
  apply (show Tendsto (fun ε : ℝ => D (361 + K ε) * (K ε / ε ^ 2)) F
      (𝓝 ((12 * restSlope h) * momentumSq p)) by
    simpa [K, F, mul_assoc, mul_left_comm, mul_comm] using hprod).congr'
  exact Eventually.of_forall fun ε => by
    dsimp only
    rw [← mul_div_assoc, he]
    rfl

end
end C19Wigner
