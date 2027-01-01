/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

module

public import LeanPool.C19Moshinsky.WindowAnalysis

/-! # One native packet for the entire moving diffraction pattern -/

@[expose] public section

open Complex MeasureTheory Filter Set C19Talbot C19Wigner C19SpeedLimit
open scoped Topology Interval

namespace Moshinsky
noncomputable section

/-- Fixed finite preparations have a position-independent displacement
bound. It transfers the rounding of the detector site to amplitude error. -/
theorem quadrature_position_error (A : ℝ → ℂ) (step : ℝ) (origin : ℤ) (n : ℕ)
    (t x y : ℝ) :
    ‖spectralQuadrature A step origin n t x - spectralQuadrature A step origin n t y‖ ≤
      (∑ i : Fin n, ‖cellWeight A step origin i‖ * |node step origin i.val|) * |x - y| := by
  unfold spectralQuadrature
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [← mul_sub, norm_mul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (unitPhase_sub_le ..).trans_eq ?_
  rw [show node step origin i.val*x + t*node step origin i.val^2 -
    (node step origin i.val*y + t*node step origin i.val^2) =
      node step origin i.val*(x-y) by ring, abs_mul]

/-- Sample a single set of spectral cells with the actual integer-tick
centered action response after removing the common zero-mode carrier phase.
Time and position enter only the readout. -/
def packetObservation (L : ℕ) [NeZero L] (h : ℝ) (A : ℝ → ℂ)
    (step : ℝ) (origin : ℤ) (n : ℕ) (t x : ℝ) (j : Fin 2) : ℂ :=
  nativeEnvelope L h (fun i : Fin n => origin + i.val) (cellWeight A step origin)
    (atTick h (gridSpacing L) (observedSlowTime h step t)) j (detectorSite L step x)

/-- The actual tick and detector rounding errors can be chosen uniformly
for a fixed preparation and all observation points in a bounded time interval. -/
theorem packet_approaches_quadrature_uniform {h step T : ℝ} (hs : StableBand h) (hp : 0 < step)
    (A : ℝ → ℂ) (origin : ℤ) (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ (L : ℕ) [NeZero L], N ≤ L →
      ∀ (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ T) (x : ℝ) (j : Fin 2),
        ‖packetObservation L h A step origin n t x j -
          spectralQuadrature A step origin n t x‖ < ε := by
  let K := ∑ i : Fin n, ‖cellWeight A step origin i‖ * |node step origin i.val|
  have hK : 0 ≤ K := Finset.sum_nonneg (fun _ _ => mul_nonneg (norm_nonneg _) (abs_nonneg _))
  let timeFactor := step ^ 2 / kineticCoefficient h
  have hk : 0 ≤ timeFactor := div_nonneg (sq_nonneg _) (kinetic_pos hs).le
  have htime (t : ℝ) : observedSlowTime h step t = t * timeFactor := by
    unfold observedSlowTime timeFactor
    ring
  obtain ⟨N₀,hN₀⟩ := nativeEnvelope_converges hs (fun i : Fin n => origin + i.val)
    (cellWeight A step origin) (T*timeFactor) (show 0 < ε / 2 by positivity)
  have hgrid : Tendsto gridSpacing atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  have hlim : Tendsto (fun L : ℕ => K * (gridSpacing L / step)) atTop (𝓝 0) := by
    simpa using (hgrid.div_const step).const_mul K
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp
      (hlim.eventually (Iio_mem_nhds (show 0 < ε / 2 by positivity)))
  refine ⟨max N₀ N₁, fun L _ hL t ht hT x j => ?_⟩
  let y := physicalLocation L step (detectorSite L step x)
  have hslow : 0 ≤ observedSlowTime h step t := by rw [htime]; exact mul_nonneg ht hk
  have hupper : observedSlowTime h step t ≤ T*timeFactor := by
    rw [htime]
    exact mul_le_mul_of_nonneg_right hT hk
  have hfirst := hN₀ L ((le_max_left _ _).trans hL) j (detectorSite L step x) _ hslow hupper
  rw [← quadrature_eq_quadraticPacket hs hp.ne'] at hfirst
  change ‖packetObservation L h A step origin n t x j - spectralQuadrature A step origin n t y‖
    < ε / 2 at hfirst
  have hsecond := (quadrature_position_error A step origin n t y x).trans
    (mul_le_mul_of_nonneg_left (detectorSite_error hp L x) hK)
  have hb := hN₁ L ((le_max_right _ _).trans hL)
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (spectralQuadrature A step origin n t y) _).trans_lt ?_
  change ‖spectralQuadrature A step origin n t y - spectralQuadrature A step origin n t x‖
    ≤ K * (gridSpacing L / step) at hsecond
  linarith only [hfirst, hsecond, hb]

/-- The same finite angular frequency grid approximates a truncated
Fourier integral uniformly over the whole observation window. -/
theorem exists_uniform_spectral_mesh {A : ℝ → ℂ} (hA : Continuous A)
    {R : ℝ} (hR : 0 < R) (T X : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, 0 < M ∧
      ∀ (t : ℝ) (_ : 0 ≤ t) (_ : t ≤ T) (x : ℝ) (_ : |x| ≤ X),
        ‖spectralQuadrature A (R / M) (-(M : ℤ)) (2 * M) t x -
          (∫ k in (-R)..R, A k * oscillator t x k)‖ < ε := by
  let D := ∫ k in (-R)..R, ‖A k‖
  have hD : 0 ≤ D := intervalIntegral.integral_nonneg (by linarith) (fun _ _ => norm_nonneg _)
  let C := (X + 2 * T*R) * D
  have hlim : Tendsto (fun M : ℕ => R/(M : ℝ)*C) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) R).mul_const C
  obtain ⟨M₀,hM₀⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds hε))
  let M := max 1 M₀
  have hM : 0 < M := Nat.zero_lt_one.trans_le (le_max_left _ _)
  have hstep : 0 ≤ R / (M : ℝ) := by positivity
  obtain ⟨hlo,hhi,hband⟩ := symmetric_nodes hR hM
  refine ⟨M,hM,fun t ht hT x hx => ?_⟩
  have hb := spectralQuadrature_error hA hstep (-(M : ℤ)) (2 * M) t x _
    (oscillator_cell_error hstep (-(M : ℤ)) (2 * M) t x R hband)
  rw [hlo,hhi,abs_of_nonneg ht] at hb
  refine hb.trans_lt (?_ : R / (M : ℝ) * (|x|+2 * t*R) * D < ε)
  calc
    _ ≤ R/(M : ℝ)*(X+2 * T*R)*D := by gcongr
    _ = R/(M : ℝ)*C := by unfold C; ring
    _ < ε := hM₀ M (le_max_right _ _)

/-- A complete moving aperture pattern on a bounded detector window
and compact positive time interval can be read from one family of finite
native preparations. The damping, frequency cutoff, cell weights and
grid threshold are fixed before any observation is selected. -/
theorem native_moving_shutter_uniform {h p width t₀ T X : ℝ} (hs : StableBand h)
    (ht₀ : 0 < t₀) (_htT : t₀ ≤ T) (_hX : 0 ≤ X) (hw : 0 ≤ width) {ε : ℝ} (hε : 0 < ε) :
    ∃ (d R : ℝ) (M N : ℕ), 0 < d ∧ 0 < R ∧ 0 < M ∧
      ∀ (L : ℕ) [NeZero L], N ≤ L →
        ∀ t ∈ Icc t₀ T, ∀ x : ℝ, |x| ≤ X → ∀ j : Fin 2,
          ‖packetObservation L h (movingDensity d width p) (R / M) (-(M : ℤ)) (2 * M) t x j -
            movingAperture p t width x‖ < ε := by
  have he : 0 < ε / 4 := by positivity
  obtain ⟨δ,hδ,hD⟩ := moving_damping_uniform (T := T) (X := X) ht₀ hw p he
  let d := δ / 2
  have hd : 0 < d := by dsimp [d]; positivity
  have hdδ : d < δ := by dsimp [d]; linarith
  let A := movingDensity d width p
  have hA : Continuous A := continuous_movingDensity d width p
  obtain ⟨R,hR,hTail⟩ := spectral_tail_uniform hA (integrable_movingDensity hd hw p) he
  obtain ⟨M,hM,hMesh⟩ := exists_uniform_spectral_mesh hA hR T X he
  have hp : 0 < R / (M : ℝ) := by positivity
  obtain ⟨N,hNative⟩ := packet_approaches_quadrature_uniform (T := T)
    hs hp A (-(M : ℤ)) (2 * M) he
  refine ⟨d,R,M,N,hd,hR,hM,fun L _ hL t ht x hx j => ?_⟩
  let q := spectralQuadrature A (R / M) (-(M : ℤ)) (2 * M) t x
  let w := ∫ k in (-R)..R, A k * oscillator t x k
  let b := dampedMovingAperture d p t width x
  let f := movingAperture p t width x
  let u := packetObservation L h A (R / M) (-(M : ℤ)) (2 * M) t x j
  have ht0 := ht₀.le.trans ht.1
  have h1 : ‖u-q‖ < ε / 4 := hNative L hL t ht0 ht.2 x j
  have h2 : ‖q-w‖ < ε / 4 := hMesh t ht0 ht.2 x hx
  have h3 : ‖w-b‖ < ε / 4 := hTail t x
  have h4 : ‖b-f‖ < ε / 4 := hD d hd hdδ t ht x hx
  change ‖u-f‖ < ε
  have h5 := norm_sub_le_norm_sub_add_norm_sub u q f
  have h6 := norm_sub_le_norm_sub_add_norm_sub q w f
  have h7 := norm_sub_le_norm_sub_add_norm_sub w b f
  linarith only [h1,h2,h3,h4,h5,h6,h7]

end
end Moshinsky
