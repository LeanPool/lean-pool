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
    have hr : 0 ≤ |ε| * R := by positivity
    have hb (i : Fin 3) : |ε * p i| ≤ |ε| * R := by
      have hi : |p i| ≤ ‖p‖ := by simpa only [Real.norm_eq_abs] using norm_le_pi_norm p i
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hi.trans (by dsimp [R]; linarith)) (abs_nonneg _)
    have hrad : 2 * (|ε| * R) ≤ 1 := by
      have hh := (lt_div_iff₀ (by positivity : 0 < 2 * R)).1 hε
      linarith only [show 2 * (|ε| * R) = |ε| * (2 * R) by ring, hh.le]
    have hbound := c19_spatial_remainder_bound (fun i => ε * p i) (|ε| * R) hr hb hrad
    change ‖c19TransportSymbol (fun i => ε * p i) / ε ^ 2 - 12 * momentumSq p‖ ≤ _
    rw [c19_symbol_exact_quadratic_plus_remainder, quadratic_scale]
    have hcancel : (ε ^ 2 * (12 * momentumSq p) +
        c19SpatialRemainder (fun i => ε * p i)) / ε ^ 2 - 12 * momentumSq p =
        c19SpatialRemainder (fun i => ε * p i) / ε ^ 2 := by field_simp; ring
    rw [Real.norm_eq_abs, hcancel, abs_div, abs_of_nonneg (sq_nonneg ε)]
    apply (div_le_iff₀ (sq_pos_of_ne_zero he)).2
    calc
      _ ≤ 40 * (|ε| * R) ^ 4 := hbound
      _ = (40 * R ^ 4 * ε ^ 2) * ε ^ 2 := by
          rw [mul_pow, (show Even (4 : ℕ) by decide).pow_abs]
          ring
  · have hcont : Continuous (fun ε : ℝ => 40 * R ^ 4 * ε ^ 2) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))

/-- Derivative of the centered positive frequency with respect to squared
native rate, evaluated at rest. -/
def restSlope (h : ℝ) : ℝ :=
  h / (2 * Real.sqrt (1 - (1 - h ^ 2 * 361 / 2) ^ 2))

theorem frequency_hasDerivAt_rest {h : ℝ} (hs : StableBand h) :
    HasDerivAt (frequency h) (restSlope h) 361 := by
  let g (K : ℝ) := 1 - h ^ 2 * K / 2
  have hpos := mul_pos (pow_pos hs.1 2) (show (0 : ℝ) < 361 by norm_num)
  have hstable : h ^ 2 * 361 < 4 :=
    (mul_le_mul_of_nonneg_left (by norm_num : (361 : ℝ) ≤ 425) (sq_nonneg h)).trans_lt hs.2
  have hg0 : -1 < g 361 := by dsimp [g]; linarith
  have hg1 : g 361 < 1 := by dsimp [g]; linarith
  have hg : HasDerivAt g (-(h ^ 2 / 2)) 361 := by
    have hp := ((hasDerivAt_id (361 : ℝ)).const_mul (h ^ 2)).div_const 2
    simpa [g] using hp.const_sub 1
  have ha := ((Real.hasDerivAt_arccos hg0.ne' hg1.ne).comp 361 hg).div_const h
  convert ha using 1
  · rfl
  unfold restSlope g
  have hn : 0 < 1 + g 361 := by linarith
  have hR : Real.sqrt (1 - (1 - h ^ 2 * 361 / 2) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (by change 0 < 1 - g 361 ^ 2; nlinarith [mul_pos (sub_pos.2 hg1) (hn)])).ne'
  field_simp [hs.1.ne', hR]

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
