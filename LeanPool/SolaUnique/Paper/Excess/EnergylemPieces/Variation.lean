/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Excess.EnergylemPieces.Minimizer
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import LeanPool.SolaUnique.Library.Common.Sobolev.CapacityBasics
import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevLattice
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Energylem Pieces: Variation -/

public section

open Filter MeasureTheory Set TopologicalSpace Topology
open scoped ContDiff

namespace PLaplace.Paper.energylem_pieces

local notation "W[" n "," p "]" => SobolevSpace (⊤ : Opens (Fin n → ℝ)) p

variable {n : ℕ} {p : ℝ} [Fact (1 ≤ p)]

private theorem positive_variation (hp : 2 < p) (hpn : p < n)
    (ϖ : Measure (Fin n → ℝ)) [IsFiniteMeasure ϖ]
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    {s : ℝ} (hs : 0 < s) {v : W[n, p]} (hv : v ∈ positiveCone n p)
    (hvmin : IsMinOn (penalizedEnergy hp hpn ϖ s) (positiveCone n p) v)
    {f : (Fin n → ℝ) → ℝ} (hf : IsQuasiContinuousRep p v f)
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ) (hψi : Integrable ψ ϖ)
    (hψ₀ : ∀ x, 0 ≤ ψ x) (z : W[n, p]) (hz : z.value =ᵐ[volume] ψ) :
    ∫ x in {x | f x < 1}, ψ x ∂ϖ ≤ s⁻¹ * ‖v‖ ^ (p - 1) * ‖z‖ := by
  classical
  have hp₁ : 1 ≤ p := by linarith
  have hp₀ : 0 < p := by linarith
  obtain ⟨_, _, _, hdata, _⟩ := functional p hp hpn ϖ hϖ s hs
  obtain ⟨_, _, _, g, hg, _, hfg⟩ := borel_representative p hp hpn univ MeasurableSet.univ f hf.1
  have hfg' : f =ᵐ[ϖ] g := by simpa only [Measure.restrict_univ] using hfg ϖ hϖ
  let F (t : ℝ) := {x | g x + t * ψ x < 1}
  have hFm (t : ℝ) : MeasurableSet (F t) :=
    measurableSet_lt (hg.add (measurable_const.mul hψ.measurable)) measurable_const
  have hFi (t : ℝ) : Integrable ((F t).indicator ψ) ϖ :=
    hψi.integrableOn.integrable_indicator (hFm t)
  have hF0 : {x | f x < 1} =ᵐ[ϖ] F 0 := by
    filter_upwards [hfg'] with x hx
    simp [F, hx]
  have hlim :
      Tendsto (fun t : ℝ => ∫ x in F t, ψ x ∂ϖ) (𝓝[>] 0) (𝓝 (∫ x in F 0, ψ x ∂ϖ)) := by
    simp_rw [← integral_indicator (hFm _)]
    refine tendsto_integral_filter_of_dominated_convergence ψ
      (Eventually.of_forall fun t => (hFi t).aestronglyMeasurable)
      (Eventually.of_forall fun t => Eventually.of_forall fun x => ?_) hψi ?_
    · by_cases hx : x ∈ F t
      · rw [indicator_of_mem hx, Real.norm_of_nonneg (hψ₀ x)]
      · rw [indicator_of_notMem hx, norm_zero]
        exact hψ₀ x
    · refine Eventually.of_forall fun x => ?_
      apply (tendsto_congr' (f₁ := fun t => (F t).indicator ψ x)
        (f₂ := fun _ : ℝ => (F 0).indicator ψ x) ?_).2 tendsto_const_nhds
      by_cases hx : g x < 1
      · have ht : Tendsto (fun t : ℝ => g x + t * ψ x) (𝓝[>] 0) (𝓝 (g x)) := by
          have hc : Continuous (fun t : ℝ => g x + t * ψ x) :=
            continuous_const.add (continuous_id.mul continuous_const)
          have h : Tendsto (fun t : ℝ => g x + t * ψ x) (𝓝[>] 0) (𝓝 (g x + 0 * ψ x)) :=
            hc.continuousWithinAt
          simpa only [zero_mul, add_zero] using h
        filter_upwards [ht.eventually_lt_const hx] with t ht
        rw [indicator_of_mem (show x ∈ F t from ht),
          indicator_of_mem (show x ∈ F 0 from by simpa [F] using hx)]
      · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
        have htx : x ∉ F t := by
          change ¬ g x + t * ψ x < 1
          have ht₀ : 0 ≤ t := (show 0 < t from ht).le
          linarith [mul_nonneg ht₀ (hψ₀ x)]
        rw [indicator_of_notMem htx,
          indicator_of_notMem (show x ∉ F 0 from by simpa [F] using hx)]
  let Q (t : ℝ) := (‖v‖ + t * ‖z‖) ^ p
  have hderiv : HasDerivAt Q (p * ‖v‖ ^ (p - 1) * ‖z‖) 0 := by
    have hlin : HasDerivAt (fun t : ℝ => ‖v‖ + t * ‖z‖) ‖z‖ 0 :=
      (hasDerivAt_mul_const ‖z‖).const_add ‖v‖
    simpa [Q, mul_comm, mul_left_comm, mul_assoc] using hlin.rpow_const (Or.inr hp₁)
  have hQ : Tendsto (fun t => (Q t - Q 0) / t) (𝓝[>] 0)
      (𝓝 (p * ‖v‖ ^ (p - 1) * ‖z‖)) := by
    simpa only [zero_add, smul_eq_mul, div_eq_mul_inv, mul_comm] using
        hderiv.tendsto_slope_zero_right
  have hineq (t : ℝ) (ht : 0 < t) :
      p * s * (∫ x in F t, ψ x ∂ϖ) ≤ (Q t - Q 0) / t := by
    let u := v + t • z
    let f' := fun x => f x + t * ψ x
    have huval : u.value =ᵐ[volume] fun x => v.value x + t * ψ x := by
      have ha : u.value =ᵐ[volume.restrict (⊤ : Opens (Fin n → ℝ))]
          fun x => v.value x + t * z.value x := by
        dsimp [u]
        rw [sobolev_value_add, sobolev_value_smul]
        filter_upwards [Lp.coeFn_add v.value (t • z.value), Lp.coeFn_smul t z.value] with x hx hy
        rw [hx, Pi.add_apply, hy]
        rfl
      have ha' : u.value =ᵐ[volume] fun x => v.value x + t * z.value x := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using ha
      filter_upwards [ha', hz] with x hx hxz
      rw [hx, hxz]
    have hu : u ∈ positiveCone n p := by
      change ∀ᵐ x ∂volume, 0 ≤ u.value x
      filter_upwards [huval, hv] with x hx hxv
      rw [hx]
      exact add_nonneg hxv (mul_nonneg ht.le (hψ₀ x))
    have huqc : IsQuasiContinuousRep p u f' := by
      constructor
      · intro ε hε
        obtain ⟨G, hG, hGc, hfc⟩ := hf.1 ε hε
        exact ⟨G, hG, hGc, ContinuousOn.add hfc (continuousOn_const.mul hψ.continuousOn)⟩
      · filter_upwards [hf.2, huval] with x hx hxv
        exact (congrArg (· + t * ψ x) hx).trans hxv.symm
    obtain ⟨hi, hJ, _⟩ := hdata v hv f hf
    obtain ⟨hi', hJ', _⟩ := hdata u hu f' huqc
    have hmin := isMinOn_iff.mp hvmin u hu
    rw [hJ, hJ'] at hmin
    have hb :
        t * (∫ x in F t, ψ x ∂ϖ) ≤
          (∫ x, max (1 - f x) 0 ∂ϖ) - (∫ x, max (1 - f' x) 0 ∂ϖ) := by
      rw [← integral_indicator (hFm t), ← integral_const_mul, ← integral_sub hi hi']
      apply integral_mono_ae ((hFi t).const_mul t) (hi.sub hi')
      filter_upwards [hfg'] with x hx
      change t * (F t).indicator ψ x ≤ max (1 - f x) 0 - max (1 - f' x) 0
      have hnonneg : 0 ≤ t * ψ x := mul_nonneg ht.le (hψ₀ x)
      by_cases hxt : x ∈ F t
      · have hlt : f x + t * ψ x < 1 := by rw [hx]; exact hxt
        rw [indicator_of_mem hxt, show f' x = f x + t * ψ x from rfl,
          max_eq_left (by linarith : 0 ≤ 1 - f x),
          max_eq_left (by linarith : 0 ≤ 1 - (f x + t * ψ x))]
        linarith
      · rw [indicator_of_notMem hxt, mul_zero, sub_nonneg]
        exact max_le_max (by dsimp [f']; linarith) le_rfl
    have hnorm : ‖u‖ ≤ ‖v‖ + t * ‖z‖ := by
      exact (norm_add_le v (t • z)).trans_eq (by rw [norm_smul, Real.norm_of_nonneg ht.le])
    have hqp : ‖u‖ ^ p ≤ Q t := Real.rpow_le_rpow (norm_nonneg _) hnorm hp₀.le
    have hQ0 : Q 0 = ‖v‖ ^ p := by simp [Q]
    rw [hQ0, le_div_iff₀ ht]
    have hc : s * (t * ∫ x in F t, ψ x ∂ϖ) ≤ (Q t - ‖v‖ ^ p) / p := by
      have hb' := mul_le_mul_of_nonneg_left hb hs.le
      have hqp' := div_le_div_of_nonneg_right hqp hp₀.le
      rw [sub_div]
      linarith only [hb', hqp', hmin]
    have hc' := (le_div_iff₀ hp₀).mp hc
    nlinarith only [hc']
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := eventually_mem_nhdsWithin
  have hbound := le_of_tendsto_of_tendsto (hlim.const_mul (p * s)) hQ
    (hpos.mono hineq)
  rw [mul_assoc, mul_assoc, mul_le_mul_iff_right₀ hp₀] at hbound
  rw [Measure.restrict_congr_set hF0]
  have h : (∫ x in F 0, ψ x ∂ϖ) ≤ (‖v‖ ^ (p - 1) * ‖z‖) / s :=
    (le_div_iff₀ hs).2 (by rw [mul_comm]; exact hbound)
  simpa only [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using h

private theorem abs_sobolev (hp : 0 < p) (w : W[n, p]) :
    ∃ z : W[n, p], (z.value =ᵐ[volume] fun x => |w.value x|) ∧ ‖z‖ ≤ ‖w‖ := by
  have hL : LipschitzWith 1 (fun t : ℝ => |t|) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub a b
  obtain ⟨z, hv, hg⟩ := exists_sobolev_lipschitz_comp w hL (fun t => by simp)
  have hv' : z.value =ᵐ[volume] fun x => |w.value x| := by
    change ∀ᵐ x ∂volume, z.value x = |w.value x|
    simpa only [Opens.coe_top, Measure.restrict_univ] using hv
  refine ⟨z, hv', (Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp).mp ?_⟩
  apply ENNReal.ofReal_le_ofReal_iff (by positivity : 0 ≤ ‖w‖ ^ p) |>.mp
  rw [sobolev_energy_eq, sobolev_energy_eq]
  gcongr ?_ + ?_
  · apply lintegral_mono_ae
    filter_upwards [hv] with x hx
    rw [hx, ← ofReal_norm, ← ofReal_norm, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
  · apply lintegral_mono_ae
    filter_upwards [hg] with x hx
    have hd : ‖deriv (fun t : ℝ => |t|) (w.value x)‖ ≤ (1 : ℝ) := by
      simpa using norm_deriv_le_of_lipschitz (x₀ := w.value x) hL
    have h : ‖z.grad x‖ ≤ ‖w.grad x‖ := by
      rw [hx, norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hd
    exact ENNReal.rpow_le_rpow (by simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal h)
        hp.le

/-- `energylem-pieces#variation`: positive variations control the
integral over the strict sublevel of every quasi continuous representative. The same estimate
applies to the absolute value of a compactly supported smooth test. -/
theorem variation (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ϖ : Measure (Fin n → ℝ)) [IsFiniteMeasure ϖ]
    (hϖ : ∀ E : Set (Fin n → ℝ), MeasurableSet E → IsPolar p E → ϖ E = 0)
    (s : ℝ) (hs : 0 < s) (v : W[n, p]) (hv : v ∈ positiveCone n p)
    (hmin : IsMinOn (penalizedEnergy hp hpn ϖ s) (positiveCone n p) v)
    (f : (Fin n → ℝ) → ℝ) (hf : IsQuasiContinuousRep p v f) :
    let F := {x | f x < 1}
    (∀ ψ : (Fin n → ℝ) → ℝ, Continuous ψ → HasCompactSupport ψ → (∀ x, 0 ≤ ψ x) →
      ∀ z : W[n, p], z.value =ᵐ[volume] ψ →
        IntegrableOn ψ F ϖ ∧ ∫ x in F, ψ x ∂ϖ ≤ s⁻¹ * ‖v‖ ^ (p - 1) * ‖z‖) ∧
    (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ w : W[n, p], w.value =ᵐ[volume] φ →
        IntegrableOn (fun x => |φ x|) F ϖ ∧
          ∫ x in F, |φ x| ∂ϖ ≤ s⁻¹ * ‖v‖ ^ (p - 1) * ‖w‖) := by
  dsimp only
  constructor
  · intro ψ hc hsupp hpos z hz
    have hi := hc.integrable_of_hasCompactSupport (μ := ϖ) hsupp
    exact ⟨hi.integrableOn, positive_variation hp hpn ϖ hϖ hs hv hmin hf hc hi hpos z hz⟩
  · intro φ hc hsupp w hw
    have hi := hc.continuous.abs.integrable_of_hasCompactSupport (μ := ϖ) hsupp.abs
    obtain ⟨z, hz, hzn⟩ := abs_sobolev (p := p) (by linarith) w
    have hz' : z.value =ᵐ[volume] fun x => |φ x| := by
      filter_upwards [hz, hw] with x hx hxw
      rw [hx, hxw]
    refine ⟨hi.integrableOn, (positive_variation hp hpn ϖ hϖ hs hv hmin hf
      hc.continuous.abs hi (fun x => abs_nonneg (φ x)) z hz').trans ?_⟩
    exact mul_le_mul_of_nonneg_left hzn
      (mul_nonneg (inv_nonneg.2 hs.le) (Real.rpow_nonneg (norm_nonneg _) _))

end PLaplace.Paper.energylem_pieces

end
