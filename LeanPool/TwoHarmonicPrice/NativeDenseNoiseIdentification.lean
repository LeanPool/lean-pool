/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativePrefixNoiseUniform
public import Mathlib.Topology.Sequences

/-! # Identifying a continuous version of a native prefix L² family -/
@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C201.AppendixB.Path

/-- A square approximation bound uniform in time passes from a dense set
of dates to every date by sample continuity and Fatou's lemma. -/
theorem nativeEuler_prefix_identification_of_dense {Ω T : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace T] (P : Measure Ω)
    (A : T → ℕ → Ω → ℝ) (g : T → Ω → ℝ) (J : T → Lp ℝ 2 P)
    (am : ∀ t n, Measurable (A t n))
    (ai : ∀ t n, Integrable (fun ω => (A t n ω - J t ω) ^ 2) P)
    (ac : ∀ᵐ ω ∂P, ∀ n, Continuous (fun t => A t n ω))
    (gc : ∀ᵐ ω ∂P, Continuous (g · ω))
    (hv : ∀ t, Tendsto (fun n => ∫ ω, (A t n ω - J t ω) ^ 2 ∂P) atTop (𝓝 0))
    (hu : ∀ ε > 0, ∃ N : ℕ, ∀ t n, N ≤ n → (∫ ω, (A t n ω - J t ω) ^ 2 ∂P) ≤ ε)
    {s : Set T} (hd : Dense s) (eq : ∀ t ∈ s, g t =ᵐ[P] J t) (t : T) :
    g t =ᵐ[P] J t := by
  obtain ⟨tt, tt_mem, tt_lim⟩ := mem_closure_iff_seq_limit.1 (hd t)
  have gmeas (j : ℕ) : AEMeasurable (g (tt j)) P :=
    (Lp.aestronglyMeasurable (J (tt j))).aemeasurable.congr (eq _ (tt_mem j)).symm
  have gm : AEMeasurable (g t) P :=
    aemeasurable_of_tendsto_metrizable_ae' gmeas (gc.mono fun ω h =>
      (h.tendsto t).comp tt_lim)
  let H (n : ℕ) (ω : Ω) := ENNReal.ofReal ((A t n ω-g t ω)^2)
  have Hm (n : ℕ) : AEMeasurable (H n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (((am t n).aemeasurable.sub gm).pow_const 2)
  have bound (ε : ℝ) (ep : 0 < ε) :
      ∃ N : ℕ, ∀ n, N ≤ n → (∫⁻ ω, H n ω ∂P) ≤ ENNReal.ofReal ε := by
    obtain ⟨N, hN⟩ := hu ε ep
    refine ⟨N, fun n hn => ?_⟩
    let U (j : ℕ) (ω : Ω) := ENNReal.ofReal ((A (tt j) n ω-g (tt j) ω)^2)
    have um (j : ℕ) : AEMeasurable (U j) P :=
      ENNReal.measurable_ofReal.comp_aemeasurable (((am (tt j) n).aemeasurable.sub (gmeas
        j)).pow_const 2)
    have Up (j : ℕ) : (∫⁻ ω, U j ω ∂P) ≤ ENNReal.ofReal ε := by
      have aee : U j =ᵐ[P] (fun ω => ENNReal.ofReal ((A (tt j) n ω-J (tt j) ω)^2)) :=
        (eq _ (tt_mem j)).mono fun ω hω => by simp only [U, hω]
      rw [lintegral_congr_ae aee, ← ofReal_integral_eq_lintegral_ofReal (ai (tt j) n)
        (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (hN (tt j) n hn)
    have lim : (fun ω => liminf (fun j => U j ω) atTop) =ᵐ[P] H n := by
      filter_upwards [ac, gc] with ω ha hg
      have aa := ((ha n).tendsto t).comp tt_lim
      have gg := (hg.tendsto t).comp tt_lim
      have limw : Tendsto (fun j => U j ω) atTop (𝓝 (H n ω)) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp ((aa.sub gg).pow 2)
      exact limw.liminf_eq
    calc
      _ = ∫⁻ ω, liminf (fun j => U j ω) atTop ∂P := lintegral_congr_ae lim.symm
      _ ≤ liminf (fun j => ∫⁻ ω, U j ω ∂P) atTop := lintegral_liminf_le' um
      _ ≤ ENNReal.ofReal ε := liminf_le_of_frequently_le' (Frequently.of_forall Up)
  let L (ω : Ω) := ENNReal.ofReal ((g t ω-J t ω)^2)
  let Q (n : ℕ) (ω : Ω) := ENNReal.ofReal ((A t n ω-J t ω)^2)
  have jm : AEMeasurable (J t) P := (Lp.aestronglyMeasurable (J t)).aemeasurable
  have Lm : AEMeasurable L P := ENNReal.measurable_ofReal.comp_aemeasurable ((gm.sub jm).pow_const
    2)
  have Qm (n : ℕ) : AEMeasurable (Q n) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable (((am t n).aemeasurable.sub jm).pow_const 2)
  have Qint (n : ℕ) : (∫⁻ ω, Q n ω ∂P) = ENNReal.ofReal (∫ ω, (A t n ω-J t ω)^2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal (ai t n) (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have small (ε : ℝ) (ep : 0 < ε) : (∫⁻ ω, L ω ∂P) ≤ ENNReal.ofReal (4*ε) := by
    obtain ⟨N,hN⟩ := bound ε ep
    have ev : ∀ᶠ n in atTop, (∫ ω, (A t n ω-J t ω)^2 ∂P) < ε :=
      (hv t).eventually (Iio_mem_nhds ep)
    obtain ⟨n, hn, hq⟩ := ((eventually_ge_atTop N).and ev).exists
    have d (ω : Ω) : L ω ≤ 2*H n ω + 2*Q n ω := by
      have h : (g t ω-J t ω)^2 ≤ 2*(A t n ω-g t ω)^2 + 2*(A t n ω-J t ω)^2 := by
        nlinarith only [sq_nonneg ((A t n ω-g t ω)+(A t n ω-J t ω))]
      apply (ENNReal.ofReal_le_ofReal h).trans
      exact le_of_eq (by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ)), ENNReal.ofReal_mul (by
            norm_num : 0 ≤ (2:ℝ))]
        simp only [ENNReal.ofReal_ofNat, H, Q])
    calc
      _ ≤ ∫⁻ ω, 2*H n ω + 2*Q n ω ∂P := lintegral_mono d
      _ = 2*(∫⁻ ω, H n ω ∂P) + 2*(∫⁻ ω, Q n ω ∂P) := by
        rw [lintegral_add_left' ((Hm n).const_mul 2), lintegral_const_mul'' _ (Hm n),
          lintegral_const_mul'' _ (Qm n)]
      _ ≤ 2*ENNReal.ofReal ε + 2*ENNReal.ofReal ε := by
        have qbd : (∫⁻ ω, Q n ω ∂P) ≤ ENNReal.ofReal ε := by
          rw [Qint]
          exact ENNReal.ofReal_le_ofReal hq.le
        have hbd := hN n hn
        gcongr
      _ = _ := by
        rw [show 4*ε=2*ε+2*ε by ring, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num : 0 ≤ (2:ℝ))]
        simp only [ENNReal.ofReal_ofNat]
  have zero : ∫⁻ ω, L ω ∂P = 0 := by
    apply bot_unique
    have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (4/((n+1 : ℕ) : ℝ))) atTop (𝓝 0) := by
      simpa only [ENNReal.ofReal_zero, Function.comp_apply] using ENNReal.tendsto_ofReal
        ((tendsto_const_div_atTop_nhds_zero_nat (4:ℝ)).comp (tendsto_add_atTop_nat 1))
    apply ge_of_tendsto ht
    apply Eventually.of_forall
    intro n
    simpa only [mul_one_div] using small (1/((n+1 : ℕ) : ℝ)) (by positivity)
  filter_upwards [(lintegral_eq_zero_iff' Lm).1 zero] with ω hh
  have nn : (g t ω-J t ω)^2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hh
  nlinarith only [nn, sq_nonneg (g t ω-J t ω)]

end C201.AppendixB.Path
