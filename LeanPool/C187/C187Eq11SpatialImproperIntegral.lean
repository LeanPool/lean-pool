/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.UniformSpace.UniformApproximation

/-! Uniform short-time absolute control and continuous integrable tails
give the continuous representative of the full improper integral. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

theorem continuous_spatial_improper_integral {X : Type*} [MetricSpace X] [ProperSpace X]
    (p : ℝ → X → ℝ) (hm : ∀ x, Measurable (fun t => p t x))
    (hShort : Tendsto (fun δ => ⨆ x : X, ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hTail : ∀ (K : Set X) (hK : IsCompact K) (δ : ℝ), 0 < δ →
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      ∃ B : ℝ → C(K, ℝ), IntegrableOn B (Ioi δ) ∧ ∀ t > δ, ∀ k : K, B t k = p t k.val) :
    (∀ x, IntegrableOn (fun t => p t x) (Ioi (0 : ℝ))) ∧
    Continuous (fun x => ∫ t in Ioi (0 : ℝ), p t x) := by
  have hTailRep (K : Set X) (hK : IsCompact K) (δ : ℝ) (hδ : 0 < δ) :
      (∀ k : K, IntegrableOn (fun t => p t k.val) (Ioi δ)) ∧
      Continuous (fun k : K => ∫ t in Ioi δ, p t k.val) := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    obtain ⟨B, hB, hBapply⟩ := hTail K hK δ hδ
    have hEq (k : K) : (fun t => B t k) =ᵐ[volume.restrict (Ioi δ)] fun t => p t k.val :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => hBapply t ht k)
    have hRep (k : K) : (∫ t in Ioi δ, B t) k = ∫ t in Ioi δ, p t k.val := by
      rw [ContinuousMap.integral_apply hB]
      exact integral_congr_ae (hEq k)
    refine ⟨fun k => ((ContinuousMap.evalCLM ℝ k).integrable_comp hB).congr (hEq k), ?_⟩
    exact (∫ t in Ioi δ, B t).continuous.congr hRep
  have hSmall : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ (⨆ x : X, ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|) < ∞ :=
    (show ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and
      (hShort.eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞)))
  have hIntSmall (x : X) {δ : ℝ}
      (hδ : (⨆ x : X, ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|) < ∞) :
      IntegrableOn (fun t => p t x) (Ioc 0 δ) := by
    refine ⟨(hm x).aestronglyMeasurable, ?_⟩
    apply (hasFiniteIntegral_iff_norm _).mpr
    simpa only [Real.norm_eq_abs] using
      (le_iSup (fun x : X => ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|) x).trans_lt hδ
  have hInt (x : X) : IntegrableOn (fun t => p t x) (Ioi (0 : ℝ)) := by
    obtain ⟨δ, hδ, hδ'⟩ := hSmall.exists
    let K : Set X := {x}
    have hK : IsCompact K := isCompact_singleton
    have hX := (hTailRep K hK δ hδ).1 ⟨x, rfl⟩
    rw [← Ioc_union_Ioi_eq_Ioi hδ.le, integrableOn_union]
    exact ⟨hIntSmall x hδ', hX⟩
  refine ⟨hInt, continuous_iff_continuousAt.mpr fun x => ?_⟩
  let K := Metric.closedBall x 1
  have hK : IsCompact K := isCompact_closedBall x 1
  let F (δ : ℝ) (k : K) := ∫ t in Ioi δ, p t k.val
  let f (k : K) := ∫ t in Ioi (0 : ℝ), p t k.val
  have hLim : TendstoUniformly F f (𝓝[>] (0 : ℝ)) := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    filter_upwards [hSmall, hShort.eventually (Iio_mem_nhds (by simp [hε] :
      (0 : ℝ≥0∞) < ENNReal.ofReal ε))] with δ hδ hε'
    intro k
    have hDecomp : f k = (∫ t in Ioc 0 δ, p t k.val) + F δ k := by
      dsimp [f, F]
      rw [← Ioc_union_Ioi_eq_Ioi hδ.1.le]
      exact setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hIntSmall k.val hδ.2) ((hTailRep K hK δ hδ.1).1 k)
    rw [Real.dist_eq, hDecomp, add_sub_cancel_right]
    have hNorm := norm_integral_le_lintegral_norm
      (μ := volume.restrict (Ioc 0 δ)) (fun t => p t k.val)
    apply hNorm.trans_lt
    have hle : (∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t k.val|) <
        ENNReal.ofReal ε :=
      (le_iSup (fun x : X => ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|) k.val).trans_lt hε'
    simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hε.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hle
  have hCont : Continuous f := hLim.continuous ((hSmall.mono fun δ hδ => (hTailRep K hK
      δ hδ.1).2).frequently)
  exact (continuousOn_iff_continuous_domRestrict.mpr hCont).continuousAt
    (Metric.closedBall_mem_nhds x zero_lt_one)

end C187.PassB
