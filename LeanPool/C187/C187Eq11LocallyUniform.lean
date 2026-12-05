/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187Eq11SpatialImproperIntegral
public import Mathlib.Topology.Order.Real

/-! Independent lower and upper cutoffs converge uniformly on each compact
configuration set. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

theorem tendstoUniformlyOn_spatial_improper_windows {X : Type*} [TopologicalSpace X]
    (p : ℝ → X → ℝ) (K : Set X) [CompactSpace K]
    (hInt : ∀ x, IntegrableOn (fun t => p t x) (Ioi (0 : ℝ)))
    (hShort : Tendsto (fun δ => ⨆ x : X, ∫⁻ t in Ioc 0 δ, ENNReal.ofReal |p t x|)
      (𝓝[>] (0 : ℝ)) (𝓝 0))
    (B : ℝ → C(K, ℝ)) (hB : IntegrableOn B (Ioi (1 : ℝ)))
    (hBval : ∀ t > 1, ∀ k : K, B t k = p t k.val) :
    TendstoUniformlyOn (fun q : ℝ × ℝ => fun x => ∫ t in Ioc q.1 q.2, p t x)
      (fun x => ∫ t in Ioi (0 : ℝ), p t x) ((𝓝[>] (0 : ℝ)) ×ˢ atTop) K := by
  have hTail : Tendsto (fun a : ℝ => ∫ t in Ioi a, ‖B t‖) atTop (𝓝 0) := by
    have hEmpty : (⋂ a : ℝ, Ioi a) = ∅ := by
      ext t
      simp only [mem_iInter, mem_Ioi, mem_empty_iff_false, iff_false]
      exact fun h => lt_irrefl t (h t)
    have h := tendsto_setIntegral_of_antitone (f := fun t => ‖B t‖) (μ := volume)
      (s := fun a : ℝ => Ioi a) (fun _ => measurableSet_Ioi) (fun _ _ h => Ioi_subset_Ioi h)
          ⟨1, hB.norm⟩
    simpa only [hEmpty, setIntegral_empty] using h
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hε₂ : 0 < ε/2 := by positivity
  have hSmall : ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a ∧ a < 1 ∧
      (⨆ x : X, ∫⁻ t in Ioc 0 a, ENNReal.ofReal |p t x|) < ENNReal.ofReal (ε/2) :=
    (show ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), 0 < a from self_mem_nhdsWithin).and
      ((show ∀ᶠ a : ℝ in 𝓝[>] (0 : ℝ), a < 1 from mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds zero_lt_one)).and
        (hShort.eventually (Iio_mem_nhds (by simp [hε₂]))))
  have hLarge : ∀ᶠ b : ℝ in atTop, 1 ≤ b ∧ (∫ t in Ioi b, ‖B t‖) < ε/2 :=
    (eventually_ge_atTop 1).and (hTail.eventually (Iio_mem_nhds hε₂))
  filter_upwards [tendsto_fst.eventually hSmall, tendsto_snd.eventually hLarge] with q hq hq'
  intro x hx
  let k : K := ⟨x, hx⟩
  let f := fun t : ℝ => p t x
  have ha : 0 ≤ q.1 := hq.1.le
  have hb : q.1 ≤ q.2 := hq.2.1.le.trans hq'.1
  have h0b : 0 ≤ q.2 := ha.trans hb
  have hI₀ := (hInt x).mono_set (show Ioc 0 q.1 ⊆ Ioi 0 from fun _ ht => ht.1)
  have hI₁ := (hInt x).mono_set (show Ioc q.1 q.2 ⊆ Ioi 0 from fun _ ht => ha.trans_lt ht.1)
  have hI₂ := (hInt x).mono_set (Ioi_subset_Ioi h0b)
  have hDec : (∫ t in Ioi (0 : ℝ), f t) =
      (∫ t in Ioc 0 q.1, f t) + (∫ t in Ioc q.1 q.2, f t) + (∫ t in Ioi q.2, f t) := by
    rw [← Ioc_union_Ioi_eq_Ioi h0b, ← Ioc_union_Ioc_eq_Ioc ha hb]
    rw [setIntegral_union _ measurableSet_Ioi (integrableOn_union.mpr ⟨hI₀, hI₁⟩) hI₂]
    · rw [setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hI₀ hI₁]
    · rw [Ioc_union_Ioc_eq_Ioc ha hb]
      exact Ioc_disjoint_Ioi_same
  have hLeft : |∫ t in Ioc 0 q.1, f t| < ε/2 := by
    have hNorm := norm_integral_le_lintegral_norm (μ := volume.restrict (Ioc 0 q.1)) f
    have hle : (∫⁻ t in Ioc 0 q.1, ENNReal.ofReal |f t|) < ENNReal.ofReal (ε/2) :=
      (le_iSup (fun x : X => ∫⁻ t in Ioc 0 q.1, ENNReal.ofReal |p t x|) x).trans_lt hq.2.2
    rw [Real.norm_eq_abs] at hNorm
    exact hNorm.trans_lt (by simpa only [Real.norm_eq_abs, ENNReal.toReal_ofReal hε₂.le] using
      ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hle)
  have hRight : |∫ t in Ioi q.2, f t| < ε/2 := by
    have hDom : ∀ᵐ t ∂(volume.restrict (Ioi q.2)), ‖f t‖ ≤ ‖B t‖ :=
      (ae_restrict_mem measurableSet_Ioi).mono (fun t ht => by
        have he := hBval t (hq'.1.trans_lt ht) k
        change (B t) k = f t at he
        rw [← he]
        exact ContinuousMap.norm_coe_le_norm (B t) k)
    have hBn : IntegrableOn (fun t => ‖B t‖) (Ioi (1 : ℝ)) := hB.norm
    have hNorm := norm_integral_le_of_norm_le
      (hBn.mono_set (Ioi_subset_Ioi hq'.1)) hDom
    exact (by simpa only [Real.norm_eq_abs] using hNorm : |∫ t in Ioi q.2, f t| ≤ _)
        |>.trans_lt hq'.2
  change |(∫ t in Ioi (0 : ℝ), f t) - (∫ t in Ioc q.1 q.2, f t)| < ε
  rw [hDec]
  have hAlg : (∫ t in Ioc 0 q.1, f t) + (∫ t in Ioc q.1 q.2, f t) + (∫ t in Ioi q.2, f t)
      - (∫ t in Ioc q.1 q.2, f t) =
      (∫ t in Ioc 0 q.1, f t) + (∫ t in Ioi q.2, f t) := by ring
  rw [hAlg]
  exact (abs_add_le _ _).trans_lt (by linarith only [hLeft, hRight])

end C187.PassB
