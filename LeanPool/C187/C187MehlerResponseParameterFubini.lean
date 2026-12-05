/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerRoughResponse
public import LeanPool.C187.C187MehlerRoughUniformBounds

/-! # Mehler response parameter Fubini -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

noncomputable section

private theorem exists_uniform_absoluteResponse_time_bound {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    {K : Set KatoPlane} (hK : IsCompact K) :
    ∃ B : ℝ≥0∞, B < ∞ ∧ ∀ a ∈ K,
      (∫⁻ t in Ioi (0 : ℝ), absoluteMehlerResponseIntegrand ωx ωy δ k w t a) ≤ B := by
  have hDilation : Tendsto (fun t : ℝ => 4*t) (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hc : Continuous (fun t : ℝ => 4*t) := by fun_prop
      simpa only [mul_zero] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      exact mul_pos (by norm_num : (0 : ℝ) < 4) ht
  obtain ⟨l, hl, hlf⟩ := ((show ∀ᶠ l : ℝ in 𝓝[>] (0 : ℝ), l ∈ Ioo (0 : ℝ) 1 from
    Ioo_mem_nhdsGT zero_lt_one).and
    ((hKato.comp hDilation).eventually (Iio_mem_nhds (by simp : (0 : ℝ≥0∞) < ∞)))).exists
  obtain ⟨C, hC, hShort⟩ := absoluteMehlerResponse_short_tail_le_kato k hk hx hy hδ.le hK
  obtain ⟨S, hS, A, hA, hLong⟩ := absoluteMehlerResponse_long_tail_of_heat_bound k hx hy hδ hl.1
  obtain ⟨B, hB, hHeat⟩ := uniform_pairHeatAverage_at_positive_times hw hKato hS
  refine ⟨C * planarKato w (4*l) + A * B * ENNReal.ofReal (Real.exp (-δ*l) / δ), ?_, ?_⟩
  · exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC hlf,
      ENNReal.mul_lt_top (ENNReal.mul_lt_top hA hB) ENNReal.ofReal_lt_top⟩
  · intro a ha
    rw [← Ioc_union_Ioi_eq_Ioi hl.1.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
    exact add_le_add (hShort w hw l hl.2.le a ha) (hLong w hw B (hHeat S le_rfl) l le_rfl a)

attribute [local irreducible] roughMehlerTimeIntegrand in
/-- The exact signed time response is jointly integrable over positive time
and every finite measure of compactly ranging parameters. -/
theorem integrable_roughMehlerTimeIntegrand_compact_parameters {A : Type*}
    [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k)
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (a : A → KatoPlane) (ha : Measurable a)
    {K : Set KatoPlane} (hK : IsCompact K) (hmem : ∀ᵐ x ∂μ, a x ∈ K) :
    Integrable (fun x : A × ℝ => roughMehlerTimeIntegrand ωx ωy δ k w x.2 (a x.1))
      (μ.prod (volume.restrict (Ioi (0 : ℝ)))) := by
  let p (x : A × ℝ) := roughMehlerTimeIntegrand ωx ωy δ k w x.2 (a x.1)
  have hmap : Measurable (fun x : A × ℝ => (x.2, a x.1)) :=
    measurable_snd.prodMk (ha.comp measurable_fst)
  have hp : Measurable p := (measurable_roughMehlerTimeIntegrand hx hy δ k hw).comp hmap
  obtain ⟨B, hB, hb⟩ := exists_uniform_absoluteResponse_time_bound hx hy hδ k hk hw hKato hK
  refine ⟨hp.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, lintegral_prod _ hp.eNorm.aemeasurable]
  refine (lintegral_mono_ae (g := fun _ => B) ?_).trans_lt ?_
  · filter_upwards [hmem] with x hxK
    refine le_trans ?_ (hb (a x) hxK)
    exact setLIntegral_mono' measurableSet_Ioi fun t ht =>
      eNorm_roughMehlerTimeIntegrand_le hx ht k w (a x)
  · rw [lintegral_const]
    exact ENNReal.mul_lt_top hB (measure_lt_top μ univ)

end

end C187.PassB
