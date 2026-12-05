/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerRoughDistribution

/-! A nonzero continuous translated response gives nonzero transverse
rectangle averages at finite positive widths. -/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Topology

namespace C187.PassB

theorem exists_nonzero_transverse_rectangle (F : KatoPlane → ℝ) (hF : Continuous F)
    (a : KatoPlane) (ha : F a ≠ 0) :
    ∃ d > (0 : ℝ),
      (∫ u in Icc (-d/2) (d/2), ∫ v in Icc (-d/2) (d/2), F (a.1, a.2+v-u)) ≠ 0 := by
  let G (y : ℝ) := F a * F (a.1,y)
  let c : ℝ := (F a)^2/2
  have hc : 0 < c := half_pos (sq_pos_of_ne_zero ha)
  have hGa : c < G a.2 := by
    have h := sq_pos_of_ne_zero ha
    dsimp [c, G]
    nlinarith [show (a.1,a.2) = a from Prod.eta a]
  have hG : Continuous G := continuous_const.mul (hF.comp (continuous_const.prodMk continuous_id))
  obtain ⟨r, hr, hrG⟩ := Metric.mem_nhds_iff.mp
    ((hG.tendsto a.2).eventually (Ioi_mem_nhds hGa))
  let d := r/2
  have hd : 0 < d := half_pos hr
  let I := Icc (-d/2) (d/2)
  let μ := (volume : Measure ℝ).restrict I
  let H (q : ℝ × ℝ) := F (a.1,a.2+q.2-q.1)
  have hC : Continuous H := hF.comp
    (continuous_const.prodMk ((continuous_const.add continuous_snd).sub continuous_fst))
  have hInt : Integrable H (μ.prod μ) := by
    change Integrable H (((volume : Measure ℝ).restrict I).prod ((volume : Measure ℝ).restrict I))
    rw [Measure.prod_restrict]
    exact hC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hLen : μ univ = ENNReal.ofReal d := by
    change volume.restrict I univ = _
    rw [Measure.restrict_apply_univ]
    change volume (Icc (-d/2) (d/2)) = _
    rw [Real.volume_Icc]
    congr 1
    ring
  let : IsFiniteMeasure μ := ⟨by rw [hLen]; exact ENNReal.ofReal_lt_top⟩
  have hDom (q : ℝ × ℝ) (hq : q ∈ I ×ˢ I) : c ≤ F a * H q := by
    have hqB : a.2+q.2-q.1 ∈ ball a.2 r := by
      rw [mem_ball, Real.dist_eq, abs_lt]
      constructor <;> linarith [hq.1.1,hq.1.2,hq.2.1,hq.2.2,hr,show d = r/2 from rfl]
    exact (hrG hqB).le
  have hDomAE : ∀ᵐ q ∂μ.prod μ, c ≤ F a * H q := by
    change ∀ᵐ q ∂(((volume : Measure ℝ).restrict I).prod ((volume : Measure ℝ).restrict I)),
      c ≤ F a * H q
    rw [Measure.prod_restrict]
    exact (ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono hDom
  have hPos : 0 < ∫ _ : ℝ × ℝ, c ∂μ.prod μ := by
    rw [integral_const, Measure.real, ← univ_prod_univ, Measure.prod_prod, hLen, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal hd.le, smul_eq_mul]
    positivity
  have hP := hPos.trans_le (integral_mono_ae (integrable_const c) (hInt.const_mul (F a)) hDomAE)
  have hN : (∫ q, H q ∂μ.prod μ) ≠ 0 := by
    intro hz
    rw [integral_const_mul, hz, mul_zero] at hP
    exact (lt_irrefl 0) hP
  refine ⟨d, hd, ?_⟩
  rw [integral_prod H hInt] at hN
  exact hN

theorem exists_nonzero_passB_response_rectangle
    {N M : ℕ} (hN : 2 ≤ N) (hM : 2 ≤ M) {ωx ωy : ℝ} (hx : 0 < ωx)
    (hy : ((max N M - 1 : ℕ) : ℝ) * ωx < ωy) {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hNon : ¬ ∃ f h : ℝ → ℝ, LocallyIntegrable f volume ∧ LocallyIntegrable h volume ∧
      ∀ᵐ z ∂volume, w z = f z.1 + h z.2) :
    let k := N + M - 2
    let δ := 2*ωy-(k : ℝ) * ωx
    ∃ a : KatoPlane, ∃ d > (0 : ℝ),
      (∫ u in Icc (-d/2) (d/2), ∫ v in Icc (-d/2) (d/2),
        roughMehlerResponse ωx ωy δ k w (a.1,a.2+v-u)) ≠ 0 := by
  let k := N + M - 2
  let δ := 2*ωy-(k : ℝ) * ωx
  have hy₀ : 0 < ωy := lt_of_le_of_lt (mul_nonneg (by positivity) hx.le) hy
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hK : k ≤ 2*(max N M-1) := by dsimp [k]; omega
  have hKR : (k : ℝ) ≤ 2*((max N M-1 : ℕ) : ℝ) := by exact_mod_cast hK
  have hδ : 0 < δ := by
    have hM := mul_le_mul_of_nonneg_right hKR hx.le
    dsimp [δ]
    linarith
  obtain ⟨a, ha⟩ := exists_nonzero_roughMehlerResponse_of_not_ae_additive hx hy₀ hδ k hk hw
      hKato hNon
  obtain ⟨d, hd, hRect⟩ := exists_nonzero_transverse_rectangle _
    (continuous_roughMehlerResponse hx hy₀ hδ k hk hw hKato) a ha
  exact ⟨a,d,hd,hRect⟩

end C187.PassB
