/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187MehlerRoughResponse
public import LeanPool.C187.C187MehlerRoughAbsoluteLimit

/-! The literal signed response is the compact-uniform limit of the
actual normalized bump approximations. -/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace C187.PassB

theorem roughMehlerResponse_sub_eq {ωx ωy δ : ℝ} (hx : 0 < ωx) (hy : 0 < ωy)
    (hδ : 0 < δ) (k : ℕ) (hk : 2 ≤ k)
    {u v : KatoPlane → ℝ} (hu : Measurable u) (hv : Measurable v)
    (hKu : Tendsto (planarKato u) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hKv : Tendsto (planarKato v) (𝓝[>] (0 : ℝ)) (𝓝 0)) (a : KatoPlane) :
    roughMehlerResponse ωx ωy δ k u a - roughMehlerResponse ωx ωy δ k v a =
      roughMehlerResponse ωx ωy δ k (fun x => u x - v x) a := by
  have hIu := integrableOn_roughMehlerTimeIntegrand hx hy hδ k hk hu hKu a
  have hIv := integrableOn_roughMehlerTimeIntegrand hx hy hδ k hk hv hKv a
  unfold roughMehlerResponse
  rw [← integral_sub hIu hIv]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hRu := integrable_signedMehlerJet_mul hx hy ht k hu hKu a
  have hRv := integrable_signedMehlerJet_mul hx hy ht k hv hKv a
  dsimp only [roughMehlerTimeIntegrand]
  rw [← mul_sub, ← integral_sub hRu hRv]
  congr 1
  exact integral_congr_ae (ae_of_all _ (fun p => (mul_sub _ _ _).symm))

theorem eNorm_roughMehlerResponse_le_absolute {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (k : ℕ) (w : KatoPlane → ℝ) (a : KatoPlane) :
    ‖roughMehlerResponse ωx ωy δ k w a‖ₑ ≤
      ∫⁻ t in Ioi (0 : ℝ), absoluteMehlerResponseIntegrand ωx ωy δ k w t a := by
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  exact setLIntegral_mono' measurableSet_Ioi
    (fun _ ht => eNorm_roughMehlerTimeIntegrand_le hx ht k w a)

theorem katoMollification_tendstoUniformlyOn_roughMehlerResponse
    {w : KatoPlane → ℝ} (hw : Measurable w)
    (hKato : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0))
    (k : ℕ) (hk : 2 ≤ k) {ωx ωy δ : ℝ}
    (hx : 0 < ωx) (hy : 0 < ωy) (hδ : 0 < δ)
    {K : Set KatoPlane} (hK : IsCompact K) :
    TendstoUniformlyOn (fun n => roughMehlerResponse ωx ωy δ k (katoMollification w n))
      (roughMehlerResponse ωx ωy δ k w) atTop K := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have hLim := katoMollification_absolute_response_limit hw hKato k hk hx hy hδ hK
  have hE : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  filter_upwards [hLim.eventually (Iio_mem_nhds hE)] with n hn
  intro a ha
  have hm : Measurable (katoMollification w n) :=
    measurable_probabilityTranslateAverage (katoBumpMeasure n) hw
  have hKm : Tendsto (planarKato (katoMollification w n)) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    probabilityTranslateAverage_mem_planarKato (katoBumpMeasure n) hw hKato
  have hDiff := roughMehlerResponse_sub_eq hx hy hδ k hk hm hw hKm hKato a
  let d x := katoMollification w n x - w x
  have hB : ‖roughMehlerResponse ωx ωy δ k d a‖ₑ < ENNReal.ofReal ε := by
    refine (eNorm_roughMehlerResponse_le_absolute hx k d a).trans_lt ?_
    exact (le_iSup (fun a : K => ∫⁻ t in Ioi (0 : ℝ),
      absoluteMehlerResponseIntegrand ωx ωy δ k d t a) ⟨a,ha⟩).trans_lt hn
  rw [dist_comm, Real.dist_eq, hDiff]
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mp (by simpa only [Real.eNorm_eq_ofReal_abs] using hB)

end C187.PassB
