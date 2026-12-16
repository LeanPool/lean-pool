/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.Noise.Resampling
public import Mathlib.Probability.Moments.Covariance
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.CellRefreshCodes
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.CommonFirstCoupling

/-! # Covariance under regional resampling

The covariance in Proposition `polylower` is expressed using the original
and refreshed samples of the unconditioned coupling. -/

public section

open IsotropicVariance IsotropicVariance.Paper IsotropicVariance.Infra MeasureTheory
  ProbabilityTheory Set Filter
open scoped ENNReal

namespace FPPFluctuations.PolyLower

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

private theorem integral_old_mul_new {d : ℕ} (N : NoiseModel d) {S : Set (Pt d)}
    (hS : MeasurableSet S) (hNull : volume (frontier S) = 0)
    {F R : N.Ω → ℝ} (hF : AEMeasurable F N.P) (hR : Measurable[N.info S] R) :
    (∫ p, F p.1 * R p.2 ∂Noise.resampleLaw N S) =
      (∫ ω, F ω ∂N.P) * (∫ ω, R ω ∂N.P) := by
  let f := hF.mk F
  have hf : Measurable f := hF.measurable_mk
  have hr : Measurable R := hR.mono (N.info_le S) le_rfl
  have hOld := Noise.resampleLaw_old N S
  have hEq : (fun p : N.Ω × N.Ω => F p.1) =ᵐ[Noise.resampleLaw N S] fun p => f p.1 :=
    hOld.quasiMeasurePreserving.ae_eq_comp hF.ae_eq_mk
  have hMap := IsotropicVariance.Paper.Proofs.Classical.map_resampleLaw_old_code_eq_prod
    N hS hNull hf hR
  calc
    _ = ∫ p, f p.1 * R p.2 ∂Noise.resampleLaw N S :=
      integral_congr_ae (hEq.mul (EventuallyEq.rfl))
    _ = ∫ q : ℝ × ℝ, q.1 * q.2
        ∂(Noise.resampleLaw N S).map (fun p => (f p.1, R p.2)) :=
      (integral_map_of_stronglyMeasurable (hf.comp measurable_fst |>.prodMk (hr.comp
        measurable_snd))
        (measurable_fst.mul measurable_snd).stronglyMeasurable).symm
    _ = (∫ x, x ∂N.P.map f) * (∫ x, x ∂N.P.map R) := by
      rw [hMap]
      exact integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x)
    _ = (∫ ω, F ω ∂N.P) * (∫ ω, R ω ∂N.P) := by
      have hi : StronglyMeasurable (fun x : ℝ => x) := stronglyMeasurable_id
      rw [integral_map_of_stronglyMeasurable hf hi, integral_map_of_stronglyMeasurable hr hi,
        integral_congr_ae hF.ae_eq_mk]

/-- Covariance equals the refreshed local observable times the change in the old
observable, averaged over the regional resampling law. -/
theorem covariance_eq_integral_resampleLaw {d : ℕ} (N : NoiseModel d) {S : Set (Pt d)}
    (hS : MeasurableSet S) (hNull : volume (frontier S) = 0)
    {F R : N.Ω → ℝ} (hF : MemLp F 2 N.P) (hRi : MemLp R 2 N.P)
    (hR : Measurable[N.info S] R) :
    cov[F, R; N.P] = ∫ p, (F p.2 - F p.1) * R p.2 ∂Noise.resampleLaw N S := by
  have hOld := Noise.resampleLaw_old N S
  have hNew := Noise.resampleLaw_new N S
  have h1 := hF.comp_measurePreserving hOld
  have h2 := hF.comp_measurePreserving hNew
  have h3 := hRi.comp_measurePreserving hNew
  have hNewIntegral : (∫ p, F p.2 * R p.2 ∂Noise.resampleLaw N S) =
      ∫ ω, F ω * R ω ∂N.P := by
    have hMeas : AEStronglyMeasurable (fun ω => F ω * R ω) N.P :=
      hF.aestronglyMeasurable.mul hRi.aestronglyMeasurable
    rw [← hNew.map_eq] at hMeas
    rw [← integral_map hNew.measurable.aemeasurable hMeas, hNew.map_eq]
  rw [covariance_eq_sub hF hRi]
  simp_rw [sub_mul]
  have hi2 : Integrable (fun p : N.Ω × N.Ω => F p.2 * R p.2) (Noise.resampleLaw N S) :=
    h2.integrable_mul h3
  have hi1 : Integrable (fun p : N.Ω × N.Ω => F p.1 * R p.2) (Noise.resampleLaw N S) :=
    h1.integrable_mul h3
  rw [integral_sub hi2 hi1, hNewIntegral,
    integral_old_mul_new N hS hNull hF.aemeasurable hR]
  rfl

/-- The resampling law conditioned on the new sample belonging to a regional event. -/
@[expose] noncomputable def fastPairLaw {d : ℕ} (N : NoiseModel d)
    (S : Set (Pt d)) (G : Set N.Ω) : Measure (N.Ω × N.Ω) :=
  (N.P G)⁻¹ • (Noise.resampleLaw N S).restrict (Prod.snd ⁻¹' G)

/-- Conditioning a refreshed regional event preserves the old sample's law. -/
theorem fastPairLaw_map_fst {d : ℕ} (N : NoiseModel d) {S : Set (Pt d)}
    {G : Set N.Ω} (hS : MeasurableSet S) (hNull : volume (frontier S) = 0)
    (hG : MeasurableSet[N.info S] G) (hp : 0 < N.P G) :
    (fastPairLaw N S G).map Prod.fst = N.P := by
  classical
  have hC : MeasurableSet G := (N.info_le S) G hG
  let R : N.Ω → ℝ := G.indicator (fun _ => 1)
  have hR : Measurable[N.info S] R := measurable_const.indicator hG
  have hMap := IsotropicVariance.Paper.Proofs.Classical.map_resampleLaw_old_code_eq_prod
    N hS hNull (F := id) measurable_id hR
  have hRG : R ⁻¹' ({1} : Set ℝ) = G := by
    ext x
    by_cases hx : x ∈ G <;> simp [R, hx]
  ext A hA
  rw [fastPairLaw, Measure.map_smul _ measurable_fst.aemeasurable, FunLike.coe_smul, Pi.smul_apply,
    Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
  have hPre : (fun p : N.Ω × N.Ω => (id p.1, R p.2)) ⁻¹' (A ×ˢ ({1} : Set ℝ)) =
      Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' G := by
    ext p
    change (p.1 ∈ A ∧ p.2 ∈ R ⁻¹' ({1} : Set ℝ)) ↔ p.1 ∈ A ∧ p.2 ∈ G
    rw [hRG]
  have hRect := congrArg (fun μ : Measure (N.Ω × ℝ) => μ (A ×ˢ ({1} : Set ℝ))) hMap
  have hMeas : Measurable (fun p : N.Ω × N.Ω => (id p.1, R p.2)) :=
    (measurable_id.comp measurable_fst).prodMk ((hR.mono (N.info_le S) le_rfl).comp measurable_snd)
  rw [Measure.map_apply hMeas (hA.prod (measurableSet_singleton _)), hPre, Measure.prod_prod,
  Measure.map_id,
      Measure.map_apply (hR.mono (N.info_le S) le_rfl) (measurableSet_singleton _), hRG] at hRect
  change (N.P G)⁻¹ * (Noise.resampleLaw N S) (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' G) = N.P A
  rw [hRect, mul_comm (N.P A), ← mul_assoc, ENNReal.inv_mul_cancel hp.ne' (measure_ne_top N.P G),
    one_mul]

/-- Covariance is the probability of the local event times the mean change
under the normalized restriction of the resampling law. -/
theorem covariance_eq_mul_integral_fastPairLaw {d : ℕ} (N : NoiseModel d) {S : Set (Pt d)}
    {G : Set N.Ω} (hS : MeasurableSet S) (hNull : volume (frontier S) = 0)
    (hG : MeasurableSet[N.info S] G) (hp : 0 < N.P G)
    {F : N.Ω → ℝ} (hF : MemLp F 2 N.P) :
    cov[F, G.indicator (fun _ => 1); N.P] = (N.P G).toReal *
      ∫ p, F p.2 - F p.1 ∂fastPairLaw N S G := by
  classical
  have hC := (N.info_le S) G hG
  have hR : Measurable[N.info S] (G.indicator (fun _ : N.Ω => (1 : ℝ))) :=
    measurable_const.indicator hG
  have hRi : MemLp (G.indicator (fun _ : N.Ω => (1 : ℝ))) 2 N.P :=
    (memLp_const (1 : ℝ)).indicator hC.nullMeasurableSet
  rw [covariance_eq_integral_resampleLaw N hS hNull hF hRi hR, fastPairLaw, integral_smul_measure,
    smul_eq_mul, ← mul_assoc, ← ENNReal.toReal_mul, ENNReal.mul_inv_cancel hp.ne' (measure_ne_top
    N.P G),
    ENNReal.toReal_one, one_mul, ← integral_indicator (measurable_snd hC)]
  congr 1
  funext p
  by_cases hx : p.2 ∈ G
  · have hx' : p ∈ Prod.snd ⁻¹' G := hx
    rw [indicator_of_mem hx, indicator_of_mem hx', mul_one]
  · have hx' : p ∉ Prod.snd ⁻¹' G := hx
    rw [indicator_of_notMem hx, indicator_of_notMem hx', mul_zero]

private theorem fastPairLaw_integrable_change {d : ℕ} (N : NoiseModel d)
    (S : Set (Pt d)) {G : Set N.Ω} (hp : 0 < N.P G) {F : N.Ω → ℝ}
    (hF : Integrable F N.P) :
    Integrable (fun p : N.Ω × N.Ω => F p.2 - F p.1) (fastPairLaw N S G) := by
  have hOld := (Noise.resampleLaw_old N S).integrable_comp hF.aestronglyMeasurable |>.mpr hF
  have hNew := (Noise.resampleLaw_new N S).integrable_comp hF.aestronglyMeasurable |>.mpr hF
  exact (hNew.sub hOld).restrict.smul_measure (ENNReal.inv_ne_top.mpr hp.ne')

/-- All conditioned replacements can use one common old sample. The expected
sum of the changes, multiplied by the common event probability, is the sum of
the original covariances. -/
theorem exists_fast_coupling_sum_covariance {d k : ℕ} (N : NoiseModel d)
    (S : Fin k → Set (Pt d)) (hS : ∀ i, MeasurableSet (S i))
    (hNull : ∀ i, volume (frontier (S i)) = 0)
    (G : Fin k → Set N.Ω) (hG : ∀ i, MeasurableSet[N.info (S i)] (G i))
    {p : ℝ≥0∞} (hp : 0 < p) (hProb : ∀ i, N.P (G i) = p)
    {F : N.Ω → ℝ} (hF : MemLp F 2 N.P) :
    ∃ Q : Measure (N.Ω × (Fin k → N.Ω)), IsProbabilityMeasure Q ∧ Q.map Prod.fst = N.P ∧
      (∀ i, Q.map (fun x => (x.1, x.2 i)) = fastPairLaw N (S i) (G i)) ∧
      Integrable (fun x => ∑ i, (F (x.2 i) - F x.1)) Q ∧
      (∑ i, cov[F, (G i).indicator (fun _ => 1); N.P]) =
        p.toReal * ∫ x, ∑ i, (F (x.2 i) - F x.1) ∂Q := by
  let q := fun i => fastPairLaw N (S i) (G i)
  have hpos (i : Fin k) : 0 < N.P (G i) := (hProb i).symm ▸ hp
  have hFirst (i : Fin k) : (q i).map Prod.fst = N.P :=
    fastPairLaw_map_fst N (hS i) (hNull i) (hG i) (hpos i)
  let (i : Fin k) : IsProbabilityMeasure (q i) := ⟨by
    have h := congrArg (fun μ : Measure N.Ω => μ univ) (hFirst i)
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ, preimage_univ, measure_univ]
    using h⟩
  let : Nonempty N.Ω := nonempty_of_isProbabilityMeasure N.P
  obtain ⟨Q, hQ, hOld, hPairs⟩ :=
    IsotropicVariance.Paper.Proofs.Classical.exists_common_first_coupling N.P q hFirst
  let changeOf := fun x : N.Ω × N.Ω => F x.2 - F x.1
  let π := fun (i : Fin k) (x : N.Ω × (Fin k → N.Ω)) => (x.1, x.2 i)
  have hπ (i : Fin k) : Measurable (π i) :=
    measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  have hD (i : Fin k) : Integrable changeOf (q i) :=
    fastPairLaw_integrable_change N (S i) (hpos i) (hF.integrable (by norm_num))
  have hPres (i : Fin k) : MeasurePreserving (π i) Q (q i) := ⟨hπ i, hPairs i⟩
  have hInt (i : Fin k) : Integrable (changeOf ∘ π i) Q :=
    ((hPres i).integrable_comp (hD i).aestronglyMeasurable).mpr (hD i)
  refine ⟨Q, hQ, hOld, hPairs, integrable_finsetSum _ (fun i _ => hInt i), ?_⟩
  change _ = p.toReal * ∫ x, ∑ i, (changeOf ∘ π i) x ∂Q
  rw [integral_finsetSum _ (fun i _ => hInt i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [covariance_eq_mul_integral_fastPairLaw N (hS i) (hNull i) (hG i) (hpos i) hF, hProb i]
  congr 1
  have hMi : AEStronglyMeasurable changeOf (Q.map (π i)) :=
    (hPairs i).symm ▸ (hD i).aestronglyMeasurable
  have hMap := integral_map (hπ i).aemeasurable hMi
  change (∫ y, changeOf y ∂Q.map (fun x => (x.1, x.2 i))) =
      ∫ x, (changeOf ∘ π i) x ∂Q at hMap
  rw [hPairs i] at hMap
  exact hMap

end FPPFluctuations.PolyLower
