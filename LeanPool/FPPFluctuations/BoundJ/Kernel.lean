/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.BoundJ.Defs
import LeanPool.FPPFluctuations.BoundJ.D5
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Gain.BridgeInfo
import LeanPool.FPPFluctuations.IsotropicVariance.Paper.Proofs.Classical.SigmaPairIndependent
import Mathlib.Analysis.Convex.Measure
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Conditional resampling in the fresh test and contact bound

Kernel averaging, localization, and the independence estimate for erasing a ball.
-/

public section

open IsotropicVariance IsotropicVariance.Paper MeasureTheory ProbabilityTheory Set Metric
open scoped ENNReal MeasureTheory ProbabilityTheory

namespace FPPFluctuations.BoundJ

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- The kernel mass averages to at most the outer probability, for any set `B`
(`toMeasurable` and the marginal identity for the integrated kernel). -/
theorem lintegral_sigmaKernel_le {m : ℕ} (X : Setting.{u} m) (K : Set (Pt m)) (B : Set X.Ω) :
    ∫⁻ ω, Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω B ∂X.P ≤ X.P B := by
  let T := toMeasurable X.P B
  let κ := Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P
  let Q : @Measure X.Ω (X.info Kᶜ) := @Measure.map X.Ω X.Ω X.measurableSpace (X.info Kᶜ) id X.P
  have hT : MeasurableSet T := measurableSet_toMeasurable _ _
  have hid : @Measurable X.Ω X.Ω _ (X.info Kᶜ) id := measurable_id'' (X.info_le _)
  calc
    (∫⁻ ω, κ ω B ∂X.P) ≤ ∫⁻ ω, κ ω T ∂X.P :=
      lintegral_mono fun ω => measure_mono (subset_toMeasurable _ _)
    _ = @lintegral X.Ω (X.info Kᶜ) Q (fun ω => κ ω T) :=
      (@lintegral_map X.Ω X.Ω X.measurableSpace (X.info Kᶜ) X.P _ id
        (κ.measurable_coe hT) hid).symm
    _ = (κ ∘ₘ Q) T := (Measure.bind_apply (m := Q) hT κ.aemeasurable).symm
    _ = X.P T := congrArg (fun μ : Measure X.Ω => μ T)
      (Proofs.Classical.sigmaKernel_comp_map X.P (X.info_le Kᶜ))
    _ = X.P B := measure_toMeasurable _

/-- The kernel mass of a measurable set is a measurable function of the old field (it is
`info Kᶜ`-measurable). -/
theorem measurable_sigmaKernel_apply {m : ℕ} (X : Setting.{u} m) (K : Set (Pt m))
    {B : Set X.Ω} (hB : MeasurableSet B) :
    Measurable fun ω => Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω B :=
  ((Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P).measurable_coe hB).mono (X.info_le _) le_rfl

/-- A `P`-null set of new fields is kernel-null for `P`-a.e. old field (from
`lintegral_sigmaKernel_le`). Used to transport the a.s. statements of FRESH-a/b to the kernel. -/
theorem ae_ae_sigmaKernel_of_ae {m : ℕ} (X : Setting.{u} m) (K : Set (Pt m)) {q : X.Ω → Prop}
    (hq : ∀ᵐ ω' ∂X.P, q ω') :
    ∀ᵐ ω ∂X.P, ∀ᵐ ω' ∂Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω, q ω' := by
  let N := toMeasurable X.P {ω' | ¬q ω'}
  have hN : X.P N = 0 := (measure_toMeasurable _).trans (ae_iff.mp hq)
  have hmeas : MeasurableSet N := measurableSet_toMeasurable _ _
  have hz : (∫⁻ ω, Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω N ∂X.P) = 0 :=
    le_antisymm ((lintegral_sigmaKernel_le X K N).trans_eq hN) zero_le
  filter_upwards [(lintegral_eq_zero_iff (measurable_sigmaKernel_apply X K hmeas)).mp hz]
    with ω hω
  exact ae_iff.mpr (measure_mono_null (subset_toMeasurable _ _) hω)

/-- **Fresh tests to probabilities** (l.757–760, "sum these conditional probabilities over all
candidate choices; there is no need to identify the successful rectangle measurably"): if a.s. on
`E` some candidate `i ∈ F` has kernel mass at least `q` on `W i`, then
`P(E) ≤ q⁻¹ ∑_{i ∈ F} P(W i)`. No measurability of `E` or `W i` is needed. -/
theorem measure_le_sum_of_sigmaKernel {m : ℕ} (X : Setting.{u} m) {ι : Type*} (F : Finset ι)
    (K : ι → Set (Pt m)) (W : ι → Set X.Ω) (E : Set X.Ω) {q : ℝ≥0∞} (hq : q ≠ 0)
    (hE : ∀ᵐ ω ∂X.P, ω ∈ E →
      ∃ i ∈ F, q ≤ Infra.Resampling.sigmaKernel (X.info (K i)ᶜ) X.P ω (W i)) :
    X.P E ≤ q⁻¹ * ∑ i ∈ F, X.P (W i) := by
  classical
  by_cases hq1 : q ≤ 1
  · let T := fun i => toMeasurable X.P (W i)
    let f := fun i ω => Infra.Resampling.sigmaKernel (X.info (K i)ᶜ) X.P ω (T i)
    have hf (i : ι) : Measurable (f i) :=
      measurable_sigmaKernel_apply X (K i) (measurableSet_toMeasurable _ _)
    have hs : Measurable fun ω => ∑ i ∈ F, f i ω :=
      Finset.measurable_sum _ fun i _ => hf i
    have hbound : X.P E ≤ X.P {ω | q ≤ ∑ i ∈ F, f i ω} := by
      apply measure_mono_ae
      filter_upwards [hE] with ω hω hmem
      obtain ⟨i, hi, hqle⟩ := hω hmem
      have hqi : q ≤ f i ω := hqle.trans (measure_mono (subset_toMeasurable X.P (W i)))
      exact hqi.trans (Finset.single_le_sum (f := fun j => f j ω) (fun _ _ => zero_le) hi)
    have hmarkov := mul_meas_ge_le_lintegral hs q (μ := X.P)
    have hint : (∫⁻ ω, ∑ i ∈ F, f i ω ∂X.P) ≤ ∑ i ∈ F, X.P (W i) := by
      rw [lintegral_finsetSum _ (fun i _ => hf i)]
      exact Finset.sum_le_sum fun i _ =>
        (lintegral_sigmaKernel_le X (K i) (T i)).trans_eq (measure_toMeasurable _)
    calc
      X.P E ≤ X.P {ω | q ≤ ∑ i ∈ F, f i ω} := hbound
      _ = q⁻¹ * (q * X.P {ω | q ≤ ∑ i ∈ F, f i ω}) := by
        rw [← mul_assoc, ENNReal.inv_mul_cancel hq (ne_top_of_le_ne_top ENNReal.one_ne_top hq1),
          one_mul]
      _ ≤ q⁻¹ * ∑ i ∈ F, X.P (W i) := mul_le_mul_right (hmarkov.trans hint) _
  · have hnull : ∀ᵐ ω ∂X.P, ω ∉ E := by
      filter_upwards [hE] with ω hω hmem
      obtain ⟨i, _, hi⟩ := hω hmem
      apply hq1
      refine hi.trans ?_
      let κ := Infra.Resampling.sigmaKernel (X.info (K i)ᶜ) X.P
      have : IsMarkovKernel κ := by unfold κ Infra.Resampling.sigmaKernel; infer_instance
      change κ ω (W i) ≤ 1
      exact (measure_mono (subset_univ _)).trans_eq (measure_univ (μ := κ ω))
    rw [show X.P E = 0 by simpa only [not_not, ofPred_mem_eq] using ae_iff.mp hnull]
    exact zero_le

/-- Restricting an integral to an event in an independent σ-algebra contributes only the
probability of that event. -/
private theorem setIntegral_eq_mul_of_indep {Ω : Type*} [M : MeasurableSpace Ω]
    {μ : Measure Ω} {U V : MeasurableSpace Ω} (hU : U ≤ M) (hV : V ≤ M)
    (hindep : Indep U V μ) {f : Ω → ℝ} (hf : Measurable[U] f)
    {B : Set Ω} (hB : MeasurableSet[V] B) :
    (∫ ω in B, f ω ∂μ) = (∫ ω, f ω ∂μ) * μ.real B := by
  let g : Ω → ℝ := B.indicator 1
  have hg : Measurable[V] g := measurable_const.indicator hB
  have hfg : IndepFun f g μ :=
    (IndepFun_iff_Indep f g μ).2 (indep_of_indep_of_le hindep hf.comap_le hg.comap_le)
  have hmul := hfg.integral_fun_mul_eq_mul_integral
    (hf.mono hU le_rfl).aestronglyMeasurable (hg.mono hV le_rfl).aestronglyMeasurable
  have hgm : @MeasurableSet Ω M B := hV _ hB
  rw [show (∫ ω, g ω ∂μ) = μ.real B from integral_indicator_one hgm] at hmul
  rw [← integral_indicator hgm, ← hmul]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω => by
    by_cases hω : ω ∈ B <;> simp [g, hω]

/-- Conditioning a locally measurable function on some of the local information gives the
same testing integrals after adjoining independent exterior information. -/
private theorem setIntegral_condExp_of_indep_sup {Ω : Type*} [M : MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {L U V : MeasurableSpace Ω}
    (hLU : L ≤ U) (hU : U ≤ M) (hV : V ≤ M) (hindep : Indep U V μ)
    {f : Ω → ℝ} (hf : Measurable[U] f) (hfi : Integrable f μ)
    {S : Set Ω} (hS : MeasurableSet[L ⊔ V] S) :
    (∫ ω in S, μ[f | L] ω ∂μ) = ∫ ω in S, f ω ∂μ := by
  let g := μ[f | L]
  have hgi : Integrable g μ := integrable_condExp
  have hg : Measurable[L] g := stronglyMeasurable_condExp.measurable
  have hL := hLU.trans hU
  have hsup : L ⊔ V ≤ M := sup_le hL hV
  let C : Set (Set Ω) :=
    {s | ∃ A B, MeasurableSet[L] A ∧ MeasurableSet[V] B ∧ s = A ∩ B}
  have hgen : L ⊔ V = MeasurableSpace.generateFrom C := by
    apply le_antisymm
    · refine sup_le (fun A hA => ?_) (fun B hB => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          (show A ∈ C from ⟨A, univ, hA, .univ, (inter_univ A).symm⟩)
      · exact MeasurableSpace.measurableSet_generateFrom
          (show B ∈ C from ⟨univ, B, .univ, hB, (univ_inter B).symm⟩)
    · apply MeasurableSpace.generateFrom_le
      rintro s ⟨A, B, hA, hB, rfl⟩
      exact ((le_sup_left : L ≤ L ⊔ V) _ hA).inter ((le_sup_right : V ≤ L ⊔ V) _ hB)
  have hpi : IsPiSystem C := by
    rintro s ⟨A, B, hA, hB, rfl⟩ t ⟨A', B', hA', hB', rfl⟩ _
    exact ⟨A ∩ A', B ∩ B', hA.inter hA', hB.inter hB', inter_inter_inter_comm _ _ _ _⟩
  have hfactor (A B : Set Ω) (hA : MeasurableSet[L] A) (hB : MeasurableSet[V] B)
      (v : Ω → ℝ) (hv : Measurable[U] v) :
      (∫ ω in A ∩ B, v ω ∂μ) = (∫ ω in A, v ω ∂μ) * μ.real B := by
    rw [← Measure.restrict_restrict (hL _ hA), ← integral_indicator (hL _ hA),
      @setIntegral_eq_mul_of_indep Ω M μ U V hU hV hindep _ (hv.indicator (hLU _ hA)) B hB,
      integral_indicator (hL _ hA)]
  change (∫ ω in S, g ω ∂μ) = _
  refine MeasurableSpace.induction_on_inter
    (C := fun s _ => (∫ ω in s, g ω ∂μ) = ∫ ω in s, f ω ∂μ)
    hgen hpi (by rw [setIntegral_empty, setIntegral_empty]) ?_ ?_ ?_ S hS
  · rintro s ⟨A, B, hA, hB, rfl⟩
    rw [hfactor A B hA hB g (hg.mono hLU le_rfl), hfactor A B hA hB f hf,
      setIntegral_condExp hL hfi hA]
  · intro s hs heq
    have hgcompl := setIntegral_compl (hsup _ hs) hgi
    have hfcompl := setIntegral_compl (hsup _ hs) hfi
    rw [heq, integral_condExp hL] at hgcompl
    exact hgcompl.trans hfcompl.symm
  · intro s hd hs heq
    rw [integral_iUnion (fun i => hsup _ (hs i)) hd hgi.integrableOn,
      integral_iUnion (fun i => hsup _ (hs i)) hd hfi.integrableOn]
    exact tsum_congr heq

/-- **Localization of the kernel** (l.685–686, R2-4): for an event `G` of the noise in a Borel
set `Q ⊇ K` (both Borel with null frontier), the kernel mass of `G` given the noise outside `K` is
  a.s.
equal to an `info Q`-measurable function. Proof: `info Kᶜ` is a.s. inside
`info (Q \ K) ⊔ info Qᶜ` (`info_union_le_aeClosure`), `info Q` is independent of `info Qᶜ`
(`indep_info_compl`), so the conditional expectation given `info Kᶜ` equals the one given
`info (Q \ K)` (`sigmaKernel_condExp`). -/
theorem exists_info_version_sigmaKernel {m : ℕ} (X : Setting.{u} m) {K Q : Set (Pt m)}
    (hK : MeasurableSet K) (hQ : MeasurableSet Q) (hKQ : K ⊆ Q)
    (hKfr : volume (frontier K) = 0) (hQfr : volume (frontier Q) = 0)
    {G : Set X.Ω} (hG : MeasurableSet[X.info Q] G) :
    ∃ f : X.Ω → ℝ≥0∞, Measurable[X.info Q] f ∧
      ∀ᵐ ω ∂X.P, Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P ω G = f ω := by
  let L := X.info (Q \ K)
  let U := X.info Q
  let V := X.info Qᶜ
  let _ : MeasurableSpace X.Ω := X.measurableSpace
  have hLU : L ≤ U := X.info_mono sdiff_subset
  have hLW : L ≤ X.info Kᶜ := X.info_mono fun _ hx => hx.2
  have hW : X.info Kᶜ ≤ X.measurableSpace := X.info_le _
  have hindep : Indep U V X.P := Proofs.Gain.Bridge.indep_info_compl X.toNoiseModel hQ hQfr
  have hfr : volume (frontier (Q \ K)) = 0 := by
    have hsub : frontier (Q \ K) ⊆ frontier Q ∪ frontier K := by
      rw [Set.sdiff_eq]
      refine (frontier_inter_subset Q Kᶜ).trans (union_subset_union inter_subset_left ?_)
      rw [frontier_compl]
      exact inter_subset_right
    exact measure_mono_null hsub (measure_union_null hQfr hKfr)
  have hunion : (Q \ K) ∪ Qᶜ = Kᶜ := by
    rw [Set.sdiff_eq, inter_union_distrib_right, union_compl_self, univ_inter]
    exact union_eq_left.mpr (compl_subset_compl.mpr hKQ)
  have hclosure : X.info Kᶜ ≤ Proofs.Gain.Bridge.aeClosure (L ⊔ V) X.P := by
    have hd : Disjoint (Q \ K) Qᶜ := disjoint_compl_right.mono_left sdiff_subset
    have hh := Proofs.Gain.Bridge.info_union_le_aeClosure X.toNoiseModel
      (hQ.diff hK) hfr hQ.compl (by rwa [frontier_compl]) hd
    rwa [hunion] at hh
  let f : X.Ω → ℝ := G.indicator 1
  have hf : Measurable[U] f := measurable_const.indicator hG
  have hGm : @MeasurableSet X.Ω X.measurableSpace G := X.info_le _ _ hG
  have hfi : Integrable f X.P := (integrable_const (1 : ℝ)).indicator hGm
  let g := X.P[f | L]
  have hg : StronglyMeasurable[L] g := stronglyMeasurable_condExp
  have hgw : g =ᵐ[X.P] X.P[f | X.info Kᶜ] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hW hfi
      (fun _ _ _ => integrable_condExp.integrableOn) ?_ (hg.mono hLW).aestronglyMeasurable
    intro S hS _
    obtain ⟨T, hT, hST⟩ := Proofs.Gain.Bridge.measurableSet_aeClosure_iff.mp (hclosure _ hS)
    rw [setIntegral_congr_set hST, setIntegral_congr_set hST]
    exact setIntegral_condExp_of_indep_sup hLU (X.info_le Q) (X.info_le Qᶜ) hindep hf hfi hT
  refine ⟨fun ω => ENNReal.ofReal (g ω), (hg.mono hLU).measurable.ennreal_ofReal, ?_⟩
  let κ := Infra.Resampling.sigmaKernel (X.info Kᶜ) X.P
  have : IsMarkovKernel κ := by unfold κ Infra.Resampling.sigmaKernel; infer_instance
  filter_upwards [hgw.trans (Infra.Resampling.sigmaKernel_condExp (X.info Kᶜ) X.P hW hfi)]
    with ω hω
  change g ω = ∫ x, f x ∂κ ω at hω
  change κ ω G = ENNReal.ofReal (g ω)
  rw [hω, integral_indicator_one hGm, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top (κ ω) G)]

/-- The rectangle `ℛ` is a Borel set. -/
theorem measurableSet_gateRect (p : Pt 1) (θ σ K P ℓ H : ℝ) :
    MeasurableSet (Gate.gateRect p θ σ K P ℓ H) := by
  have htr : Continuous Strip.trv := by
    unfold Strip.trv Pt.tr
    fun_prop
  have hxi : Continuous (Gate.xi p θ) :=
    ((Pt.continuous_lon.sub continuous_const).mul continuous_const).add
      ((htr.sub continuous_const).mul continuous_const)
  have heta : Continuous (Gate.eta p θ) :=
    ((htr.sub continuous_const).mul continuous_const).sub
      ((Pt.continuous_lon.sub continuous_const).mul continuous_const)
  exact ((isClosed_le continuous_const hxi).inter ((isClosed_le hxi continuous_const).inter
    (isClosed_le (heta.sub continuous_const).abs continuous_const))).measurableSet

/-- The frontier of the rectangle `ℛ` is Lebesgue-null (four segments). With
`measurableSet_gateRect` this gives `Indep (info ℛ) (info ℛᶜ)` by `indep_info_compl`. -/
theorem volume_frontier_gateRect (p : Pt 1) (θ σ K P ℓ H : ℝ) :
    volume (frontier (Gate.gateRect p θ σ K P ℓ H)) = 0 := by
  apply Convex.addHaar_frontier volume
  intro x hx y hy a b ha hb hab
  change _ ∧ _ ∧ _ at hx hy ⊢
  have hxi : Gate.xi p θ (a • x + b • y) = a * Gate.xi p θ x + b * Gate.xi p θ y := by
    simp only [Gate.xi, Strip.trv, Pt.lon_add, Pt.lon_smul, Pt.tr_add_apply, Pt.tr_smul_apply]
    linear_combination ((Pt.lon p) * Real.cos θ + (Pt.tr p).ofLp 0 * Real.sin θ) * hab
  have heta : Gate.eta p θ (a • x + b • y) - σ * K * Real.sqrt (ℓ * H) =
      a * (Gate.eta p θ x - σ * K * Real.sqrt (ℓ * H)) +
        b * (Gate.eta p θ y - σ * K * Real.sqrt (ℓ * H)) := by
    simp only [Gate.eta, Strip.trv, Pt.lon_add, Pt.lon_smul, Pt.tr_add_apply, Pt.tr_smul_apply]
    linear_combination ((Pt.tr p).ofLp 0 * Real.cos θ - Pt.lon p * Real.sin θ +
      σ * K * Real.sqrt (ℓ * H)) * hab
  rw [hxi, heta]
  have hlong := convex_Icc _ _ ⟨hx.1, hx.2.1⟩ ⟨hy.1, hy.2.1⟩ ha hb hab
  exact ⟨hlong.1, hlong.2,
    abs_le.mpr (convex_Icc _ _ (abs_le.mp hx.2.2) (abs_le.mp hy.2.2) ha hb hab)⟩

/-- **Erase, probabilistic step** (l.776–781). If `𝒳` is determined by the noise in the closed
ball `K = closedBall z R₀`, `E` is null-measurable, and every pair of fields that agree off
`closedBall z (R₀ + 2)` maps `E` into `E'` (new field in `E'` whenever the old one is in `E`), then
`P(E ∩ 𝒳) ≤ P(𝒳) P(E')`. Proof: the resampling law of `K`,
`resampleLaw_ae_density_eq_off_cthickening` with `cthickening_closedBall`,
`labelPairLaw_map_swap`, `sigmaPairLaw_prod_eq_of_indep` with `indep_info_compl` (the sphere is
Lebesgue-null), `toMeasurable` for `E'`. -/
theorem measure_inter_le_of_erase {m : ℕ} (X : Setting.{u} m) (z : Pt m) {R₀ : ℝ}
    (hR₀ : 0 ≤ R₀) {𝒳 E E' : Set X.Ω} (h𝒳 : MeasurableSet[X.info (closedBall z R₀)] 𝒳)
    (hE : NullMeasurableSet E X.P)
    (hEE' : ∀ ω ω' : X.Ω, (∀ x ∉ closedBall z (R₀ + 2), X.ρ ω' x = X.ρ ω x) → ω ∈ E →
      ω' ∈ E') :
    X.P (E ∩ 𝒳) ≤ X.P 𝒳 * X.P E' := by
  let K := closedBall z R₀
  let π := Infra.Noise.resampleLaw X.toNoiseModel K
  let T := toMeasurable X.P E'
  have hTm : MeasurableSet T := measurableSet_toMeasurable _ _
  have h𝒳m : MeasurableSet 𝒳 := X.info_le _ _ h𝒳
  have hfr : volume (frontier K) = 0 :=
    measure_mono_null frontier_closedBall_subset_sphere (Measure.addHaar_sphere volume z R₀)
  have hInd := Proofs.Gain.Bridge.indep_info_compl X.toNoiseModel
    (G := K) isClosed_closedBall.measurableSet hfr
  have hswap : π.map Prod.swap = π := by
    exact @Infra.Resampling.labelPairLaw_map_swap X.Ω X.Ω _
      inferInstance inferInstance (X.info Kᶜ) X.P inferInstance id
  have hagree := resampleLaw_ae_density_eq_off_cthickening X K
  have hthick : cthickening 2 K = closedBall z (R₀ + 2) := by
    rw [cthickening_closedBall (by norm_num) hR₀, add_comm]
  rw [hthick] at hagree
  calc
    X.P (E ∩ 𝒳) = π (Prod.fst ⁻¹' (E ∩ 𝒳)) :=
      ((Infra.Noise.resampleLaw_old X.toNoiseModel K).measure_preimage
        (hE.inter h𝒳m.nullMeasurableSet)).symm
    _ ≤ π (𝒳 ×ˢ T) := by
      apply measure_mono_ae
      filter_upwards [hagree] with q hq hmem
      exact ⟨hmem.2, subset_toMeasurable _ _ (hEE' q.1 q.2
        (fun x hx => (hq x hx).symm) hmem.1)⟩
    _ = π (T ×ˢ 𝒳) := by
      calc
        π (𝒳 ×ˢ T) = (π.map Prod.swap) (T ×ˢ 𝒳) := by
          rw [Measure.map_apply measurable_swap (hTm.prod h𝒳m), preimage_swap_prod]
        _ = π (T ×ˢ 𝒳) := by rw [hswap]
    _ = X.P T * X.P 𝒳 := Proofs.Classical.sigmaPairLaw_prod_eq_of_indep X.P
      (X.info_le Kᶜ) (X.info_le K) hInd hTm h𝒳
    _ = X.P 𝒳 * X.P E' := by rw [measure_toMeasurable, mul_comm]

end FPPFluctuations.BoundJ
