/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.MarkedPointProcessIntensity
public import LeanPool.FPPFluctuations.IsotropicVariance.Infra.EfronStein.Coordinates

/-!
# Independent marked point processes on a product space

A marked point process keeps its predictable intensity when the probability space is enlarged by
independent random elements. This is proved for a product of two spaces, for an infinite product,
and in the following general form. Let `φ : Ω' → Ω` be the projection on the space of the process,
and let `R w x` be the outcome `w` after its component in `Ω` is replaced by `x`. The law on `Ω'`
must be invariant when this component is drawn anew.

## Main results

* `measurable_predictableMark_map`: composition of a predictable function with an adapted map.
* `HasPredictableIntensity.of_resampling`: the general form.
* `HasPredictableIntensity.prod_fst`, `HasPredictableIntensity.prod_snd`: the product of two spaces.
* `HasPredictableIntensity.infinitePi`: an infinite product.
* `HasPredictableIntensity.measure_time_eq`: a point has no fixed time.
* `ae_infinitePi_time_ne`: two independent processes have no common point.

## References

* P. Brémaud, *Point Processes and Queues: Martingale Dynamics*, Springer 1981, Chapter II,
  doi:10.1007/978-1-4684-9477-8.
-/

@[expose] public section

open MeasureTheory Set
open IsotropicVariance.Infra.EfronStein (measurePreserving_update_infinitePi)
open scoped ENNReal NNReal

namespace ProbabilityTheory.MarkedPointProcess

section Maps

variable {Ω Ω' E E' : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'}
  [MeasurableSpace E] [MeasurableSpace E'] {𝓕 : Filtration ℝ≥0∞ mΩ} {𝓖 : Filtration ℝ≥0∞ mΩ'}

/-- A map of the outcomes that respects the filtrations respects the predictable sets. -/
theorem measurable_predictable_map {φ : Ω → Ω'} (hφ : ∀ t, Measurable[𝓕 t, 𝓖 t] φ) :
    Measurable[𝓕.predictable, 𝓖.predictable] fun p : ℝ≥0∞ × Ω => (p.1, φ p.2) := by
  refine @measurable_generateFrom _ _ 𝓕.predictable _ _ ?_
  rintro - (⟨A, hA, rfl⟩ | ⟨i, A, hA, rfl⟩)
  · exact measurableSet_predictable_singleton_bot_prod (hφ _ hA)
  · exact measurableSet_predictable_Ioi_prod (hφ i hA)

/-- A map of the outcomes that respects the filtrations, and a map of the marks that may depend on
time, respect the predictable functions of the marks. -/
theorem measurable_predictableMark_map {φ : Ω → Ω'} (hφ : ∀ t, Measurable[𝓕 t, 𝓖 t] φ)
    {ψ : ℝ≥0∞ × E → E'} (hψ : Measurable ψ) :
    Measurable[predictableMark 𝓕, predictableMark 𝓖]
      fun x : (ℝ≥0∞ × Ω) × E => ((x.1.1, φ x.1.2), ψ (x.1.1, x.2)) := by
  have h1 := measurable_predictable_map hφ
  let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
  let mp' : MeasurableSpace (ℝ≥0∞ × Ω') := 𝓖.predictable
  exact (h1.comp measurable_fst).prodMk (hψ.comp
    (((measurable_fst_predictable 𝓕).comp measurable_fst).prodMk measurable_snd))

/-- Predictability of a test function and intensity gives joint measurability of their
product in the compensator's integration coordinates. -/
theorem measurable_compensator_integrand {G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞}
    {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} (hG : Measurable[predictableMark 𝓕] G)
    (hl : Measurable[predictableMark 𝓕] lam) :
    Measurable fun r : Ω × (ℝ × E) => G ((ENNReal.ofReal r.2.1, r.1), r.2.2) *
      lam ((ENNReal.ofReal r.2.1, r.1), r.2.2) := by
  have mq : Measurable fun r : Ω × (ℝ × E) => ((ENNReal.ofReal r.2.1, r.1), r.2.2) :=
    ((ENNReal.measurable_ofReal.comp measurable_snd.fst).prodMk measurable_fst).prodMk
      measurable_snd.snd
  exact ((hG.mono (predictableMark_le _) le_rfl).comp mq).mul
    ((hl.mono (predictableMark_le _) le_rfl).comp mq).coe_nnreal_ennreal

end Maps

namespace HasPredictableIntensity

variable {Ω Ω' E F : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} [MeasurableSpace E]
  [MeasurableSpace F] {P : Measure Ω} {𝓕 : Filtration ℝ≥0∞ mΩ} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
  {ν : Measure E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} {τ : ℝ}

/-- The mean of the integral of a predictable function against `λ dt ν(dz)` is measurable in the
outcome. -/
theorem measurable_lintegral_mul [SFinite ν] (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    {G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞} (hG : Measurable[predictableMark 𝓕] G) :
    Measurable fun ω => ∫⁻ q, G ((ENNReal.ofReal q.1, ω), q.2) *
      lam ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) :=
  (measurable_compensator_integrand hG H.measurable_intensity).lintegral_prod_right'

/-- The sum of a predictable function over the points up to `τ` is measurable. -/
theorem measurable_tsum (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    {G : (ℝ≥0∞ × Ω) × E → ℝ≥0∞} (hG : Measurable[predictableMark 𝓕] G) :
    Measurable fun ω => ∑' n, (if T n ω ≤ ENNReal.ofReal τ then G ((T n ω, ω), Z n ω) else 0) :=
  Measurable.tsum fun n => H.measurable_term hG n ENNReal.ofReal_ne_top

/-- **Independent enlargement of the space.** Let `R w x` be the outcome `w` with its component in
`Ω` replaced by `x`. If the law `Q` is invariant when this component is drawn anew, then the process
has the same intensity on the larger space. -/
theorem of_resampling [SFinite P] [SFinite ν] (H : HasPredictableIntensity P 𝓕 T Z ν lam τ)
    {Q : Measure Ω'} {𝓖 : Filtration ℝ≥0∞ mΩ'} {φ : Ω' → Ω} {R : Ω' → Ω → Ω'}
    (hφ : ∀ t, Measurable[𝓖 t, 𝓕 t] φ) (hR : ∀ w t, Measurable[𝓕 t, 𝓖 t] (R w))
    (hφR : ∀ w x, φ (R w x) = x)
    (hQ : MeasurePreserving (fun p : Ω' × Ω => R p.1 p.2) (Q.prod P) Q) :
    HasPredictableIntensity Q 𝓖 (fun n w => T n (φ w)) (fun n w => Z n (φ w)) ν
      (fun x => lam ((x.1.1, φ x.1.2), x.2)) τ := by
  have hl : Measurable[predictableMark 𝓖]
      fun x : (ℝ≥0∞ × Ω') × E => lam ((x.1.1, φ x.1.2), x.2) :=
    H.measurable_intensity.comp (measurable_predictableMark_map hφ measurable_snd)
  refine ⟨fun n w => H.pos n _, fun n w => H.increasing n _,
    fun n t => hφ t (H.measurableSet_le n t),
    fun n t A ht hA => hφ t (H.measurableSet_mark n t A ht hA), hl, fun G hG => ?_⟩
  have mL : Measurable fun w : Ω' => ∑' n, (if T n (φ w) ≤ ENNReal.ofReal τ then
      G ((T n (φ w), w), Z n (φ w)) else 0) := Measurable.tsum fun n =>
    measurable_markedTerm (T := fun w => T n (φ w)) (Z := fun w => Z n (φ w))
      (fun w => H.pos n _) (fun t => hφ t (H.measurableSet_le n t))
      (fun t A ht hA => hφ t (H.measurableSet_mark n t A ht hA)) hG ENNReal.ofReal_ne_top
  have mR : Measurable fun w : Ω' => ∫⁻ q, G ((ENNReal.ofReal q.1, w), q.2) *
      lam ((ENNReal.ofReal q.1, φ w), q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) :=
    (measurable_compensator_integrand hG hl).lintegral_prod_right'
  have key : ∀ f : Ω' → ℝ≥0∞, Measurable f →
      ∫⁻ w, f w ∂Q = ∫⁻ w, ∫⁻ x, f (R w x) ∂P ∂Q := fun f hf =>
    (hQ.lintegral_comp hf).symm.trans (lintegral_prod _ (hf.comp hQ.measurable).aemeasurable)
  rw [key _ mL, key _ mR]
  refine lintegral_congr fun w => ?_
  simp only [hφR]
  exact H.lintegral_tsum (fun x => G ((x.1.1, R w x.1.2), x.2))
    (hG.comp (measurable_predictableMark_map (hR w) measurable_snd))

/-- **A point has no fixed time.** -/
theorem measure_time_eq (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {c : ℝ≥0∞}
    (hc : c ≤ ENNReal.ofReal τ) (n : ℕ) : P {ω | T n ω = c} = 0 := by
  classical
  have hm : Measurable[predictableMark 𝓕] fun x : (ℝ≥0∞ × Ω) × E =>
      if x.1.1 = c then (1 : ℝ≥0∞) else 0 := by
    let mp : MeasurableSpace (ℝ≥0∞ × Ω) := 𝓕.predictable
    exact Measurable.ite (((measurable_fst_predictable 𝓕).comp measurable_fst)
      (measurableSet_singleton c)) measurable_const measurable_const
  have h0 : ∀ ω, ∫⁻ q : ℝ × E, (if ENNReal.ofReal q.1 = c then (1 : ℝ≥0∞) else 0) *
      lam ((ENNReal.ofReal q.1, ω), q.2) ∂((volume.restrict (Ioc 0 τ)).prod ν) = 0 := fun ω => by
    have h1 : ∀ᵐ q ∂((volume.restrict (Ioc 0 τ)).prod ν), 0 < q.1 ∧ q.1 ≠ c.toReal :=
      Measure.quasiMeasurePreserving_fst.ae (p := fun t : ℝ => 0 < t ∧ t ≠ c.toReal) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioc,
          ae_restrict_of_ae (Measure.ae_ne volume c.toReal)] with t h1 h2 using ⟨h1.1, h2⟩)
    rw [lintegral_congr_ae (g := fun _ => 0) ?_, lintegral_zero]
    filter_upwards [h1] with q hq
    rw [ite_eq_right, zero_mul]
    rintro rfl
    exact hq.2 (ENNReal.toReal_ofReal hq.1.le).symm
  have key := H.lintegral_tsum _ hm
  simp only [h0, lintegral_zero] at key
  refine le_antisymm ?_ bot_le
  calc P {ω | T n ω = c} = ∫⁻ ω, {ω | T n ω = c}.indicator 1 ω ∂P :=
        (lintegral_indicator_one (H.measurable_time n (measurableSet_singleton c))).symm
    _ ≤ _ := lintegral_mono fun ω => ?_
    _ = 0 := key
  refine le_trans ?_ (le_tsum _ n)
  by_cases h : T n ω = c
  · simp [h, hc]
  · simp [h]

/-- **No common points.** A point up to the time `τ` almost surely does not occur at a random time
that does not depend on the process. -/
theorem ae_time_ne_of_resampling [SFinite P]
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {Q : Measure Ω'} {φ : Ω' → Ω} {R : Ω' → Ω → Ω'}
    (hφ : Measurable φ) (hφR : ∀ w x, φ (R w x) = x)
    (hQ : MeasurePreserving (fun p : Ω' × Ω => R p.1 p.2) (Q.prod P) Q) {S : Ω' → ℝ≥0∞}
    (hS : Measurable S) (hSR : ∀ w x, S (R w x) = S w) (n : ℕ) :
    ∀ᵐ w ∂Q, T n (φ w) ≤ ENNReal.ofReal τ → T n (φ w) ≠ S w := by
  have mT : Measurable fun w => T n (φ w) := (H.measurable_time n).comp hφ
  have hD : MeasurableSet {w | T n (φ w) ≤ ENNReal.ofReal τ ∧ T n (φ w) = S w} :=
    (_root_.measurableSet_le mT measurable_const).inter (measurableSet_eq_fun mT hS)
  have h0 : Q {w | T n (φ w) ≤ ENNReal.ofReal τ ∧ T n (φ w) = S w} = 0 := by
    rw [← hQ.measure_preimage hD.nullMeasurableSet, Measure.measure_prod_null (hQ.measurable hD)]
    refine .of_forall fun w => ?_
    by_cases hc : S w ≤ ENNReal.ofReal τ
    · refine measure_mono_null (fun x hx => ?_) (H.measure_time_eq hc n)
      have hx' : T n (φ (R w x)) ≤ ENNReal.ofReal τ ∧ T n (φ (R w x)) = S (R w x) := hx
      rw [hφR, hSR] at hx'
      exact hx'.2
    · convert measure_empty (μ := P)
      refine eq_empty_of_forall_notMem fun x hx => hc ?_
      have hx' : T n (φ (R w x)) ≤ ENNReal.ofReal τ ∧ T n (φ (R w x)) = S (R w x) := hx
      rw [hφR, hSR] at hx'
      exact hx'.2 ▸ hx'.1
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with w hw h1 h2 using hw ⟨h1, h2⟩

end HasPredictableIntensity

/-! ### The product of two spaces -/

section Prod

variable {Ω Ω' E : Type*} {mΩ : MeasurableSpace Ω} {mΩ' : MeasurableSpace Ω'} [MeasurableSpace E]

/-- The filtration generated by the filtrations of the two factors. -/
def prodFiltration (𝓕 : Filtration ℝ≥0∞ mΩ) (𝓖 : Filtration ℝ≥0∞ mΩ') :
    Filtration ℝ≥0∞ (inferInstance : MeasurableSpace (Ω × Ω')) where
  seq t := (𝓕 t).prod (𝓖 t)
  mono' _ _ h := sup_le_sup (MeasurableSpace.comap_mono (𝓕.mono h))
    (MeasurableSpace.comap_mono (𝓖.mono h))
  le' t := sup_le_sup (MeasurableSpace.comap_mono (𝓕.le t)) (MeasurableSpace.comap_mono (𝓖.le t))

theorem measurable_fst_prodFiltration (𝓕 : Filtration ℝ≥0∞ mΩ) (𝓖 : Filtration ℝ≥0∞ mΩ')
    (t : ℝ≥0∞) : Measurable[prodFiltration 𝓕 𝓖 t, 𝓕 t] (Prod.fst : Ω × Ω' → Ω) :=
  @measurable_fst _ _ (𝓕 t) (𝓖 t)

theorem measurable_snd_prodFiltration (𝓕 : Filtration ℝ≥0∞ mΩ) (𝓖 : Filtration ℝ≥0∞ mΩ')
    (t : ℝ≥0∞) : Measurable[prodFiltration 𝓕 𝓖 t, 𝓖 t] (Prod.snd : Ω × Ω' → Ω') :=
  @measurable_snd _ _ (𝓕 t) (𝓖 t)

variable {P : Measure Ω} {P' : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure P']

/-- Drawing the first component anew does not change a product law. -/
theorem measurePreserving_resample_fst :
    MeasurePreserving (fun p : (Ω × Ω') × Ω => (p.2, p.1.2)) ((P.prod P').prod P) (P.prod P') :=
  Measure.measurePreserving_swap.comp
    ((measurePreserving_snd (μ := P) (ν := P')).prod (MeasurePreserving.id P))

/-- Drawing the second component anew does not change a product law. -/
theorem measurePreserving_resample_snd :
    MeasurePreserving (fun p : (Ω × Ω') × Ω' => (p.1.1, p.2)) ((P.prod P').prod P') (P.prod P') :=
  (measurePreserving_fst (μ := P) (ν := P')).prod (MeasurePreserving.id P')

variable {𝓕 : Filtration ℝ≥0∞ mΩ} {𝓖 : Filtration ℝ≥0∞ mΩ'} {ν : Measure E} [SFinite ν] {τ : ℝ}

/-- A process on the first space keeps its intensity on the product. -/
theorem HasPredictableIntensity.prod_fst {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E}
    {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0} (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) :
    HasPredictableIntensity (P.prod P') (prodFiltration 𝓕 𝓖) (fun n p => T n p.1)
      (fun n p => Z n p.1) ν (fun x => lam ((x.1.1, x.1.2.1), x.2)) τ :=
  H.of_resampling (R := fun w x => (x, w.2)) (measurable_fst_prodFiltration 𝓕 𝓖)
    (fun w t => @measurable_prodMk_right _ _ (𝓕 t) (𝓖 t) w.2)
    (fun _ _ => rfl) measurePreserving_resample_fst

/-- A process on the second space keeps its intensity on the product. -/
theorem HasPredictableIntensity.prod_snd {T : ℕ → Ω' → ℝ≥0∞} {Z : ℕ → Ω' → E}
    {lam : (ℝ≥0∞ × Ω') × E → ℝ≥0} (H : HasPredictableIntensity P' 𝓖 T Z ν lam τ) :
    HasPredictableIntensity (P.prod P') (prodFiltration 𝓕 𝓖) (fun n p => T n p.2)
      (fun n p => Z n p.2) ν (fun x => lam ((x.1.1, x.1.2.2), x.2)) τ :=
  H.of_resampling (R := fun w x => (w.1, x)) (measurable_snd_prodFiltration 𝓕 𝓖)
    (fun w t => @measurable_prodMk_left _ _ (𝓕 t) (𝓖 t) w.1)
    (fun _ _ => rfl) measurePreserving_resample_snd

omit [SFinite ν] in
/-- Points of two independent processes almost surely never occur at the same time in `[0, τ]`. -/
theorem HasPredictableIntensity.ae_prod_time_ne {E' : Type*} [MeasurableSpace E']
    {ν' : Measure E'} {T : ℕ → Ω → ℝ≥0∞} {Z : ℕ → Ω → E} {lam : (ℝ≥0∞ × Ω) × E → ℝ≥0}
    (H : HasPredictableIntensity P 𝓕 T Z ν lam τ) {T' : ℕ → Ω' → ℝ≥0∞} {Z' : ℕ → Ω' → E'}
    {lam' : (ℝ≥0∞ × Ω') × E' → ℝ≥0} (H' : HasPredictableIntensity P' 𝓖 T' Z' ν' lam' τ) :
    ∀ᵐ p ∂(P.prod P'), ∀ n m, T n p.1 ≤ ENNReal.ofReal τ → T n p.1 ≠ T' m p.2 := by
  simp only [ae_all_iff]
  exact fun n m => H.ae_time_ne_of_resampling (R := fun w x => (x, w.2)) measurable_fst
    (fun _ _ => rfl) measurePreserving_resample_fst ((H'.measurable_time m).comp measurable_snd)
    (fun _ _ => rfl) n

end Prod

/-! ### An infinite product -/

section Pi

variable {ι : Type*} {X : ι → Type*} {mX : ∀ i, MeasurableSpace (X i)}

/-- The filtration generated by the filtrations of the factors. -/
def piFiltration (𝓕 : ∀ i, Filtration ℝ≥0∞ (mX i)) :
    Filtration ℝ≥0∞ (MeasurableSpace.pi : MeasurableSpace (∀ i, X i)) where
  seq t := @MeasurableSpace.pi _ _ fun i => 𝓕 i t
  mono' _ _ h := iSup_mono fun i => MeasurableSpace.comap_mono ((𝓕 i).mono h)
  le' t := iSup_mono fun i => MeasurableSpace.comap_mono ((𝓕 i).le t)

theorem measurable_eval_piFiltration (𝓕 : ∀ i, Filtration ℝ≥0∞ (mX i)) (i : ι) (t : ℝ≥0∞) :
    Measurable[piFiltration 𝓕 t, 𝓕 i t] (Function.eval i) :=
  @measurable_pi_apply _ _ (fun i => 𝓕 i t) i

theorem measurable_update_piFiltration [DecidableEq ι] (𝓕 : ∀ i, Filtration ℝ≥0∞ (mX i)) (i : ι)
    (t : ℝ≥0∞) (ω : ∀ i, X i) :
    Measurable[𝓕 i t, piFiltration 𝓕 t] fun x => Function.update ω i x :=
  @measurable_update _ _ (fun i => 𝓕 i t) ω i _

variable (P : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (P i)]
  {E : Type*} [MeasurableSpace E] {𝓕 : ∀ i, Filtration ℝ≥0∞ (mX i)}

/-- **Independent processes.** A point process with a predictable intensity on one factor has the
same intensity on the product, for the filtration generated by all the factors. -/
theorem HasPredictableIntensity.infinitePi {i : ι} {T : ℕ → X i → ℝ≥0∞} {Z : ℕ → X i → E}
    {ν : Measure E} [SFinite ν] {lam : (ℝ≥0∞ × X i) × E → ℝ≥0} {τ : ℝ}
    (H : HasPredictableIntensity (P i) (𝓕 i) T Z ν lam τ) :
    HasPredictableIntensity (Measure.infinitePi P) (piFiltration 𝓕) (fun n ω => T n (ω i))
      (fun n ω => Z n (ω i)) ν (fun x => lam ((x.1.1, x.1.2 i), x.2)) τ := by
  classical
  exact H.of_resampling (φ := Function.eval i) (R := fun ω x => Function.update ω i x)
    (measurable_eval_piFiltration 𝓕 i) (fun ω t => measurable_update_piFiltration 𝓕 i t ω)
    (fun _ _ => Function.update_self ..) (measurePreserving_update_infinitePi P i)

/-- **No common points.** Points of two different factors almost surely never occur at the same
finite time. -/
theorem ae_infinitePi_time_ne [Countable ι] {T : ∀ i, ℕ → X i → ℝ≥0∞} {Z : ∀ i, ℕ → X i → E}
    {ν : ι → Measure E} {lam : ∀ i, (ℝ≥0∞ × X i) × E → ℝ≥0}
    (H : ∀ i, ∀ τ : ℝ, 0 ≤ τ →
      HasPredictableIntensity (P i) (𝓕 i) (T i) (Z i) (ν i) (lam i) τ) :
    ∀ᵐ ω ∂Measure.infinitePi P, ∀ i j n m, i ≠ j → T i n (ω i) = T j m (ω j) →
      T i n (ω i) = ⊤ := by
  classical
  have key : ∀ᵐ ω ∂Measure.infinitePi P, ∀ i j n m, ∀ k : ℕ, i ≠ j →
      T i n (ω i) ≤ ENNReal.ofReal k → T i n (ω i) ≠ T j m (ω j) := by
    simp only [ae_all_iff]
    intro i j n m k hij
    exact (H i k k.cast_nonneg).ae_time_ne_of_resampling (φ := Function.eval i)
      (R := fun ω x => Function.update ω i x) (measurable_pi_apply i)
      (fun _ _ => Function.update_self ..) (measurePreserving_update_infinitePi P i)
      (((H j 0 le_rfl).measurable_time m).comp (measurable_pi_apply j))
      (fun w x => by rw [Function.comp_apply, Function.update_of_ne hij.symm]; rfl) n
  filter_upwards [key] with ω h i j n m hij e
  by_contra hcon
  obtain ⟨k, hk⟩ := exists_nat_ge (T i n (ω i)).toReal
  exact h i j n m k hij ((ENNReal.le_ofReal_iff_toReal_le hcon k.cast_nonneg).2 hk) e

end Pi

end ProbabilityTheory.MarkedPointProcess
