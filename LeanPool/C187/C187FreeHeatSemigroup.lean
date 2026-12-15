/-
Copyright (c) 2026 AbPh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C187.C187KatoLift

/-!
# C187 Pass B: the labeled free heat semigroup

The same Gaussian law used in the many-body Kato estimate is a measurable
probability kernel with the exact Chapman–Kolmogorov identity.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal BigOperators Topology

namespace C187.PassB

private noncomputable def scalarFreeLaw {ι : Type*} [Fintype ι] (a : ι → ℝ)
    (s : ℝ≥0) : Measure (ι → ℝ) :=
  Measure.pi fun i => gaussianReal (a i) s

private instance {ι : Type*} [Fintype ι] (a : ι → ℝ) (s : ℝ≥0) :
    IsProbabilityMeasure (scalarFreeLaw a s) := by
  unfold scalarFreeLaw
  infer_instance

private theorem measurable_scalarFreeLaw {ι : Type*} [Fintype ι] :
    Measurable (fun p : (ι → ℝ) × ℝ≥0 => scalarFreeLaw p.1 p.2) := by
  apply Measurable.measure_of_isPiSystem_of_isProbabilityMeasure generateFrom_pi.symm isPiSystem_pi
  rintro _ ⟨u, hu, rfl⟩
  simp only [scalarFreeLaw, Measure.pi_pi]
  apply Finset.measurable_prod
  intro i _
  have hm : Measurable (fun a : (ι → ℝ) × ℝ≥0 => gaussianReal (a.1 i) a.2) := by
    simpa only [Function.comp_def, Function.uncurry] using
      measurable_gaussianReal.comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd :
          Measurable (fun p : (ι → ℝ) × ℝ≥0 => (p.1 i, p.2)))
  exact (Measure.measurable_coe (hu i (mem_univ i))).comp hm

private theorem scalarFreeLaw_conv {ι : Type*} [Fintype ι] (a b : ι → ℝ) (s t : ℝ≥0) :
    scalarFreeLaw a s ∗ scalarFreeLaw b t = scalarFreeLaw (a + b) (s + t) := by
  let μ : ι → Measure ℝ := fun i => gaussianReal (a i) s
  let ν : ι → Measure ℝ := fun i => gaussianReal (b i) t
  have hreorder := measurePreserving_arrowProdEquivProdArrow ℝ ℝ ι μ ν
  change Measure.map (fun p : (ι → ℝ) × (ι → ℝ) => p.1 + p.2)
    ((Measure.pi μ).prod (Measure.pi ν)) = _
  rw [← hreorder.map_eq, Measure.map_map measurable_add hreorder.measurable]
  have h : ∀ i : ι, MeasurePreserving (fun q : ℝ × ℝ => q.1 + q.2) ((μ i).prod (ν i))
      (gaussianReal ((a + b) i) (s + t)) := fun i =>
    ⟨measurable_add, gaussianReal_conv_gaussianReal⟩
  exact (measurePreserving_pi (fun i => (μ i).prod (ν i))
    (fun i => gaussianReal ((a + b) i) (s + t)) h).map_eq

private theorem scalarFreeLaw_translate {ι : Type*} [Fintype ι] (a : ι → ℝ) (s : ℝ≥0) :
    (scalarFreeLaw 0 s).map (fun x => a + x) = scalarFreeLaw a s := by
  have h : ∀ i : ι, MeasurePreserving (fun y : ℝ => a i + y)
      (gaussianReal 0 s) (gaussianReal (a i) s) := fun i =>
    ⟨by fun_prop, by simpa only [zero_add] using
      (gaussianReal_map_const_add (μ := 0) (v := s) (a i))⟩
  exact (measurePreserving_pi (fun _ => gaussianReal 0 s)
    (fun i => gaussianReal (a i) s) h).map_eq

private def configCoordinates {L : ℕ} (a : KatoConfiguration L) : Fin L ⊕ Fin L → ℝ :=
  Sum.elim (fun i => (a i).1) (fun i => (a i).2)

private def groupCoordinates (L : ℕ) : (Fin L ⊕ Fin L → ℝ) →+ KatoConfiguration L where
  toFun z i := (z (.inl i), z (.inr i))
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem measurable_groupCoordinates (L : ℕ) :
    Measurable (groupCoordinates L) :=
  measurable_pi_iff.mpr fun i =>
    (measurable_pi_apply (Sum.inl i : Fin L ⊕ Fin L)).prodMk
      (measurable_pi_apply (Sum.inr i : Fin L ⊕ Fin L))

private theorem measurable_configCoordinates (L : ℕ) :
    Measurable (@configCoordinates L) := by
  apply measurable_pi_iff.mpr
  intro i
  cases i with
  | inl j => exact measurable_fst.comp (measurable_pi_apply j)
  | inr j => exact measurable_snd.comp (measurable_pi_apply j)

private theorem configFreeLaw_eq_map {L : ℕ} (a : KatoConfiguration L) (s : ℝ≥0) :
    configFreeLaw a s = (scalarFreeLaw (configCoordinates a) s).map (groupCoordinates L) := by
  let μ := fun k => gaussianReal (configCoordinates a k) s
  have hsep := measurePreserving_sumPiEquivProdPi μ
  unfold configFreeLaw axisFreeLaw
  change ((Measure.pi fun k => μ (.inl k)).prod (Measure.pi fun k => μ (.inr k))).map
    (fun q i => (q.1 i, q.2 i)) = _
  have hm : Measurable (fun q : (Fin L → ℝ) × (Fin L → ℝ) =>
      fun i => (q.1 i, q.2 i)) :=
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin L)).symm.measurable
  rw [← hsep.map_eq, Measure.map_map hm hsep.measurable]
  rfl

instance {L : ℕ} (a : KatoConfiguration L) (s : ℝ≥0) :
    IsProbabilityMeasure (configFreeLaw a s) := by
  rw [configFreeLaw_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff (measurable_groupCoordinates L).aemeasurable).2
    inferInstance

theorem measurable_configFreeLaw (L : ℕ) :
    Measurable (fun p : KatoConfiguration L × ℝ≥0 => configFreeLaw p.1 p.2) := by
  simp_rw [configFreeLaw_eq_map]
  exact (Measure.measurable_map _ (measurable_groupCoordinates L)).comp <|
    measurable_scalarFreeLaw.comp <|
      ((measurable_configCoordinates L).comp measurable_fst).prodMk measurable_snd

theorem configFreeLaw_conv {L : ℕ} (a b : KatoConfiguration L) (s t : ℝ≥0) :
    configFreeLaw a s ∗ configFreeLaw b t = configFreeLaw (a + b) (s + t) := by
  simp only [configFreeLaw_eq_map]
  rw [← Measure.map_conv_addMonoidHom (groupCoordinates L) (measurable_groupCoordinates L),
    scalarFreeLaw_conv]
  have h : configCoordinates (a + b) = configCoordinates a + configCoordinates b := by
    funext i
    cases i <;> rfl
  rw [h]

theorem configFreeLaw_translate {L : ℕ} (a : KatoConfiguration L) (s : ℝ≥0) :
    (configFreeLaw 0 s).map (fun x => a + x) = configFreeLaw a s := by
  simp only [configFreeLaw_eq_map]
  have hzero : configCoordinates (0 : KatoConfiguration L) = 0 := by
    funext i
    cases i <;> rfl
  have htrans : Measurable (fun x : KatoConfiguration L => a + x) :=
    measurable_const.add measurable_id
  have htrans' : Measurable (fun z => configCoordinates a + z) :=
    measurable_const.add measurable_id
  rw [hzero, Measure.map_map htrans (measurable_groupCoordinates L)]
  have h : (fun x : KatoConfiguration L => a + x) ∘ groupCoordinates L =
      (groupCoordinates L) ∘ (fun z => configCoordinates a + z) := by
    funext z i
    rfl
  rw [h, ← Measure.map_map (measurable_groupCoordinates L) htrans', scalarFreeLaw_translate]

/-- Chapman–Kolmogorov on measurable nonnegative observables. -/
theorem lintegral_configFreeLaw_comp {L : ℕ} (a : KatoConfiguration L) (s t : ℝ≥0)
    {f : KatoConfiguration L → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, ∫⁻ y, f y ∂configFreeLaw z t ∂configFreeLaw a s) =
      ∫⁻ y, f y ∂configFreeLaw a (s + t) := by
  have hc : configFreeLaw a s ∗ configFreeLaw 0 t = configFreeLaw a (s + t) := by
    simpa only [add_zero] using configFreeLaw_conv a 0 s t
  rw [← hc, Measure.lintegral_conv hf]
  apply lintegral_congr
  intro z
  have hm : Measurable (fun x : KatoConfiguration L => z + x) :=
    measurable_const.add measurable_id
  rw [← configFreeLaw_translate z t, lintegral_map hf hm]

theorem measurable_configFreeLaw_average {L : ℕ} {f : KatoConfiguration L → ℝ≥0∞}
    (hf : Measurable f) :
    Measurable (fun p : KatoConfiguration L × ℝ =>
      ∫⁻ y, f y ∂configFreeLaw p.1 p.2.toNNReal) :=
  (Measure.measurable_lintegral hf).comp <| (measurable_configFreeLaw L).comp <|
    measurable_fst.prodMk measurable_snd.real_toNNReal

theorem configurationKato_tendsto_zero {L : ℕ} {w : KatoPlane → ℝ} (hw : Measurable w)
    (h : Tendsto (planarKato w) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Tendsto (configurationKato L w) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hmul : Tendsto (fun T => (L.choose 2 : ℝ≥0∞) * planarKato w T)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((ENNReal.continuous_const_mul (a := (L.choose 2 : ℝ≥0∞))
          (by simp)).continuousAt.tendsto.comp h)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
    (fun _ => bot_le) (configurationKato_le hw)

end C187.PassB
