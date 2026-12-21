/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.MaximalTail
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.VectorFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.ProductStrongMarkovAux
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.TimeShift
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.OccupationExponential.ContinuousPaths
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanPool.KPZDirectedLandscape.PathLaws.Brownian.Existence
public import LeanPool.KPZDirectedLandscape.PathLaws.StochasticIntegral.Ito
public import Mathlib.MeasureTheory.VectorMeasure.SetIntegral
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Continuous paths and deterministic-time conditioning

This proof stage supplies [BI-4.5] and [BI-4.6].
-/

@[expose] public section

namespace PathLaws.FeynmanKacRegularityAux

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

-- Cache the nested operator norm structure before requesting its continuous enorm.
noncomputable local instance continuousPathsSecondDerivativeNormedAddCommGroup {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    NormedAddCommGroup (E →L[ℝ] E →L[ℝ] F) :=
  ContinuousLinearMap.toNormedAddCommGroup

/-- The continuous vector path on its actual finite time domain, used for
deterministic-time conditioning in [BI-4.5]. -/
def vectorPathOn {ι : Type*} [Fintype ι] (q : ℝ≥0)
    (w : ι → C(ℝ≥0, ℝ)) : C(Iic q, EuclideanSpace ℝ ι) :=
  ⟨fun u => brownianVectorEval u.1 w,
    (PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
      (continuous_pi fun i => (w i).continuous.comp continuous_subtype_val)⟩

/-- The continuous vector increment path after a deterministic time, on
the actual remaining interval in [BI-4.5]. -/
def vectorIncrementPathOn {ι : Type*} [Fintype ι] (s q : ℝ≥0)
    (w : ι → C(ℝ≥0, ℝ)) : C(Iic q, EuclideanSpace ℝ ι) :=
  ⟨fun u => brownianVectorEval (s + u.1) w - brownianVectorEval s w,
    ((PiLp.continuous_toLp 2 (fun _ : ι => ℝ)).comp
      (continuous_pi fun i => (w i).continuous.comp
        (continuous_const.add continuous_subtype_val))).sub continuous_const⟩

private theorem comap_continuous_path {Ω I E : Type*}
    [TopologicalSpace I] [SecondCountableTopology I] [LocallyCompactSpace I]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (X : Ω → C(I, E)) :
    MeasurableSpace.comap X inferInstance =
      MeasurableSpace.comap (fun ω u => X ω u) inferInstance := by
  rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup, MeasurableSpace.comap_process_pi]
  simp only [MeasurableSpace.comap_comp, Function.comp_def]

/-- Equality of the laws of all evaluations lifts to continuous-path law
equality, as needed for the path integral in [BI-4.5]. -/
theorem identDistrib_continuous_path {Ω I E : Type*} [MeasurableSpace Ω]
    [TopologicalSpace I] [SecondCountableTopology I] [LocallyCompactSpace I]
    [TopologicalSpace E] [TopologicalSpace.PseudoMetrizableSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {P : Measure Ω}
    (X Y : Ω → C(I, E)) (hX : Measurable X) (hY : Measurable Y)
    (h : IdentDistrib (fun ω u => X ω u) (fun ω u => Y ω u) P P) :
    IdentDistrib X Y P P := by
  refine ⟨hX.aemeasurable, hY.aemeasurable, ?_⟩
  apply Measure.ext
  intro A hA
  have hcoe : MeasurableSpace.comap (fun f : C(I, E) => fun u => f u) inferInstance =
      (inferInstance : MeasurableSpace C(I, E)) := by
    simpa only [MeasurableSpace.comap_id, id_eq] using
      (comap_continuous_path (id : C(I, E) → C(I, E))).symm
  have hAc : MeasurableSet[MeasurableSpace.comap
      (fun f : C(I, E) => fun u => f u) inferInstance] A := hcoe.symm ▸ hA
  obtain ⟨B, hB, rfl⟩ := MeasurableSpace.measurableSet_comap.mp hAc
  have hmcoe : Measurable (fun f : C(I, E) => fun u => f u) :=
    Measurable.of_eval fun u => ContinuousMap.measurable_eval u
  rw [Measure.map_apply hX (hmcoe hB), Measure.map_apply hY (hmcoe hB)]
  have he := congrArg (fun ν : Measure (I → E) => ν B) h.map_eq
  rw [Measure.map_apply_of_aemeasurable h.aemeasurable_fst hB,
    Measure.map_apply_of_aemeasurable h.aemeasurable_snd hB] at he
  exact he

private theorem measurable_vector_eval {ι : Type*} [Fintype ι] (t : ℝ≥0) :
    Measurable (brownianVectorEval (ι := ι) t) :=
  (WithLp.measurable_toLp 2 (ι → ℝ)).comp (Measurable.of_eval fun i =>
    (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

/-- Every observation of the finite continuous vector path is measurable,
as used to form its law in [BI-4.5]. -/
theorem measurable_vectorPathOn {ι : Type*} [Fintype ι] (q : ℝ≥0) :
    Measurable (vectorPathOn (ι := ι) q) :=
  ContinuousMap.measurable_iff_eval.2 fun u => measurable_vector_eval u.1

/-- The continuous future increment path is measurable, including when the
remaining horizon is zero; [BI-4.5]. -/
theorem measurable_vectorIncrementPathOn {ι : Type*} [Fintype ι] (s q : ℝ≥0) :
    Measurable (vectorIncrementPathOn (ι := ι) s q) :=
  ContinuousMap.measurable_iff_eval.2 fun u =>
    (measurable_vector_eval (s + u.1)).sub (measurable_vector_eval s)

/-- The future continuous vector increment path has the original Brownian
path law and is independent of the specified past. This is deterministic-time
Markov splitting for the path integral in [BI-4.5]. -/
theorem vectorIncrementPathOn_law_indep {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Measure (ι → C(ℝ≥0, ℝ))}
    {ℱ : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ)))}
    {T : ℝ≥0}
    (hB : IsBrownianVectorOn ℱ 1 T (fun u w => brownianVectorEval u.1 w) P)
    (s q : ℝ≥0) (hsq : s + q ≤ T) :
    IdentDistrib (vectorIncrementPathOn (ι := ι) s q) (vectorPathOn q) P P ∧
      Indep (MeasurableSpace.comap (vectorIncrementPathOn (ι := ι) s q) inferInstance)
        (ℱ s) P := by
  let := hB.probability
  -- Finite-dimensional stationary increment laws lift to continuous paths.
  have hl := ProductStrongMarkovAux.identDistrib_shift ℱ 1 s q
    (fun u w => brownianVectorEval u.1 w) P (hB.restrict_provider hsq) s le_rfl
  have hc := identDistrib_continuous_path
    (vectorIncrementPathOn (ι := ι) s q) (vectorPathOn q)
    (measurable_vectorIncrementPathOn s q) (measurable_vectorPathOn q) hl
  refine ⟨hc, ?_⟩
  -- Use the accepted independence theorem for the whole future family.
  let F : Filtration (Iic T) (inferInstance : MeasurableSpace (ι → C(ℝ≥0, ℝ))) :=
    ⟨fun u => ℱ u.1, fun _ _ h => ℱ.mono h, fun u => ℱ.le u.1⟩
  have hr := VectorFiltrationAux.indep_future F (fun u w => brownianVectorEval u.1 w) P
    hB.adapted hB.indep_past ⟨s, (show s ≤ s + q from le_self_add).trans hsq⟩
    (fun u : Iic q => (⟨s + u.1, (add_le_add (le_refl s) u.2).trans hsq⟩ : Iic T))
    (fun u => (show s ≤ s + u.1 from le_self_add))
  rw [comap_continuous_path]
  exact hr

/-- An integrable running potential splits at any deterministic time, with
the suffix translated to its actual remaining interval; [BI-4.5]. -/
theorem integral_prefix_add_interval {T : ℝ≥0} (f : Iic T → ℝ)
    (hf : Integrable f (occupationTimeMeasure T)) (s t : Iic T) (hst : s ≤ t) :
    (∫ u : Iic t.1, f (OccupationExponential.prefixTime t u) ∂occupationTimeMeasure t.1) =
      (∫ u : Iic s.1, f (OccupationExponential.prefixTime s u) ∂occupationTimeMeasure s.1) +
      ∫ u : Iic (t.1 - s.1), f (OccupationExponential.intervalTime s t hst u)
        ∂occupationTimeMeasure (t.1 - s.1) := by
  let μ := occupationTimeMeasure T
  -- Transport the two actual time carriers using the accepted time-measure maps.
  have hp (r : Iic T) :
      (∫ u, f (OccupationExponential.prefixTime r u) ∂occupationTimeMeasure r.1) =
        ∫ u in Iic r, f u ∂μ := by
    have hc : Continuous (OccupationExponential.prefixTime r) :=
      continuous_subtype_val.subtype_mk _
    have he := (hc.isClosedEmbedding (fun u v h =>
      Subtype.ext (congrArg (fun w : Iic T => w.1) h))).measurableEmbedding
    exact (show MeasurePreserving (OccupationExponential.prefixTime r)
      (occupationTimeMeasure r.1) (μ.restrict (Iic r)) from
        ⟨hc.measurable, OccupationExponential.map_time_prefix r⟩).integral_comp he f
  have hb :
      (∫ u, f (OccupationExponential.intervalTime s t hst u)
        ∂occupationTimeMeasure (t.1 - s.1)) = ∫ u in Icc s t, f u ∂μ := by
    have hc : Continuous (OccupationExponential.intervalTime s t hst) :=
      (continuous_const.add continuous_subtype_val).subtype_mk _
    have he := (hc.isClosedEmbedding (fun u v h =>
      Subtype.ext (add_left_cancel (congrArg Subtype.val h)))).measurableEmbedding
    exact (show MeasurePreserving (OccupationExponential.intervalTime s t hst)
      (occupationTimeMeasure (t.1 - s.1)) (μ.restrict (Icc s t)) from
        ⟨hc.measurable, OccupationExponential.map_time_interval s t hst⟩).integral_comp he f
  -- The shared endpoint has zero time measure.
  have hne : ∀ᵐ u ∂μ, u ≠ s := ae_iff.mpr (by simp [μ])
  have ha : Icc s t =ᵐ[μ] Ioc s t := by
    filter_upwards [hne] with u hu
    exact propext ⟨fun h => ⟨lt_of_le_of_ne h.1 (Ne.symm hu), h.2⟩,
      fun h => ⟨h.1.le, h.2⟩⟩
  have hunion : Iic s ∪ Ioc s t = Iic t := by
    ext u
    constructor
    · rintro (h | h)
      · exact h.trans hst
      · exact h.2
    · intro h
      by_cases hu : u ≤ s
      · exact Or.inl hu
      · exact Or.inr ⟨lt_of_not_ge hu, h⟩
  have hd : Disjoint (Iic s) (Ioc s t) :=
    Set.disjoint_left.mpr fun u hs ht => (not_lt_of_ge hs) ht.1
  rw [hp t, hp s, hb, Measure.restrict_congr_set ha,
    ← setIntegral_union hd measurableSet_Ioc hf.integrableOn hf.integrableOn, hunion]

/-- Conditioning an integrable nonnegative test of a measurable past and
an independent future integrates the future argument. This is the ordinary
expectation form of the conditioning step in [BI-4.5]. -/
theorem condExp_freeze_independent_nonneg {Ω A E : Type*}
    {m mΩ : MeasurableSpace Ω} [MeasurableSpace A] [MeasurableSpace E]
    {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {U : Ω → A} {Z : Ω → E} (hU : Measurable[m] U) (hZ : Measurable Z)
    (hi : Indep (MeasurableSpace.comap Z inferInstance) m P)
    (f : A × E → ℝ) (hf : Measurable f) (hf0 : ∀ p, 0 ≤ f p)
    (hint : Integrable (fun ω => f (U ω, Z ω)) P)
    (hsections : ∀ a, Integrable (fun z => f (a, z)) (P.map Z)) :
    P[fun ω => f (U ω, Z ω) | m] =ᵐ[P]
      fun ω => ∫ z, f (U ω, z) ∂P.map Z := by
  -- First condition nonnegative integrals, then use the Bochner identification.
  have hc := OccupationExponentialAux.condLExp_freeze_independent hm hU hZ hi
    (fun p => ENNReal.ofReal (f p)) hf.ennreal_ofReal
  have hb := condLExp_ofReal m hint (Filter.Eventually.of_forall fun ω => hf0 _)
  have hpos := condExp_nonneg (m := m) (μ := P) (f := fun ω => f (U ω, Z ω))
    (Filter.Eventually.of_forall fun ω => hf0 (U ω, Z ω))
  filter_upwards [hc, hb, hpos] with ω hc hb hp
  have hs := ofReal_integral_eq_lintegral_ofReal (hsections (U ω))
    (Filter.Eventually.of_forall fun z => hf0 (U ω, z))
  have he := congrArg ENNReal.toReal (hb.symm.trans (hc.trans hs.symm))
  simpa only [ENNReal.toReal_ofReal hp,
    ENNReal.toReal_ofReal (integral_nonneg fun z => hf0 (U ω, z))] using he

/-- The exponential running and terminal weight of a continuous path on
its actual compact time domain. Continuity makes its time integral
integrable, as in the translated-path construction of [BI-4.5]. -/
noncomputable def continuousPathWeight {E : Type*} [NormedAddCommGroup E]
    (V G : C(E, ℝ)) (q : ℝ≥0) (y : E) (z : C(Iic q, E)) : ℝ :=
  Real.exp ((∫ u : Iic q, V (y + z u) ∂occupationTimeMeasure q) +
    G (y + z ⟨q, le_rfl⟩))

/-- Evaluation of the translated weight on the literal future increment
path, avoiding any extension beyond its actual time interval; [BI-4.5]. -/
theorem continuousPathWeight_increment {ι : Type*} [Fintype ι]
    (V G : C(EuclideanSpace ℝ ι, ℝ)) (s q : ℝ≥0)
    (y : EuclideanSpace ℝ ι) (w : ι → C(ℝ≥0, ℝ)) :
    continuousPathWeight V G q y (vectorIncrementPathOn s q w) =
      Real.exp ((∫ u : Iic q,
        V (y + (brownianVectorEval (s + u.1) w - brownianVectorEval s w))
          ∂occupationTimeMeasure q) +
        G (y + (brownianVectorEval (s + q) w - brownianVectorEval s w))) := rfl

/-- The translated continuous-path weight is jointly measurable in its
start and path. This supplies the independent-future test in [BI-4.5]. -/
theorem measurable_continuousPathWeight {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (V G : C(E, ℝ)) (q : ℝ≥0) :
    Measurable (fun p : E × C(Iic q, E) => continuousPathWeight V G q p.1 p.2) := by
  have he : Continuous (fun p : (E × C(Iic q, E)) × Iic q => p.1.2 p.2) :=
    continuous_eval.comp (continuous_fst.snd.prodMk continuous_snd)
  have hi : StronglyMeasurable (fun p : E × C(Iic q, E) =>
      ∫ u : Iic q, V (p.1 + p.2 u) ∂occupationTimeMeasure q) :=
    (V.continuous.comp (continuous_fst.fst.add he)).stronglyMeasurable.integral_prod_right'
  exact (hi.measurable.add (G.continuous.comp
    (continuous_fst.add ((continuous_eval_const ⟨q, le_rfl⟩).comp continuous_snd))).measurable).exp

/-- The running integral is measurable in the continuous path, so its
prefix is measurable in the Brownian past in [BI-4.5]. -/
theorem measurable_continuousPathIntegral {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (V : C(E, ℝ)) (q : ℝ≥0) (x : E) :
    Measurable (fun z : C(Iic q, E) =>
      ∫ u : Iic q, V (x + z u) ∂occupationTimeMeasure q) := by
  have hc : Continuous (fun p : C(Iic q, E) × Iic q => V (x + p.1 p.2)) :=
    V.continuous.comp (continuous_const.add continuous_eval)
  exact hc.stronglyMeasurable.integral_prod_right'.measurable

end PathLaws.FeynmanKacRegularityAux
