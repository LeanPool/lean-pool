/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.KernelBorelTests
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Probability.Kernel.CondDistrib

/-! Path-valued exterior observations for the Gibbs conclusion of CH Proposition 3.7.

The source uses shared bridge proposals. This module starts from a weighted
finite-test identity and derives the extensions to Borel tests and exterior
cylinders needed to obtain the full conditional distribution in Lean. -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PathLaws.BrownianBridgeGibbs

/-- The observation space for the closed exterior paths in Definition 2.2. -/
abbrev ExteriorPathSpace (k m : ℕ) (a b : ℝ) :=
  ((i : Set.Icc k (k + m)) → C(Set.Iic a, ℝ) × C(Set.Ici b, ℝ)) ×
    ((i : {i : ℕ // i ∉ Set.Icc k (k + m)}) → C(ℝ, ℝ))

/-- The two closed exterior half-paths of every selected row and the entire
complementary rows, as in Aggarwal–Huang, Definition 2.2. -/
def exteriorPathObservation (k m : ℕ) (a b : ℝ) (L : LineEnsemble) :
    ExteriorPathSpace k m a b :=
  (fun i => ((L i).restrict (Set.Iic a), (L i).restrict (Set.Ici b)), fun i => L i)

/-- The path-valued observation generates the exterior field of
Aggarwal–Huang, Definition 2.2, including both endpoints. -/
theorem lineEnsembleExterior_eq_comap_exteriorPathObservation
    (k m : ℕ) (a b : ℝ) :
    lineEnsembleExterior k m a b =
      MeasurableSpace.comap (exteriorPathObservation k m a b) inferInstance := by
  let : LocallyCompactSpace (Set.Iic a) := isClosed_Iic.locallyCompactSpace
  let : LocallyCompactSpace (Set.Ici b) := isClosed_Ici.locallyCompactSpace
  apply le_antisymm
  · unfold lineEnsembleExterior
    refine iSup_le fun i => iSup_le fun t => iSup_le fun h => ?_
    by_cases hi : i ∈ Set.Icc k (k + m)
    · have ht : t ≤ a ∨ b ≤ t := by
        simp only [Set.mem_Ioo, not_and_or, not_lt] at h
        exact h.resolve_left (fun hn => hn hi)
      rcases ht with ht | ht
      · change MeasurableSpace.comap ((fun o => o.1 ⟨i, hi⟩ |>.1 ⟨t, ht⟩) ∘
          exteriorPathObservation k m a b) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        apply MeasurableSpace.comap_mono
        have hc : Measurable (fun o : ExteriorPathSpace k m a b => o.1 ⟨i, hi⟩) :=
          (measurable_pi_apply (⟨i, hi⟩ : Set.Icc k (k + m))).comp measurable_fst
        exact ((ContinuousMap.measurable_eval (⟨t, ht⟩ : Set.Iic a)).comp hc.fst).comap_le
      · change MeasurableSpace.comap ((fun o => o.1 ⟨i, hi⟩ |>.2 ⟨t, ht⟩) ∘
          exteriorPathObservation k m a b) inferInstance ≤ _
        rw [← MeasurableSpace.comap_comp]
        apply MeasurableSpace.comap_mono
        have hc : Measurable (fun o : ExteriorPathSpace k m a b => o.1 ⟨i, hi⟩) :=
          (measurable_pi_apply (⟨i, hi⟩ : Set.Icc k (k + m))).comp measurable_fst
        exact ((ContinuousMap.measurable_eval (⟨t, ht⟩ : Set.Ici b)).comp hc.snd).comap_le
    · change MeasurableSpace.comap ((fun o => o.2 ⟨i, hi⟩ t) ∘
        exteriorPathObservation k m a b) inferInstance ≤ _
      rw [← MeasurableSpace.comap_comp]
      apply MeasurableSpace.comap_mono
      exact (show Measurable (fun o : ExteriorPathSpace k m a b => o.2 ⟨i, hi⟩ t) from
        (ContinuousMap.measurable_eval t).comp
        ((measurable_pi_apply (⟨i, hi⟩ : {i : ℕ // i ∉ Set.Icc k (k + m)})).comp
          measurable_snd)).comap_le
  · let _ := lineEnsembleExterior k m a b
    apply Measurable.comap_le
    apply Measurable.prodMk
    · apply measurable_pi_iff.mpr
      intro i
      apply Measurable.prodMk
      · apply ContinuousMap.measurable_iff_eval.mpr
        intro t
        exact measurable_exterior_eval k m a b i t (by
          intro h
          exact (not_lt_of_ge t.property) h.2.1)
      · apply ContinuousMap.measurable_iff_eval.mpr
        intro t
        exact measurable_exterior_eval k m a b i t (by
          intro h
          exact (not_lt_of_ge t.property) h.2.2)
    · apply measurable_pi_iff.mpr
      intro i
      exact measurable_exterior_curve k m a b i i.property

/-- The full path-valued exterior observation of Aggarwal–Huang,
Definition 2.2 is measurable for the ensemble's ordinary field. -/
theorem measurable_exteriorPathObservation (k m : ℕ) (a b : ℝ) :
    Measurable (exteriorPathObservation k m a b) := by
  rw [measurable_iff_comap_le, ← lineEnsembleExterior_eq_comap_exteriorPathObservation]
  unfold lineEnsembleExterior
  refine iSup_le fun i => iSup_le fun t => iSup_le fun _ => ?_
  exact ((ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)).comap_le

/-- In the Lean extension of the interior tests, a bounded
nonnegative exterior weight may be incorporated into the finite base measure,
after which `kernel_borel_test_integral_eq_of_bounded_continuous` applies. -/
theorem weighted_kernel_borel_test_integral_eq
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [TopologicalSpace S]
    [BorelSpace S] [HasOuterApproxClosed S]
    (P : Measure Ω) [IsFiniteMeasure P] (K : Kernel Ω S) [IsFiniteKernel K]
    (Y : Ω → S) (hY : Measurable Y) (w : Ω → ℝ) (hw : Measurable w)
    (hw0 : ∀ x, 0 ≤ w x) (C : ℝ) (hwC : ∀ x, ‖w x‖ ≤ C)
    (h : ∀ f : BoundedContinuousFunction S ℝ,
      (∫ x, w x * f (Y x) ∂P) = ∫ x, w x * (∫ y, f y ∂K x) ∂P)
    (F : S → ℝ) (hF : Measurable F) (D : ℝ) (hD : ∀ y, ‖F y‖ ≤ D) :
    (∫ x, w x * F (Y x) ∂P) = ∫ x, w x * (∫ y, F y ∂K x) ∂P := by
  let Q := P.withDensity (fun x => ENNReal.ofReal (w x))
  have hwint : Integrable w P :=
    Integrable.of_bound hw.aestronglyMeasurable C (Filter.Eventually.of_forall hwC)
  let : IsFiniteMeasure Q := isFiniteMeasure_withDensity_ofReal hwint.hasFiniteIntegral
  have hQ (g : Ω → ℝ) : (∫ x, g x ∂Q) = ∫ x, w x * g x ∂P := by
    rw [integral_withDensity_eq_integral_toReal_smul hw.ennreal_ofReal
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
    simp only [ENNReal.toReal_ofReal (hw0 _), smul_eq_mul]
  have hc (f : BoundedContinuousFunction S ℝ) :
      (∫ x in Set.univ, f (Y x) ∂Q) =
        ∫ x in Set.univ, (∫ y, f y ∂K x) ∂Q := by
    simp only [Measure.restrict_univ, hQ]
    exact h f
  have he := PathLaws.kernel_borel_test_integral_eq_of_bounded_continuous
    Q K Y hY Set.univ hc F hF D hD
  simpa only [Measure.restrict_univ, hQ] using he

/-- The finite evaluations used in the Lean exterior tests, including those
of complementary rows. -/
def finiteExteriorEvaluation (k m : ℕ) (a b : ℝ)
    (F : Finset (ExteriorIndex k m a b)) (L : LineEnsemble) : F → ℝ :=
  fun p => L p.val.val.1 p.val.val.2

/-- Finite exterior evaluations are measurable, by the generators in
`lineEnsembleExterior_eq_comap`. -/
theorem measurable_finiteExteriorEvaluation (k m : ℕ) (a b : ℝ)
    (F : Finset (ExteriorIndex k m a b)) :
    Measurable (finiteExteriorEvaluation k m a b F) := by
  apply measurable_pi_iff.mpr
  intro p
  exact (ContinuousMap.measurable_eval p.val.val.2).comp (measurable_pi_apply p.val.val.1)

/-- The weighted tests in `finiteExterior_weighted_borel_interior` are
integrable for finite ensemble laws and probability kernels. -/
theorem finiteExterior_weighted_continuous_integrable
    (k m : ℕ) (a b : ℝ) (P : Measure LineEnsemble) [IsFiniteMeasure P]
    (K : Kernel (ExteriorPathSpace k m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)))
    [IsMarkovKernel K] (F : Finset (ExteriorIndex k m a b))
    (φ : BoundedContinuousFunction (F → ℝ) ℝ)
    (f : BoundedContinuousFunction (Fin (m + 1) → C(Set.Icc a b, ℝ)) ℝ) :
    Integrable (fun L => φ (finiteExteriorEvaluation k m a b F L) *
      f (interiorRestriction k m a b L)) P ∧
    (∀ L, Integrable f (K (exteriorPathObservation k m a b L))) ∧
    Integrable (fun L => φ (finiteExteriorEvaluation k m a b F L) *
      (∫ z, f z ∂K (exteriorPathObservation k m a b L))) P := by
  have hw : Measurable (fun L => φ (finiteExteriorEvaluation k m a b F L)) :=
    φ.measurable.comp (measurable_finiteExteriorEvaluation k m a b F)
  have hf : Measurable (fun L => f (interiorRestriction k m a b L)) :=
    f.measurable.comp (measurable_interiorRestriction k m a b)
  have hk : Measurable (fun o => ∫ z, f z ∂K o) :=
    (f.measurable.stronglyMeasurable.integral_kernel (κ := K)).measurable
  refine ⟨Integrable.of_bound (hw.mul hf).aestronglyMeasurable (‖φ‖ * ‖f‖)
    (Filter.Eventually.of_forall fun L => ?_), fun L => f.integrable _,
    Integrable.of_bound (hw.mul (hk.comp (measurable_exteriorPathObservation k m a
      b))).aestronglyMeasurable
      (‖φ‖ * ‖f‖) (Filter.Eventually.of_forall fun L => ?_)⟩
  · rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) (f.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) (f.norm_integral_le_norm _) (norm_nonneg _) (norm_nonneg
      _)

/-- The bounded Borel tests in `finiteExterior_weighted_borel_interior` are
integrable for finite ensemble laws and probability kernels. -/
theorem finiteExterior_weighted_borel_integrable
    (k m : ℕ) (a b : ℝ) (P : Measure LineEnsemble) [IsFiniteMeasure P]
    (K : Kernel (ExteriorPathSpace k m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)))
    [IsMarkovKernel K] (F : Finset (ExteriorIndex k m a b))
    (φ : BoundedContinuousFunction (F → ℝ) ℝ)
    (g : (Fin (m + 1) → C(Set.Icc a b, ℝ)) → ℝ) (hg : Measurable g)
    (D : ℝ) (hD : ∀ z, ‖g z‖ ≤ D) :
    Integrable (fun L => φ (finiteExteriorEvaluation k m a b F L) *
      g (interiorRestriction k m a b L)) P ∧
    (∀ L, Integrable g (K (exteriorPathObservation k m a b L))) ∧
    Integrable (fun L => φ (finiteExteriorEvaluation k m a b F L) *
      (∫ z, g z ∂K (exteriorPathObservation k m a b L))) P := by
  have hw : Measurable (fun L => φ (finiteExteriorEvaluation k m a b F L)) :=
    φ.measurable.comp (measurable_finiteExteriorEvaluation k m a b F)
  have hk : Measurable (fun o => ∫ z, g z ∂K o) :=
    (hg.stronglyMeasurable.integral_kernel (κ := K)).measurable
  have hbound (L : LineEnsemble) : ‖∫ z, g z ∂K (exteriorPathObservation k m a b L)‖ ≤ D := by
    simpa only [measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := K (exteriorPathObservation k m a b L))
        (Filter.Eventually.of_forall hD))
  refine ⟨Integrable.of_bound
    (hw.mul (hg.comp (measurable_interiorRestriction k m a b))).aestronglyMeasurable
    (‖φ‖ * D) (Filter.Eventually.of_forall fun L => ?_),
    fun L => Integrable.of_bound hg.aestronglyMeasurable D (Filter.Eventually.of_forall hD),
    Integrable.of_bound (hw.mul (hk.comp (measurable_exteriorPathObservation k m a
      b))).aestronglyMeasurable
      (‖φ‖ * D) (Filter.Eventually.of_forall fun L => ?_)⟩
  · rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) (hD _) (norm_nonneg _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul (φ.norm_coe_le_norm _) (hbound L) (norm_nonneg _) (norm_nonneg _)

/-- The supplied weighted bounded-continuous interior identity extends in Lean
to every bounded Borel interior test, for each nonnegative bounded
continuous test of any finite collection of exterior evaluations, by
`weighted_kernel_borel_test_integral_eq`. -/
theorem finiteExterior_weighted_borel_interior
    (k m : ℕ) (a b : ℝ) (P : Measure LineEnsemble) [IsFiniteMeasure P]
    (K : Kernel (ExteriorPathSpace k m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)))
    [IsMarkovKernel K]
    (F : Finset (ExteriorIndex k m a b))
    (φ : BoundedContinuousFunction (F → ℝ) ℝ) (hφ : ∀ x, 0 ≤ φ x)
    (h : ∀ f : BoundedContinuousFunction (Fin (m + 1) → C(Set.Icc a b, ℝ)) ℝ,
      (∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        f (interiorRestriction k m a b L) ∂P) =
      ∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        (∫ z, f z ∂K (exteriorPathObservation k m a b L)) ∂P)
    (g : (Fin (m + 1) → C(Set.Icc a b, ℝ)) → ℝ) (hg : Measurable g)
    (D : ℝ) (hD : ∀ z, ‖g z‖ ≤ D) :
    (∫ L, φ (finiteExteriorEvaluation k m a b F L) *
      g (interiorRestriction k m a b L) ∂P) =
    ∫ L, φ (finiteExteriorEvaluation k m a b F L) *
      (∫ z, g z ∂K (exteriorPathObservation k m a b L)) ∂P := by
  let J := K.comap (exteriorPathObservation k m a b)
    (measurable_exteriorPathObservation k m a b)
  apply weighted_kernel_borel_test_integral_eq P J (interiorRestriction k m a b)
    (measurable_interiorRestriction k m a b)
    (fun L => φ (finiteExteriorEvaluation k m a b F L))
    (φ.measurable.comp (measurable_finiteExteriorEvaluation k m a b F))
    (fun L => hφ _) ‖φ‖ (fun L => φ.norm_coe_le_norm _) ?_ g hg D hD
  intro f
  exact h f

/-- For a Borel interior event, the finite exterior evaluation laws agree
after weighting by the actual event and the predicted kernel probability,
respectively. This finite-measure uniqueness step applies
`finiteExterior_weighted_borel_interior`. -/
theorem finiteExterior_event_measure_eq
    (k m : ℕ) (a b : ℝ) (P : Measure LineEnsemble) [IsFiniteMeasure P]
    (K : Kernel (ExteriorPathSpace k m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)))
    [IsMarkovKernel K]
    (F : Finset (ExteriorIndex k m a b))
    (h : ∀ (φ : BoundedContinuousFunction (F → ℝ) ℝ)
        (f : BoundedContinuousFunction (Fin (m + 1) → C(Set.Icc a b, ℝ)) ℝ),
      (∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        f (interiorRestriction k m a b L) ∂P) =
      ∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        (∫ z, f z ∂K (exteriorPathObservation k m a b L)) ∂P)
    (B : Set (Fin (m + 1) → C(Set.Icc a b, ℝ))) (hB : MeasurableSet B) :
    (P.restrict ((interiorRestriction k m a b) ⁻¹' B)).map
        (finiteExteriorEvaluation k m a b F) =
      (P.withDensity (fun L => K (exteriorPathObservation k m a b L) B)).map
        (finiteExteriorEvaluation k m a b F) := by
  let e := finiteExteriorEvaluation k m a b F
  let Y := interiorRestriction k m a b
  let d := fun L => K (exteriorPathObservation k m a b L) B
  have he : Measurable e := measurable_finiteExteriorEvaluation k m a b F
  have hY : Measurable Y := measurable_interiorRestriction k m a b
  have hd : Measurable d := (Kernel.measurable_coe K hB).comp
    (measurable_exteriorPathObservation k m a b)
  have hd1 : ∀ L, d L ≤ 1 := fun L => (measure_mono (Set.subset_univ B)).trans (by simp)
  let : IsFiniteMeasure (P.withDensity d) := isFiniteMeasure_withDensity (by
    have hh : (∫⁻ L, d L ∂P) ≤ ∫⁻ _L, (1 : ℝ≥0∞) ∂P := lintegral_mono hd1
    exact (hh.trans_lt (by simpa only [lintegral_const, one_mul] using (measure_lt_top P
      Set.univ))).ne)
  let : IsFiniteMeasure ((P.restrict (Y ⁻¹' B)).map e) := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure ((P.withDensity d).map e) := Measure.isFiniteMeasure_map _ _
  apply ext_of_forall_lintegral_eq_of_IsFiniteMeasure
  intro ψ
  let φ : BoundedContinuousFunction (F → ℝ) ℝ :=
    ⟨⟨fun x => (ψ x).toReal, Continuous.comp' NNReal.continuous_coe ψ.continuous⟩,
      ψ.map_bounded'⟩
  have hφ : ∀ x, 0 ≤ φ x := fun x => (ψ x).val_nonneg
  -- Test the interior event with its indicator, retaining the nonnegative weight.
  have htest := finiteExterior_weighted_borel_interior k m a b P K F φ hφ
    (h φ) (B.indicator (1 : (Fin (m + 1) → C(Set.Icc a b, ℝ)) → ℝ))
    (measurable_const.indicator hB) 1 (fun z => by by_cases hz : z ∈ B <;> simp [hz])
  apply (ENNReal.toReal_eq_toReal_iff' (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ ψ).ne
    (BoundedContinuousFunction.lintegral_lt_top_of_nnreal _ ψ).ne).mp
  rw [BoundedContinuousFunction.toReal_lintegral_coe_eq_integral ψ,
    BoundedContinuousFunction.toReal_lintegral_coe_eq_integral ψ]
  change (∫ x, φ x ∂(P.restrict (Y ⁻¹' B)).map e) =
    ∫ x, φ x ∂(P.withDensity d).map e
  have hφm : Measurable (fun x => φ x) := φ.continuous.measurable
  -- Transfer the tests through the two pushforwards and expand the density.
  rw [integral_map he.aemeasurable hφm.aestronglyMeasurable,
    integral_map he.aemeasurable hφm.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul hd
      (Filter.Eventually.of_forall fun L => (hd1 L).trans_lt ENNReal.one_lt_top)]
  simp only [smul_eq_mul]
  rw [← integral_indicator (hY hB)]
  convert htest using 1 <;> apply integral_congr_ae <;> filter_upwards [] with L
  · by_cases hL : Y L ∈ B <;> simp [Y, e, hL]
  · rw [integral_indicator_one hB]
    change (K (exteriorPathObservation k m a b L) B).toReal * φ (e L) =
      φ (e L) * (K (exteriorPathObservation k m a b L) B).toReal
    exact mul_comm _ _

/-- The finite exterior cylinders, including the empty cylinder, determine
the full exterior-path law for a fixed Borel interior event, by
`finiteExterior_event_measure_eq` and `lineEnsembleExterior_eq_comap`. -/
theorem exteriorPath_event_measure_eq
    (k m : ℕ) (a b : ℝ) (P : Measure LineEnsemble) [IsFiniteMeasure P]
    (K : Kernel (ExteriorPathSpace k m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)))
    [IsMarkovKernel K]
    (h : ∀ (F : Finset (ExteriorIndex k m a b))
        (φ : BoundedContinuousFunction (F → ℝ) ℝ)
        (f : BoundedContinuousFunction (Fin (m + 1) → C(Set.Icc a b, ℝ)) ℝ),
      (∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        f (interiorRestriction k m a b L) ∂P) =
      ∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        (∫ z, f z ∂K (exteriorPathObservation k m a b L)) ∂P)
    (B : Set (Fin (m + 1) → C(Set.Icc a b, ℝ))) (hB : MeasurableSet B) :
    (P.restrict ((interiorRestriction k m a b) ⁻¹' B)).map
        (exteriorPathObservation k m a b) =
      (P.withDensity (fun L => K (exteriorPathObservation k m a b L) B)).map
        (exteriorPathObservation k m a b) := by
  classical
  let U := exteriorObservation k m a b
  let O := exteriorPathObservation k m a b
  let M := P.restrict ((interiorRestriction k m a b) ⁻¹' B)
  let N := P.withDensity (fun L => K (O L) B)
  have hU : Measurable U := by
    apply measurable_pi_iff.mpr
    intro p
    exact (ContinuousMap.measurable_eval p.val.2).comp (measurable_pi_apply p.val.1)
  have hO : Measurable O := measurable_exteriorPathObservation k m a b
  have hd1 : ∀ L, K (O L) B ≤ 1 := fun L =>
    (measure_mono (Set.subset_univ B)).trans (by simp)
  let : IsFiniteMeasure N := isFiniteMeasure_withDensity (by
    have hh : (∫⁻ L, K (O L) B ∂P) ≤ ∫⁻ _L, (1 : ℝ≥0∞) ∂P := lintegral_mono hd1
    exact (hh.trans_lt (by simpa only [lintegral_const, one_mul] using
      (measure_lt_top P Set.univ))).ne)
  let : IsFiniteMeasure (M.map U) := Measure.isFiniteMeasure_map _ _
  let : IsFiniteMeasure (N.map U) := Measure.isFiniteMeasure_map _ _
  -- Every finite projection has the same event-weighted law.
  have hUeq : M.map U = N.map U := by
    apply Measure.ext_of_generateFrom_of_iUnion (measurableCylinders (fun _ : ExteriorIndex k m a b
      => ℝ))
      (fun _ => Set.univ) generateFrom_measurableCylinders.symm
      isPiSystem_measurableCylinders (Set.iUnion_const _)
      (fun _ => univ_mem_measurableCylinders _) (fun _ => measure_ne_top _ _)
    intro C hC
    obtain ⟨F, A, hA, rfl⟩ := (mem_measurableCylinders C).mp hC
    have hf := finiteExterior_event_measure_eq k m a b P K F (h F) B hB
    have hc : MeasurableSet (cylinder F A : Set (ExteriorIndex k m a b → ℝ)) := hA.cylinder F
    rw [Measure.map_apply hU hc, Measure.map_apply hU hc]
    have hf' := congrArg (fun μ : Measure (F → ℝ) => μ A) hf
    rw [Measure.map_apply (measurable_finiteExteriorEvaluation k m a b F) hA,
      Measure.map_apply (measurable_finiteExteriorEvaluation k m a b F) hA] at hf'
    exact hf'
  -- The two observations generate the same field on the ensemble.
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hO hA, Measure.map_apply hO hA]
  have hfield : MeasurableSet[lineEnsembleExterior k m a b] (O ⁻¹' A) := by
    rw [lineEnsembleExterior_eq_comap_exteriorPathObservation]
    exact ⟨A, hA, rfl⟩
  rw [lineEnsembleExterior_eq_comap] at hfield
  obtain ⟨C, hC, hpre⟩ := (MeasurableSpace.measurableSet_comap).mp hfield
  have heq := congrArg (fun μ : Measure (ExteriorIndex k m a b → ℝ) => μ C) hUeq
  rw [Measure.map_apply hU hC, Measure.map_apply hU hC, hpre] at heq
  exact heq

/-- The finite weighted tests identify the full joint law and conditional
interior law by `exteriorPath_event_measure_eq` and
`condDistrib_ae_eq_of_measure_eq_compProd_of_measurable`. -/
theorem exteriorPath_joint_and_condDistrib
    (k m : ℕ) (a b : ℝ) (P : Measure LineEnsemble) [IsProbabilityMeasure P]
    (K : Kernel (ExteriorPathSpace k m a b) (Fin (m + 1) → C(Set.Icc a b, ℝ)))
    [IsMarkovKernel K]
    (h : ∀ (F : Finset (ExteriorIndex k m a b))
        (φ : BoundedContinuousFunction (F → ℝ) ℝ)
        (f : BoundedContinuousFunction (Fin (m + 1) → C(Set.Icc a b, ℝ)) ℝ),
      (∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        f (interiorRestriction k m a b L) ∂P) =
      ∫ L, φ (finiteExteriorEvaluation k m a b F L) *
        (∫ z, f z ∂K (exteriorPathObservation k m a b L)) ∂P) :
    P.map (fun L => (exteriorPathObservation k m a b L, interiorRestriction k m a b L)) =
        (P.map (exteriorPathObservation k m a b)) ⊗ₘ K ∧
      condDistrib (interiorRestriction k m a b) (exteriorPathObservation k m a b) P
        =ᵐ[P.map (exteriorPathObservation k m a b)] K := by
  let O := exteriorPathObservation k m a b
  let Y := interiorRestriction k m a b
  have hO : Measurable O := measurable_exteriorPathObservation k m a b
  have hY : Measurable Y := measurable_interiorRestriction k m a b
  have hjoint : P.map (fun L => (O L, Y L)) = (P.map O) ⊗ₘ K := by
    -- Equality of the fixed-event exterior measures gives every rectangle.
    apply Measure.ext_prod
    intro A B hA hB
    have heq := congrArg (fun μ : Measure (ExteriorPathSpace k m a b) => μ A)
      (exteriorPath_event_measure_eq k m a b P K h B hB)
    rw [Measure.map_apply hO hA, Measure.map_apply hO hA,
      Measure.restrict_apply (hO hA), withDensity_apply _ (hO hA)] at heq
    rw [Measure.map_apply (hO.prodMk hY) (hA.prod hB),
      Measure.compProd_apply_prod hA hB,
      setLIntegral_map hA (Kernel.measurable_coe K hB) hO]
    simpa only [Set.mk_preimage_prod, Set.inter_comm] using heq
  exact ⟨hjoint, condDistrib_ae_eq_of_measure_eq_compProd_of_measurable hO hY hjoint⟩

end PathLaws.BrownianBridgeGibbs
