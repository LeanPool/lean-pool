/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridGlobalLimit
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridContinuumEvaluation
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Brownian continuum finite distributions -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PathLaws.DL

local notation "I" => StrictTimeRectangleIndex
local notation "K" => strictTimeRectangle
local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
local instance (i : I) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)
local instance (i : I) : CompactSpace (brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i))
  :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- A canonical cover rectangle containing a strict-time point, chosen using
`liftedRectangle_interior_cover` (DOV §11). -/
noncomputable def finiteEvaluationRectangle (z : X) : I :=
  Classical.choose (liftedRectangle_interior_cover z)

/-- The chosen rectangle contains the original physical point, by
`liftedRectangle_interior_cover` (DOV §11). -/
theorem mem_finiteEvaluationRectangle (z : X) :
    z.val ∈ K (finiteEvaluationRectangle z) := by
  -- An interior point belongs to the lifted rectangle itself.
  have h : z ∈ strictTimeLiftedRectangle (finiteEvaluationRectangle z) :=
    interior_subset (Classical.choose_spec (liftedRectangle_interior_cover z))
  exact h

/-- Evaluate each joint restriction at its original physical point, using
`finiteEvaluationRectangle` (DOV §11). -/
noncomputable def finiteRestrictionEvaluation {m : ℕ} (z : Fin m → X)
    (f : ∀ i : I, C(K i, ℝ)) : Fin m → ℝ :=
  fun j => f (finiteEvaluationRectangle (z j))
    ⟨(z j).val, mem_finiteEvaluationRectangle (z j)⟩

/-- Finite joint restriction evaluation is continuous, by
`continuous_eval_const` (DOV §11). -/
theorem continuous_finiteRestrictionEvaluation {m : ℕ} (z : Fin m → X) :
    Continuous (finiteRestrictionEvaluation z) := by
  -- Every coordinate is evaluation after a product projection.
  apply continuous_pi
  intro j
  exact (continuous_eval_const _).comp (continuous_apply _)

/-- Evaluating physical restrictions recovers the same global evaluations, by
`physicalRestrictions` and `strictTimeRectangleHomeomorph` (DOV §11). -/
theorem finiteRestrictionEvaluation_physicalRestrictions {m : ℕ} (z : Fin m → X)
    (g : C(X, ℝ)) :
    finiteRestrictionEvaluation z (physicalRestrictions g) = fun j => g (z j) := by
  -- The rectangle homeomorphism preserves the physical point.
  funext j
  rfl

/-- The common-index literal continuum readout, padded before the chosen
rectangle reaches its mesh threshold, using `brownianSequenceContinuumEvaluation`
(DOV §11). -/
noncomputable def brownianFiniteContinuumEvaluation {Ω : Type*}
    (W : ℤ → Ω → C(ℝ, ℝ)) {m : ℕ} (z : Fin m → X)
    (n : ℕ) (ω : Ω) : Fin m → ℝ := fun j =>
  let i := finiteEvaluationRectangle (z j)
  if brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) ≤ n then
    brownianSequenceContinuumEvaluation (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) W
      (n - brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
        (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i))
      ⟨(z j).val, mem_finiteEvaluationRectangle (z j)⟩ ω
  else 0

/-- The padded finite continuum vector is measurable on the completed sample,
by `measurable_brownianSequenceContinuumEvaluation` (DOV §11). -/
theorem measurable_brownianFiniteContinuumEvaluation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) {m : ℕ} (z : Fin m → X) (n : ℕ) :
    @Measurable (NullMeasurableSpace Ω μ) (Fin m → ℝ) _ _
      (brownianFiniteContinuumEvaluation W z n) := by
  -- Finite product measurability reduces to each fixed guarded coordinate.
  apply Measurable.of_eval
  intro j
  classical
  by_cases h : brownianSequenceStart (R₀ (finiteEvaluationRectangle (z j)))
      (a₀ (finiteEvaluationRectangle (z j))) (b₀ (finiteEvaluationRectangle (z j)))
      (c₀ (finiteEvaluationRectangle (z j))) (d₀ (finiteEvaluationRectangle (z j)))
      (hR₀ _) (hab₀ _) (hbc₀ _) (hcd₀ _) ≤ n
  · simpa only [brownianFiniteContinuumEvaluation, ite_eq_left h] using
      measurable_brownianSequenceContinuumEvaluation _ _ _ _ _ _ _ _ _ μ W hW _ _
  · simpa only [brownianFiniteContinuumEvaluation, ite_eq_right h] using
      (measurable_const : Measurable (fun _ : NullMeasurableSpace Ω μ => (0 : ℝ)))

/-- Each padded continuum coordinate approaches the corresponding joint field
coordinate in probability, by `brownianSequence_continuum_tendsto` (DOV §11). -/
theorem brownianFiniteContinuum_coordinate_tendsto {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    {m : ℕ} (z : Fin m → X) (j : Fin m) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n : ℕ => μ.completion {ω | ε < |brownianFiniteContinuumEvaluation W z n ω j -
      finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω)
        j|})
      atTop (𝓝 0) := by
  classical
  let i := finiteEvaluationRectangle (z j)
  let start := brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i)
  let p : K i := ⟨(z j).val, mem_finiteEvaluationRectangle (z j)⟩
  -- The offset local index tends to infinity with the common original index.
  have ht := (brownianSequence_continuum_tendsto (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
    (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) μ W hW hind p ε hε).comp
      (tendsto_sub_atTop_nat start)
  -- Once the threshold is reached both coordinates use the same sample and mesh.
  apply ht.congr'
  filter_upwards [eventually_ge_atTop start] with n hn
  apply congrArg μ.completion
  ext ω
  dsimp [i, start, p] at *
  simp only [brownianFiniteContinuumEvaluation, finiteRestrictionEvaluation,
    brownianJointField, ite_eq_left hn]
  rfl

/-- The finite continuum vector approaches the joint interpolant in probability,
by `brownianFiniteContinuum_coordinate_tendsto` (DOV §11). -/
theorem brownianFiniteContinuum_tendstoInMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    {m : ℕ} (z : Fin m → X) :
    TendstoInMeasure μ.completion
      (fun n ω => brownianFiniteContinuumEvaluation W z n ω -
        finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω))
      atTop 0 := by
  classical
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  -- The finite sum of coordinate discrepancy probabilities tends to zero.
  have hsum : Tendsto (fun n : ℕ => ∑ j : Fin m, μ.completion {ω |
      ε / 2 < |brownianFiniteContinuumEvaluation W z n ω j -
        finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω)
          j|})
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      (tendsto_finsetSum Finset.univ fun j _ =>
        brownianFiniteContinuum_coordinate_tendsto μ W hW hind z j (ε / 2) (by linarith))
  -- A vector exceeding ε must have a coordinate exceeding ε/2, including for Fin 0.
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum
  · exact Filter.Eventually.of_forall (fun _ => bot_le)
  · filter_upwards with n
    calc
      μ.completion {ω | ε ≤ ‖(brownianFiniteContinuumEvaluation W z n ω -
        finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω))
          - 0‖} ≤
      μ.completion (⋃ j : Fin m, {ω | ε / 2 < |brownianFiniteContinuumEvaluation W z n ω j -
        finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω)
          j|}) := by
          apply measure_mono
          intro ω hω
          by_contra hn
          have hall : ∀ j : Fin m, |brownianFiniteContinuumEvaluation W z n ω j -
              finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W
                n ω) j| ≤ ε / 2 := by
            intro j
            have hj : ¬ ε / 2 < |brownianFiniteContinuumEvaluation W z n ω j -
              finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W
                n ω) j| := by
              intro hj
              exact hn (mem_iUnion.mpr ⟨j, hj⟩)
            exact le_of_not_gt hj
          have hb : ‖brownianFiniteContinuumEvaluation W z n ω -
              finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W
                n ω)‖ ≤ ε / 2 := by
            apply (pi_norm_le_iff_of_nonneg (by linarith)).2
            intro j
            simpa only [Pi.sub_apply, Real.norm_eq_abs] using hall j
          simp only [sub_zero, mem_ofPred_eq] at hω
          linarith
      _ ≤ ∑ j : Fin m, μ.completion {ω | ε / 2 < |brownianFiniteContinuumEvaluation W z n ω j -
        finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω)
          j|} := by
          have hu := measure_iUnion_le (μ := μ.completion) (fun j : Fin m =>
            {ω : NullMeasurableSpace Ω μ | ε / 2 < |brownianFiniteContinuumEvaluation W z n ω j -
              finiteRestrictionEvaluation z (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W
                n ω) j|})
          rw [tsum_fintype] at hu
          exact hu

/-- One subsequence of the joint interpolant laws has all finite evaluation
limits under the same global law, by `brownian_global_interpolant_subseq`
and `ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous` (DOV §11). -/
theorem brownian_global_interpolant_finite_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (m : ℕ) (z : Fin m → X),
        Tendsto (fun n => (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀
          μ W hW (φ n)).map (finiteRestrictionEvaluation z)) atTop
          (𝓝 (P.map (fun g => fun j => g (z j)))) := by
  -- Use the single joint subsequence and the law of its glued path.
  obtain ⟨Q, φ, hφ, hlim, P, hP⟩ :=
    brownian_global_interpolant_subseq μ W hW hind
  refine ⟨P, φ, hφ, ?_⟩
  intro m z
  -- Continuous finite evaluation sends the joint weak limit to its pushforward.
  have ht := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hlim
    (continuous_finiteRestrictionEvaluation z)
  have heq : Q.map (finiteRestrictionEvaluation z) =
      P.map (fun g => fun j => g (z j)) := by
    apply Subtype.ext
    change Q.toMeasure.map (finiteRestrictionEvaluation z) =
      P.toMeasure.map (fun g => fun j => g (z j))
    rw [← hP]
    change (P.toMeasure.map physicalRestrictions).map (finiteRestrictionEvaluation z) = _
    rw [Measure.map_map (continuous_finiteRestrictionEvaluation z).measurable
      measurable_physicalRestrictions]
    congr 1
  change Tendsto (fun n => (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀
    μ W hW (φ n)).map (finiteRestrictionEvaluation z)) atTop
    (𝓝 (Q.map (finiteRestrictionEvaluation z))) at ht
  rw [heq] at ht
  exact ht

local instance {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure μ.completion := ⟨by
  change μ Set.univ = 1
  exact measure_univ⟩

/-- Given finite interpolant limits, completion and the floor comparison yield
finite continuum limits, by `brownianFiniteContinuum_tendstoInMeasure` and
`tendstoInDistribution_of_tendstoInMeasure_sub` (DOV §11). -/
theorem brownian_continuum_finite_distributions_of_interpolant_limit
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ)
    (P : ProbabilityMeasure C(X, ℝ)) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (hlim : ∀ (m : ℕ) (z : Fin m → X),
      Tendsto (fun n => (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀
        μ W hW (φ n)).map (finiteRestrictionEvaluation z)) atTop
        (𝓝 (P.map (fun g => fun j => g (z j))))) :
    ∀ (m : ℕ) (z : Fin m → X),
      TendstoInDistribution
        (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
        atTop (fun g : C(X, ℝ) => fun j => g (z j))
        (fun _ => μ.completion) P.toMeasure := by
  intro m z
  let F := fun n (ω : Ω) => finiteRestrictionEvaluation z
    (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W n ω)
  have hF (n : ℕ) : AEMeasurable (F n) μ :=
    (continuous_finiteRestrictionEvaluation z).measurable.comp_aemeasurable
      (aemeasurable_brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n)
  have hFc (n : ℕ) : @Measurable (NullMeasurableSpace Ω μ) (Fin m → ℝ) _ _ (F n) :=
    (hF n).nullMeasurable
  -- Completion leaves the law of each finite interpolant vector unchanged.
  have hmap (n : ℕ) : μ.completion.map (fun ω : NullMeasurableSpace Ω μ => F n ω) = μ.map (F n)
    := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply (hFc n) hA, Measure.map_apply_of_aemeasurable (hF n) hA]
    rfl
  have hX : TendstoInDistribution (fun n (ω : NullMeasurableSpace Ω μ) => F (φ n) ω)
      atTop (fun g : C(X, ℝ) => fun j => g (z j)) (fun _ => μ.completion) P.toMeasure := by
    refine ⟨fun n => (hFc (φ n)).aemeasurable, ?_, ?_⟩
    · exact (continuous_pi fun j => continuous_eval_const (z j)).measurable.aemeasurable
    · have hseq : (fun n => (⟨μ.completion.map (fun ω : NullMeasurableSpace Ω μ => F (φ n) ω),
          (Measure.isProbabilityMeasure_map_iff (hFc (φ n)).aemeasurable).2 inferInstance⟩ :
            ProbabilityMeasure (Fin m → ℝ))) =
          (fun n => (brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (φ n)).map
            (finiteRestrictionEvaluation z)) := by
        funext n
        apply ProbabilityMeasure.toMeasure_injective
        change μ.completion.map (fun ω : NullMeasurableSpace Ω μ => F (φ n) ω) =
          (μ.map (brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ W (φ n))).map
            (finiteRestrictionEvaluation z)
        rw [hmap]
        symm
        exact AEMeasurable.map_map_of_aemeasurable
          (continuous_finiteRestrictionEvaluation z).measurable.aemeasurable
          (aemeasurable_brownianJointField R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (φ n))
      have h := hlim m z
      rw [← hseq] at h
      exact h
  -- The finite union bound persists along the same subsequence; apply Slutsky.
  have hdiff := (brownianFiniteContinuum_tendstoInMeasure μ W hW hind z).comp hφ.tendsto_atTop
  apply tendstoInDistribution_of_tendstoInMeasure_sub
    (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
    (fun g : C(X, ℝ) => fun j => g (z j)) hX
  · exact hdiff
  · intro n
    exact (measurable_brownianFiniteContinuumEvaluation μ W hW z (φ n)).aemeasurable

/-- The literal finite continuum readouts converge jointly along one strictly
increasing original-index subsequence to evaluations of the same glued path law,
by `brownian_global_interpolant_finite_subseq`,
`brownianFiniteContinuum_tendstoInMeasure`, and Slutsky (DOV §11). -/
theorem brownian_continuum_finite_distributions_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ) :
    ∃ P : ProbabilityMeasure C(X, ℝ), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (m : ℕ) (z : Fin m → X),
        TendstoInDistribution
          (fun n (ω : NullMeasurableSpace Ω μ) => brownianFiniteContinuumEvaluation W z (φ n) ω)
          atTop (fun g : C(X, ℝ) => fun j => g (z j))
          (fun _ => μ.completion) P.toMeasure := by
  -- Extract the common interpolant limit, then use the completion and floor comparison.
  obtain ⟨P, φ, hφ, hlim⟩ := brownian_global_interpolant_finite_subseq μ W hW hind
  exact ⟨P, φ, hφ,
    brownian_continuum_finite_distributions_of_interpolant_limit μ W hW hind P φ hφ hlim⟩

end PathLaws.DL
