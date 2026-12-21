/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridLocalLimit

/-! # Brownian temporal grid joint limit -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PathLaws.DL

variable {ι : Type*} [Countable ι]
variable (R a b c d : ι → ℝ)
variable (hR : ∀ i, 0 ≤ R i) (hab : ∀ i, a i ≤ b i)
  (hbc : ∀ i, b i < c i) (hcd : ∀ i, c i ≤ d i)

local notation "K" i => brownianPhysicalRectangle (R i) (a i) (b i) (c i) (d i)
local notation "start[" i "]" => brownianSequenceStart (R i) (a i) (b i) (c i) (d i)
  (hR i) (hab i) (hbc i) (hcd i)

/-- The common-index field uses the guarded floor field once its local threshold
is reached, and the zero path beforehand (DOV §11). -/
noncomputable def brownianJointField {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (n : ℕ) (ω : Ω) (i : ι) : C(K i, ℝ) :=
  if start[i] ≤ n then
    brownianSequenceField (R i) (a i) (b i) (c i) (d i)
      (hR i) (hab i) (hbc i) (hcd i) W (n - start[i]) ω
  else 0

omit [Countable ι] in
/-- The local mesh at a reached threshold has the original index, by
`brownianSequenceIndex_eq` (DOV §11). -/
theorem brownianJointIndex_eq (i : ι) (n : ℕ) (hn : start[i] ≤ n) :
    brownianSequenceIndex (R i) (a i) (b i) (c i) (d i)
      (hR i) (hab i) (hbc i) (hcd i) (n - start[i]) = (n : ℝ) := by
  -- The local offset cancels the chosen starting index.
  rw [brownianSequenceIndex_eq, Nat.add_sub_of_le hn]

omit [Countable ι] in
/-- At every reached threshold the common-index coordinate is the actual
restricted floor field, by `brownianSequenceField` (DOV §11). -/
theorem brownianJointField_eq {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (i : ι) (n : ℕ) (hn : start[i] ≤ n) (ω : Ω) :
    brownianJointField R a b c d hR hab hbc hcd W n ω i =
      brownianSequenceField (R i) (a i) (b i) (c i) (d i)
        (hR i) (hab i) (hbc i) (hcd i) W (n - start[i]) ω := by
  -- Select the guarded branch.
  simp only [brownianJointField, ite_eq_left hn]

/-- The common-index field is a.e. measurable by
`aemeasurable_brownianSequenceField` (DOV §11). -/
theorem aemeasurable_brownianJointField {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (n : ℕ) :
    AEMeasurable (brownianJointField R a b c d hR hab hbc hcd W n) μ := by
  -- Countable product measurability reduces to each guarded coordinate.
  apply AEMeasurable.of_eval
  intro i
  by_cases hi : start[i] ≤ n
  · simpa only [brownianJointField, ite_eq_left hi] using
      aemeasurable_brownianSequenceField (R i) (a i) (b i) (c i) (d i)
        (hR i) (hab i) (hbc i) (hcd i) μ W hW (n - start[i])
  · simpa only [brownianJointField, ite_eq_right hi] using
      (aemeasurable_const : AEMeasurable (fun _ : Ω => (0 : C(K i, ℝ))) μ)

/-- The actual joint pushforward of the common Brownian sample, using
`aemeasurable_brownianJointField` (DOV §11). -/
noncomputable def brownianJointLaw {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (n : ℕ) :
    ProbabilityMeasure (∀ i, C(K i, ℝ)) :=
  ⟨μ.map (brownianJointField R a b c d hR hab hbc hcd W n),
    (Measure.isProbabilityMeasure_map_iff
      (aemeasurable_brownianJointField R a b c d hR hab hbc hcd μ W hW n)).2 inferInstance⟩

/-- The coordinate marginal of the joint pushforward is the corresponding
field pushforward, by `AEMeasurable.map_map_of_aemeasurable` (DOV §11). -/
theorem brownianJointLaw_marginal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (n : ℕ) (i : ι) :
    ((brownianJointLaw R a b c d hR hab hbc hcd μ W hW n).map (fun f => f i)).toMeasure =
      μ.map (fun ω => brownianJointField R a b c d hR hab hbc hcd W n ω i) := by
  -- Compose the actual pushforward with the measurable coordinate projection.
  change (μ.map (brownianJointField R a b c d hR hab hbc hcd W n)).map _ = _
  rw [AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply i).aemeasurable
    (aemeasurable_brownianJointField R a b c d hR hab hbc hcd μ W hW n)]
  rfl

/-- At reached thresholds the coordinate marginal is the accepted local law,
by `brownianSequenceLaw_toMeasure` (DOV §11). -/
theorem brownianJointLaw_marginal_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (n : ℕ) (i : ι)
    (hn : start[i] ≤ n) :
    ((brownianJointLaw R a b c d hR hab hbc hcd μ W hW n).map (fun f => f i)).toMeasure =
      (brownianSequenceLaw (R i) (a i) (b i) (c i) (d i)
        (hR i) (hab i) (hbc i) (hcd i) μ W hW (n - start[i])).toMeasure := by
  -- Both laws are pushforwards of the same field on the same sample space.
  rw [brownianJointLaw_marginal, brownianSequenceLaw_toMeasure]
  congr 1
  funext ω
  exact brownianJointField_eq R a b c d hR hab hbc hcd W i n hn ω

omit [Countable ι] in
 /-- Eventually each coordinate is its actual guarded floor field, by
`brownianJointField_eq` (DOV §11). -/
theorem brownianJointField_eventually {Ω : Type*} (W : ℤ → Ω → C(ℝ, ℝ))
    (i : ι) : ∀ᶠ n : ℕ in atTop, ∀ ω,
      brownianJointField R a b c d hR hab hbc hcd W n ω i =
        brownianSequenceField (R i) (a i) (b i) (c i) (d i)
          (hR i) (hab i) (hbc i) (hcd i) W (n - start[i]) ω := by
  -- Every sufficiently large original index reaches the local threshold.
  filter_upwards [eventually_ge_atTop (start[i])] with n hn ω
  exact brownianJointField_eq R a b c d hR hab hbc hcd W i n hn ω

local instance (i : ι) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- The actual joint laws have one weakly convergent subsequence, by
`brownianSequenceLaw_tight` and `exists_subseq_tendsto_of_countable_marginals`
(DOV §11). -/
theorem brownianJointLaw_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ) :
    ∃ Q : ProbabilityMeasure (∀ i, C(K i, ℝ)), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun n => brownianJointLaw R a b c d hR hab hbc hcd μ W hW (φ n))
        atTop (𝓝 Q) := by
  classical
  -- Each marginal range lies in the local tight range plus the zero-path law.
  apply exists_subseq_tendsto_of_countable_marginals (fun i => C(K i, ℝ))
  intro i
  have ht := brownianSequenceLaw_tight (R i) (a i) (b i) (c i) (d i)
    (hR i) (hab i) (hbc i) (hcd i) μ W hW hind
  have hz : IsTightMeasureSet ({Measure.dirac (0 : C(K i, ℝ))} : Set (Measure C(K i, ℝ))) :=
    isTightMeasureSet_singleton
  apply (ht.union hz).subset
  rintro ν ⟨n, rfl⟩
  by_cases hn : start[i] ≤ n
  · left
    exact ⟨_, ⟨n - start[i], rfl⟩,
      (brownianJointLaw_marginal_eq R a b c d hR hab hbc hcd μ W hW n i hn).symm⟩
  · right
    change ((brownianJointLaw R a b c d hR hab hbc hcd μ W hW n).map (fun f => f i)).toMeasure ∈ _
    rw [brownianJointLaw_marginal]
    simp only [brownianJointField, ite_eq_right hn, Measure.map_const, measure_univ,
      one_smul, mem_singleton_iff]

end PathLaws.DL
