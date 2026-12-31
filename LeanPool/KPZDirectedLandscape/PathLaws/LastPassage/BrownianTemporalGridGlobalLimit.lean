/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.BrownianTemporalGridLimitOverlaps
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.StrictTimeRectangleCover

/-! # Brownian temporal grid global limit -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace PathLaws.DL

local notation "I" => StrictTimeRectangleIndex
local notation "K" => strictTimeRectangle
local notation "S" => strictTimeLiftedRectangle
local notation "X" => {z : Fin 4 → ℝ // z 2 < z 3}
/-- Each physical rectangle is compact in its subspace topology. -/
local instance (i : I) : CompactSpace (K i) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)

/-- Each lifted rectangle is compact in the ordered space-time domain. -/
local instance (i : I) : CompactSpace (S i) :=
  isCompact_iff_compactSpace.mp (isCompact_strictTimeLiftedRectangle i)

/-- Transport physical rectangle paths to the lifted rectangles using
`strictTimeRectangleHomeomorph` (DOV §11). -/
noncomputable def liftedRectanglePaths (f : ∀ i : I, C(K i, ℝ)) : ∀ i : I, C(S i, ℝ) :=
  fun i => (f i).comp ⟨strictTimeRectangleHomeomorph i, (strictTimeRectangleHomeomorph
    i).continuous⟩

/-- The transport preserves every overlap equality, by
`strictTimeRectangleHomeomorph` (DOV §11). -/
theorem liftedRectanglePaths_compatible (f : ∀ i : I, C(K i, ℝ))
    (hf : Compatible K f) : Compatible S (liftedRectanglePaths f) := by
  -- Both homeomorphisms preserve the underlying physical coordinate.
  intro i j x hi hj
  exact hf i j x.val hi hj

/-- The rectangle transport is measurable, by `continuous_precomp` (DOV §11). -/
theorem measurable_liftedRectanglePaths : Measurable liftedRectanglePaths := by
  -- Each coordinate is continuous precomposition with a fixed homeomorphism.
  apply (continuous_pi fun i => ?_).measurable
  exact (ContinuousMap.continuous_precomp ⟨strictTimeRectangleHomeomorph i,
    (strictTimeRectangleHomeomorph i).continuous⟩).comp
    (continuous_apply i)

/-- The canonical rectangle interiors cover the strict-time domain, by
`strictTimeLiftedRectangle_interior_cover` (DOV §11). -/
theorem liftedRectangle_interior_cover (x : X) : ∃ i, x ∈ interior (S i) := by
  -- Unpack membership in the union of the interiors.
  have hx : x ∈ ⋃ i, interior (S i) := by rw [strictTimeLiftedRectangle_interior_cover]; trivial
  exact mem_iUnion.mp hx

/-- Glue a compatible family of physical rectangle paths using
`PathLaws.glue` and the canonical cover (DOV §11). -/
noncomputable def gluePhysicalPaths (f : {f : ∀ i : I, C(K i, ℝ) // Compatible K f}) : C(X, ℝ) :=
  PathLaws.glue S liftedRectangle_interior_cover
    ⟨liftedRectanglePaths f.val, liftedRectanglePaths_compatible f.val f.property⟩

/-- Gluing recovers every transported physical rectangle path, by
`PathLaws.glue_restrict` (DOV §11). -/
theorem gluePhysicalPaths_restrict (f : {f : ∀ i : I, C(K i, ℝ) // Compatible K f}) (i : I) :
    (gluePhysicalPaths f).restrict (S i) = liftedRectanglePaths f.val i := by
  -- Apply the exact restriction identity to the transported family.
  exact PathLaws.glue_restrict S liftedRectangle_interior_cover _ i

/-- The canonical physical-path gluing map is measurable, by
`PathLaws.measurable_glue` (DOV §11). -/
theorem measurable_gluePhysicalPaths : Measurable gluePhysicalPaths := by
  -- First transport into the compatible subtype, then glue the compact cover.
  have ht : Measurable (fun f : {f : ∀ i : I, C(K i, ℝ) // Compatible K f} =>
      (⟨liftedRectanglePaths f.val, liftedRectanglePaths_compatible f.val f.property⟩ :
        {g : ∀ i : I, C(S i, ℝ) // Compatible S g})) :=
    (measurable_liftedRectanglePaths.comp measurable_subtypeVal).subtype_mk
  have hg : Measurable (PathLaws.glue S liftedRectangle_interior_cover) := by
    exact (PathLaws.continuous_glue S liftedRectangle_interior_cover
      isCompact_strictTimeLiftedRectangle).measurable
  exact hg.comp ht

/-- Restrict a global path to all physical rectangles using
`strictTimeRectangleHomeomorph` (DOV §11). -/
noncomputable def physicalRestrictions (g : C(X, ℝ)) : ∀ i : I, C(K i, ℝ) :=
  fun i => (g.restrict (S i)).comp
    ⟨(strictTimeRectangleHomeomorph i).symm, (strictTimeRectangleHomeomorph i).symm.continuous⟩

/-- The joint restriction map is measurable, by `ContinuousMap.continuous_restrict`
and `ContinuousMap.continuous_precomp` (DOV §11). -/
theorem measurable_physicalRestrictions : Measurable physicalRestrictions := by
  -- Each coordinate restricts and then changes coordinates continuously.
  apply (continuous_pi fun i => ?_).measurable
  exact (ContinuousMap.continuous_precomp
    ⟨(strictTimeRectangleHomeomorph i).symm, (strictTimeRectangleHomeomorph
      i).symm.continuous⟩).comp
      (ContinuousMap.continuous_restrict (S i))

/-- The joint restrictions of the glued path are exactly the original family,
by `gluePhysicalPaths_restrict` (DOV §11). -/
theorem physicalRestrictions_gluePhysicalPaths
    (f : {f : ∀ i : I, C(K i, ℝ) // Compatible K f}) :
    physicalRestrictions (gluePhysicalPaths f) = f.val := by
  -- The two homeomorphisms cancel on each rectangle.
  funext i
  ext x
  have h := gluePhysicalPaths_restrict f i
  have hx := congrArg (fun p : C(S i, ℝ) => p ((strictTimeRectangleHomeomorph i).symm x)) h
  exact hx

/-- A joint law concentrated on compatible physical paths glues to a global
probability law with the same joint restrictions, by `gluePhysicalPaths_restrict`
and `MeasurableEmbedding.map_comap` (DOV §11). -/
theorem exists_globalLaw_of_compatible
    (Q : ProbabilityMeasure (∀ i : I, C(K i, ℝ)))
    (hQ : (Q : Measure (∀ i : I, C(K i, ℝ))) {f | Compatible K f} = 1) :
    ∃ P : ProbabilityMeasure C(X, ℝ),
      (P.map physicalRestrictions).toMeasure = Q.toMeasure := by
  classical
  let T := {f : ∀ i : I, C(K i, ℝ) // Compatible K f}
  let ν : Measure T := (Q : Measure (∀ i : I, C(K i, ℝ))).comap Subtype.val
  have hme : MeasurableEmbedding (Subtype.val : T → ∀ i : I, C(K i, ℝ)) :=
    MeasurableEmbedding.subtypeVal (isClosed_compatible K).measurableSet
  -- Full mass on the closed compatibility set recovers the joint law.
  have hmap : ν.map Subtype.val = (Q : Measure (∀ i : I, C(K i, ℝ))) := by
    rw [hme.map_comap]
    apply Measure.restrict_eq_self_of_ae_mem
    have ha : ∀ᵐ f ∂(Q : Measure (∀ i : I, C(K i, ℝ))), Compatible K f :=
      (ae_iff_measure_eq (isClosed_compatible K).measurableSet.nullMeasurableSet).2 (by
        simpa only [measure_univ] using hQ)
    filter_upwards [ha] with f hf
    exact ⟨⟨f, hf⟩, rfl⟩
  have hprob : IsProbabilityMeasure ν := by
    apply (Measure.isProbabilityMeasure_map_iff hme.measurable.aemeasurable).1
    rw [hmap]
    infer_instance
  let P : ProbabilityMeasure C(X, ℝ) := ⟨ν.map gluePhysicalPaths,
    (Measure.isProbabilityMeasure_map_iff measurable_gluePhysicalPaths.aemeasurable).2 hprob⟩
  refine ⟨P, ?_⟩
  -- The exact restriction identity identifies the whole joint pushforward.
  change (ν.map gluePhysicalPaths).map physicalRestrictions = _
  rw [Measure.map_map measurable_physicalRestrictions measurable_gluePhysicalPaths]
  have heq : physicalRestrictions ∘ gluePhysicalPaths = (Subtype.val : T → ∀ i : I, C(K i, ℝ)) := by
    funext f
    exact physicalRestrictions_gluePhysicalPaths f
  rw [heq, hmap]

/-- The spatial radius of the indexed physical rectangle. -/
noncomputable abbrev R₀ : I → ℝ := (fun (i : StrictTimeRectangleIndex) => (strictTimeFiniteCover
  i.1).R i.2.val)
/-- The first lower time boundary of the indexed rectangle. -/
noncomputable abbrev a₀ : I → ℝ := (fun (i : StrictTimeRectangleIndex) => (strictTimeFiniteCover
  i.1).a i.2.val)
/-- The first upper time boundary of the indexed rectangle. -/
noncomputable abbrev b₀ : I → ℝ := (fun (i : StrictTimeRectangleIndex) => (strictTimeFiniteCover
  i.1).b i.2.val)
/-- The second lower time boundary of the indexed rectangle. -/
noncomputable abbrev c₀ : I → ℝ := (fun (i : StrictTimeRectangleIndex) => (strictTimeFiniteCover
  i.1).c i.2.val)
/-- The second upper time boundary of the indexed rectangle. -/
noncomputable abbrev d₀ : I → ℝ := (fun (i : StrictTimeRectangleIndex) => (strictTimeFiniteCover
  i.1).d i.2.val)
/-- The positivity of the radius of the indexed rectangle. -/
abbrev hR₀ := (fun (i : StrictTimeRectangleIndex) => (strictTimeRectangle_bounds i).1)
/-- The ordering of the first pair of time boundaries. -/
abbrev hab₀ := (fun (i : StrictTimeRectangleIndex) => (strictTimeRectangle_bounds i).2.1)
/-- The strict gap between the first upper boundary and the second lower boundary. -/
abbrev hbc₀ := (fun (i : StrictTimeRectangleIndex) => (strictTimeRectangle_bounds i).2.2.1)
/-- The ordering of the second pair of time boundaries. -/
abbrev hcd₀ := (fun (i : StrictTimeRectangleIndex) => (strictTimeRectangle_bounds i).2.2.2)
/-- The coordinate presentation of the indexed physical rectangle is compact. -/
local instance (i : I) :
    CompactSpace (brownianPhysicalRectangle (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)) :=
  isCompact_iff_compactSpace.mp (isCompact_brownianPhysicalRectangle _ _ _ _ _)


/-- Each canonical prelimit coordinate is the original Brownian sequence law
after its threshold, by `brownianJointLaw_marginal_eq` (DOV §11). -/
theorem brownian_canonicalJointLaw_marginal {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (n : ℕ) (i : I)
    (hn : brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
      (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) ≤ n) :
    ((brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n).map
      (fun f => f i)).toMeasure =
      (brownianSequenceLaw (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
        (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i) μ W hW
        (n - brownianSequenceStart (R₀ i) (a₀ i) (b₀ i) (c₀ i) (d₀ i)
          (hR₀ i) (hab₀ i) (hbc₀ i) (hcd₀ i))).toMeasure := by
  -- The joint and local laws are pushforwards of the same Brownian samples.
  exact brownianJointLaw_marginal_eq R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW n i hn

/-- The canonical Brownian joint laws admit one actual weak subsequential limit
whose full joint distribution is realized by restrictions of a global continuous
path law, by `brownianJointLaw_subseq`,
`brownianJointLaw_limit_compatible_measure`, and `exists_globalLaw_of_compatible`
(DOV §11). -/
theorem brownian_global_interpolant_subseq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (W : ℤ → Ω → C(ℝ, ℝ))
    (hW : ∀ j, IsTwoSidedBrownianReal (W j) μ) (hind : iIndepFun W μ) :
    ∃ Q : ProbabilityMeasure (∀ i : I, C(K i, ℝ)), ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
      Tendsto (fun n => brownianJointLaw R₀ a₀ b₀ c₀ d₀ hR₀ hab₀ hbc₀ hcd₀ μ W hW (φ n))
        atTop (𝓝 Q) ∧
      ∃ P : ProbabilityMeasure C(X, ℝ), (P.map physicalRestrictions).toMeasure = Q.toMeasure := by
  -- Extract one subsequence of the actual joint laws of the original samples.
  obtain ⟨Q, φ, hφ, hlim⟩ := brownianJointLaw_subseq R₀ a₀ b₀ c₀ d₀
    hR₀ hab₀ hbc₀ hcd₀ μ W hW hind
  refine ⟨Q, φ, hφ, hlim, ?_⟩
  -- The same limit is compatible almost surely and therefore glues globally.
  apply exists_globalLaw_of_compatible Q
  exact brownianJointLaw_limit_compatible_measure R₀ a₀ b₀ c₀ d₀
    hR₀ hab₀ hbc₀ hcd₀ μ W hW hind Q φ hφ hlim

end PathLaws.DL
