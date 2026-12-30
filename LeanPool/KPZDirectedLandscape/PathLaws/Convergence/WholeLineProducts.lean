/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Metrizable.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.FiniteMeasurePi
public import LeanPool.KPZDirectedLandscape.PathLaws.Measure.FiniteEvaluationExt
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.WholeLineProducts.RestrictToWindow
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.WholeLineProducts.ProfileCoordinate
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.WholeLineProducts.BundleProfiles
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.WholeLineProducts.UnbundleProfiles
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.WholeLineProducts.FiniteSpatialEval
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.KH.WholeLineProducts.FiniteProductLaw

/-! # Whole line products -/

@[expose] public section

/-!
# Whole-line continuous path laws and finite products

General compact-exhaustion and finite-product adapters for H,
arXiv:2309.17276v3, `lem:mubetaweak` and `prop:KPZH_cons`.
Providers for the panel-approved whole-line statements.
No source correction is needed for these standard mathematical statements.
KH-E19 concerns the paper-specific eventual temperature/drift domain and
dominated convergence, which are outside this generic file.

The existing real compact-interval providers are
`isTightMeasureSet_continuousMap_Icc_iff_provider` and
`tendsto_of_isTightMeasureSet_of_tendsto_finset_marginals_provider`.
They supply interval inputs; they are not restated or redefined here.
For whole-line uniqueness reuse
`PathLaws.eq_of_finset_eval_map_eq_on_dense`.

Consumption: in H `lem:mubetaweak` the Brownian coordinate laws give
compact-interval tightness, and coupled integral convergence gives joint
finite spatial evaluation convergence. No coordinate independence is
assumed for the output laws. Exhaustion and finite marginal tightness then
give convergence on `C(ℝ,ℝᵏ)`. H `prop:KPZH_cons` uses this convergence to
identify real-drift projections of the rational extension. In
`eqn:KPZHdef`, locally uniform sample limits supply the limiting laws.
For `thm:dist_invar` (i–iii), finite profile tuples and vector-valued
spatial paths have the same topology and measurable structure; càdlàg law
uniqueness is supplied by the companion Cadlag draft.
There are no unresolved statement choices here.
-/

namespace PathLaws.WholeLine

open Filter MeasureTheory Set
open scoped Topology

/-- Window restriction is continuous in the compact-open topologies used
in H `lem:mubetaweak`. -/
theorem continuous_restrictToWindow_provider {E : Type*} [TopologicalSpace E] (m : ℕ) :
    Continuous (restrictToWindow (E := E) m) := by
  -- Precomposition with the inclusion preserves the compact-open topology.
  exact ContinuousMap.continuous_precomp ⟨Subtype.val, continuous_subtypeVal⟩

/-- Tuples of continuous profiles and vector-valued continuous paths have
the same compact-open topology (H `lem:mubetaweak`). -/
theorem continuous_bundleProfiles_provider {ι : Type*} :
    Continuous (bundleProfiles (ι := ι)) := by
  -- Joint evaluation is continuous in each profile coordinate.
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact continuous_pi fun i =>
    continuous_eval.comp ((continuous_apply i).comp continuous_fst |>.prodMk continuous_snd)

/-- The inverse tuple identification is continuous, for the law spaces in
H `lem:mubetaweak` and `prop:KPZH_cons`. -/
theorem continuous_unbundleProfiles_provider {ι : Type*} :
    Continuous (unbundleProfiles (ι := ι)) := by
  -- Each component is postcomposition with a coordinate evaluation.
  exact continuous_pi fun i => ContinuousMap.continuous_postcomp (ContinuousMap.eval i)

/-- Compact window constraints give a compact family of whole-line paths.
This is the compact exhaustion step in H `lem:mubetaweak`. -/
theorem isCompact_window_constraints
    (K : ∀ m : ℕ, Set C(Icc (-(m : ℝ)) (m : ℝ), ℝ))
    (hK : ∀ m, IsCompact (K m)) :
    IsCompact {f : C(ℝ, ℝ) | ∀ m, restrictToWindow m f ∈ K m} := by
  classical
  apply isCompact_iff_ultrafilter_le_nhds'.mpr
  intro u hu
  -- Each window has a limit along the same ultrafilter.
  have hw : ∀ m : ℕ, ∃ g ∈ K m,
      Tendsto (restrictToWindow m) (u : Filter C(ℝ, ℝ)) (𝓝 g) := by
    intro m
    apply (hK m).ultrafilter_le_nhds' (u.map (restrictToWindow m))
    exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset hu fun f hf => hf m)
  -- Every compact subset lies inside one exhaustion window, so the window
  -- limits also give a limit on each compact subset.
  have hc : ∀ A : Set ℝ, IsCompact A → ∃ g : C(A, ℝ),
      Tendsto (fun f : C(ℝ, ℝ) => f.restrict A) (u : Filter C(ℝ, ℝ)) (𝓝 g) := by
    intro A hA
    obtain ⟨M, _, hM⟩ := hA.isBounded.exists_pos_norm_le
    obtain ⟨m, hm⟩ := exists_nat_gt M
    have hsub : ∀ x ∈ A, x ∈ Icc (-(m : ℝ)) (m : ℝ) := by
      intro x hx
      have hb : |x| ≤ (m : ℝ) := (hM x hx).trans hm.le
      exact abs_le.mp hb
    let j : C(A, Icc (-(m : ℝ)) (m : ℝ)) :=
      ⟨fun x => ⟨x.val, hsub x.val x.property⟩, continuous_subtypeVal.subtype_mk _⟩
    obtain ⟨g, _, hg⟩ := hw m
    exact ⟨g.comp j, (ContinuousMap.continuous_precomp j).continuousAt.tendsto.comp hg⟩
  obtain ⟨f, hf⟩ :=
    (ContinuousMap.exists_tendsto_compactOpen_iff_forall (fun f : C(ℝ, ℝ) => f)).mpr hc
  refine ⟨f, ?_, hf⟩
  intro m
  -- Closedness of each compact constraint keeps the limit in the family.
  apply (hK m).isClosed.mem_of_tendsto
    ((continuous_restrictToWindow_provider m).continuousAt.tendsto.comp hf)
  exact Filter.Eventually.filter_mono (show (u : Filter C(ℝ, ℝ)) ≤
    𝓟 {f : C(ℝ, ℝ) | ∀ m, restrictToWindow m f ∈ K m} from
      le_principal_iff.mpr hu) (Filter.eventually_principal.mpr fun f hf => hf m)

/-- Real whole-line path laws are tight exactly when all their compact
window restrictions are tight, as used in H `lem:mubetaweak`. -/
theorem isTightMeasureSet_iff_window_restrictions_provider
    (S : Set (ProbabilityMeasure C(ℝ, ℝ))) :
    IsTightMeasureSet ((fun P : ProbabilityMeasure C(ℝ, ℝ) => P.toMeasure) '' S) ↔
      ∀ m : ℕ, IsTightMeasureSet
        ((fun P : ProbabilityMeasure C(ℝ, ℝ) =>
          (P.map (restrictToWindow m)).toMeasure) '' S) := by
  constructor
  · intro h m
    -- Continuous restriction sends compact sets to compact sets.
    convert h.map (continuous_restrictToWindow_provider m) using 1
    simp only [Set.image_image, ProbabilityMeasure.toMeasure_map]
  · intro h
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε hε
    -- Spend a summable error budget across the exhaustion windows.
    obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ℕ
    have hex : ∀ m : ℕ, ∃ K : Set C(Icc (-(m : ℝ)) (m : ℝ), ℝ),
        IsCompact K ∧ ∀ P ∈ S, ((P.map (restrictToWindow m)).toMeasure) Kᶜ ≤ δ m := by
      intro m
      obtain ⟨K, hK, hb⟩ :=
        isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h m) (δ m) (hδ m)
      exact ⟨K, hK, fun P hP => hb _ ⟨P, hP, rfl⟩⟩
    choose K hK hb using hex
    refine ⟨{f | ∀ m, restrictToWindow m f ∈ K m}, isCompact_window_constraints K hK, ?_⟩
    rintro μ ⟨P, hP, rfl⟩
    -- Leaving the compact intersection means leaving at least one window constraint.
    have hcover : {f : C(ℝ, ℝ) | ∀ m, restrictToWindow m f ∈ K m}ᶜ =
        ⋃ m : ℕ, restrictToWindow m ⁻¹' (K m)ᶜ := by
      ext f
      simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage]
    rw [hcover]
    calc
      P.toMeasure (⋃ m : ℕ, restrictToWindow m ⁻¹' (K m)ᶜ) ≤
          ∑' m : ℕ, P.toMeasure (restrictToWindow m ⁻¹' (K m)ᶜ) := measure_iUnion_le _
      _ ≤ ∑' m : ℕ, δ m := tsum_le_tsum fun m => by
        rw [← Measure.map_apply (continuous_restrictToWindow_provider m).measurable
          (hK m).measurableSet.compl]
        exact hb m P hP
      _ ≤ ε := hsum.le

/-- Tight coordinate marginals make a finite tuple of whole-line paths
tight, even when the coordinates are dependent (H `lem:mubetaweak`). -/
theorem isTightMeasureSet_finite_profiles_of_marginals_provider
    {ι : Type*} [Countable ι] (S : Set (ProbabilityMeasure (ι → C(ℝ, ℝ))))
    (h : ∀ i : ι, IsTightMeasureSet
      ((fun P : ProbabilityMeasure (ι → C(ℝ, ℝ)) =>
        (P.map (fun f => f i)).toMeasure) '' S)) :
    IsTightMeasureSet
      ((fun P : ProbabilityMeasure (ι → C(ℝ, ℝ)) => P.toMeasure) '' S) := by
  classical
  apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
  intro ε hε
  -- Allocate a summable error budget to the finitely many coordinates.
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  have hex : ∀ i : ι, ∃ K : Set C(ℝ, ℝ), IsCompact K ∧
      ∀ P ∈ S, ((P.map (fun f => f i)).toMeasure) Kᶜ ≤ δ i := by
    intro i
    obtain ⟨K, hK, hbound⟩ :=
      isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp (h i) (δ i) (hδ i)
    exact ⟨K, hK, fun P hP => hbound _ ⟨P, hP, rfl⟩⟩
  choose K hK hbound using hex
  -- The product compact set controls the joint law without independence.
  refine ⟨{f | ∀ i, f i ∈ K i}, isCompact_pi_infinite hK, ?_⟩
  rintro μ ⟨P, hP, rfl⟩
  have hcover : {f : ι → C(ℝ, ℝ) | ∀ i, f i ∈ K i}ᶜ =
      ⋃ i : ι, (fun f : ι → C(ℝ, ℝ) => f i) ⁻¹' (K i)ᶜ := by
    ext f
    simp only [mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_preimage]
  rw [hcover]
  calc
    P.toMeasure (⋃ i : ι, (fun f : ι → C(ℝ, ℝ) => f i) ⁻¹' (K i)ᶜ) ≤
        ∑' i : ι, P.toMeasure ((fun f : ι → C(ℝ, ℝ) => f i) ⁻¹' (K i)ᶜ) :=
      measure_iUnion_le _
    _ ≤ ∑' i : ι, δ i := tsum_le_tsum fun i => by
      rw [← Measure.map_apply (measurable_pi_apply i) (hK i).measurableSet.compl]
      exact hbound i P hP
    _ ≤ ε := hsum.le

/-- Tight whole-line laws are identified by their finite spatial evaluations.
This is the Prokhorov and uniqueness step in H `lem:mubetaweak`. -/
theorem tendsto_of_isTight_of_fdd
    {E : Type*} [MetricSpace E] [TopologicalSpace.SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (Q : ℕ → ProbabilityMeasure C(ℝ, E)) (P : ProbabilityMeasure C(ℝ, E))
    (ht : IsTightMeasureSet (range (fun n => (Q n).toMeasure)))
    (hf : ∀ A : Finset ℝ,
      Tendsto (fun n => (Q n).map (finiteSpatialEval A)) atTop
        (𝓝 (P.map (finiteSpatialEval A)))) : Tendsto Q atTop (𝓝 P) := by
  classical
  -- Prokhorov supplies compactness of the closure of the sequence laws.
  have hc : IsCompact (closure (range Q)) :=
    isCompact_closure_of_isTightMeasureSet (by
      simpa only [Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht)
  apply hc.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro R _ hR
  -- Every cluster law has the prescribed finite-dimensional distributions.
  have hm (A : Finset ℝ) : R.map (finiteSpatialEval A) = P.map (finiteSpatialEval A) := by
    have he : Continuous (finiteSpatialEval (E := E) A) :=
      continuous_pi fun u => continuous_eval_const (u : ℝ)
    have hp := hR.map (ProbabilityMeasure.continuous_map he).continuousAt
      (tendsto_map'_iff.mpr (hf A))
    exact eq_of_nhds_neBot hp
  -- Finite evaluation uniqueness determines the whole continuous-path law.
  apply Subtype.ext
  apply PathLaws.eq_of_finset_eval_map_eq_on_dense R.toMeasure P.toMeasure univ dense_univ
  intro F
  let A : Finset ℝ := F.image (fun u => u.val)
  let r : (A → E) → (F → E) := fun w u =>
    w ⟨u.val.val, Finset.mem_image.mpr ⟨u.val, u.property, rfl⟩⟩
  have hr : Measurable r := .of_eval fun _ => measurable_pi_apply _
  have he : Measurable (finiteSpatialEval (E := E) A) :=
    .of_eval fun u => ContinuousMap.measurable_eval (u : ℝ)
  have hh := congrArg (fun M : ProbabilityMeasure (A → E) => M.toMeasure.map r) (hm A)
  simpa only [ProbabilityMeasure.toMeasure_map, Measure.map_map hr he,
    Function.comp_def, r, finiteSpatialEval] using hh

/-- Compact-window tightness and finite spatial evaluation convergence
give whole-line real-path convergence (H `lem:mubetaweak`). -/
theorem tendsto_of_tight_window_restrictions_of_fdd_provider
    (Q : ℕ → ProbabilityMeasure C(ℝ, ℝ)) (P : ProbabilityMeasure C(ℝ, ℝ))
    (htight : ∀ m : ℕ, IsTightMeasureSet
      (range (fun n => ((Q n).map (restrictToWindow m)).toMeasure)))
    (hfdd : ∀ A : Finset ℝ,
      Tendsto (fun n => (Q n).map (finiteSpatialEval A)) atTop
        (𝓝 (P.map (finiteSpatialEval A)))) : Tendsto Q atTop (𝓝 P) := by
  -- Exhaustion upgrades the tight window laws to tight whole-line laws.
  have ht := (isTightMeasureSet_iff_window_restrictions_provider (range Q)).mpr (by
    intro m
    simpa only [← Set.range_comp, Function.comp_def] using htight m)
  apply tendsto_of_isTight_of_fdd Q P _ hfdd
  simpa only [← Set.range_comp, Function.comp_def] using ht

/-- Weak convergence on every exhaustion window gives weak convergence
on the whole line (H `lem:mubetaweak`). The compact-interval weak
identification provider can be used to establish each premise. -/
theorem tendsto_of_window_restrictions_provider
    (Q : ℕ → ProbabilityMeasure C(ℝ, ℝ)) (P : ProbabilityMeasure C(ℝ, ℝ))
    (h : ∀ m : ℕ, Tendsto (fun n => (Q n).map (restrictToWindow m)) atTop
      (𝓝 (P.map (restrictToWindow m)))) : Tendsto Q atTop (𝓝 P) := by
  classical
  apply tendsto_of_tight_window_restrictions_of_fdd_provider Q P
  · intro m
    -- A convergent sequence of window laws has compact closure and is tight.
    have hc : IsCompact (closure (range (fun n => (Q n).map (restrictToWindow m)))) :=
      (h m).isCompact_insert_range.of_isClosed_subset isClosed_closure
        (closure_minimal (subset_insert _ _) (h m).isCompact_insert_range.isClosed)
    have ht := isTightMeasureSet_of_isCompact_closure hc
    simpa only [Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht
  · intro A
    -- A finite spatial test fits inside a single exhaustion window.
    obtain ⟨M, _, hM⟩ := A.finite_toSet.isCompact.isBounded.exists_pos_norm_le
    obtain ⟨m, hm⟩ := exists_nat_gt M
    have hsub : ∀ x ∈ A, x ∈ Icc (-(m : ℝ)) (m : ℝ) := by
      intro x hx
      exact abs_le.mp ((hM x hx).trans hm.le)
    let e : C(Icc (-(m : ℝ)) (m : ℝ), ℝ) → (A → ℝ) :=
      fun f x => f ⟨x.val, hsub x.val x.property⟩
    have he : Continuous e := continuous_pi fun x => continuous_eval_const _
    have hmap (R : ProbabilityMeasure C(ℝ, ℝ)) :
        (R.map (restrictToWindow m)).map e = R.map (finiteSpatialEval A) := by
      apply ProbabilityMeasure.toMeasure_injective
      simp only [ProbabilityMeasure.toMeasure_map,
        Measure.map_map he.measurable (continuous_restrictToWindow_provider m).measurable]
      rfl
    have ht := (ProbabilityMeasure.continuous_map he).continuousAt.tendsto.comp (h m)
    simpa only [Function.comp_def, hmap] using ht

/-- Compact-window tightness of every scalar coordinate gives tightness
of a finite vector of whole-line paths (H `lem:mubetaweak`). -/
theorem isTightMeasureSet_vector_paths_of_tight_window_marginals_provider
    {ι : Type*} [Finite ι] (S : Set (ProbabilityMeasure C(ℝ, ι → ℝ)))
    (h : ∀ (i : ι) (m : ℕ), IsTightMeasureSet
      ((fun P : ProbabilityMeasure C(ℝ, ι → ℝ) =>
        (P.map (fun f => restrictToWindow m (profileCoordinate i f))).toMeasure) '' S)) :
    IsTightMeasureSet
      ((fun P : ProbabilityMeasure C(ℝ, ι → ℝ) => P.toMeasure) '' S) := by
  have hp (i : ι) : Continuous (profileCoordinate i) :=
    ContinuousMap.continuous_postcomp (ContinuousMap.eval i)
  -- Exhaustion first gives tightness of each scalar whole-line profile law.
  have hcoord (i : ι) : IsTightMeasureSet
      ((fun P : ProbabilityMeasure C(ℝ, ι → ℝ) =>
        (P.map (profileCoordinate i)).toMeasure) '' S) := by
    have ht := (isTightMeasureSet_iff_window_restrictions_provider
      ((fun P : ProbabilityMeasure C(ℝ, ι → ℝ) => P.map (profileCoordinate i)) '' S)).mpr
    simp only [Set.image_image] at ht
    apply ht
    intro m
    have hcomp (P : ProbabilityMeasure C(ℝ, ι → ℝ)) :
        ((P.map (profileCoordinate i)).map (restrictToWindow m)).toMeasure =
          (P.map (fun f => restrictToWindow m (profileCoordinate i f))).toMeasure := by
      simp only [ProbabilityMeasure.toMeasure_map,
        Measure.map_map (continuous_restrictToWindow_provider m).measurable (hp i).measurable,
        Function.comp_def]
    simpa only [Set.image_image, Function.comp_def, hcomp] using h i m
  -- Pass to tuples, where finite marginal tightness applies without independence.
  let U : ProbabilityMeasure C(ℝ, ι → ℝ) → ProbabilityMeasure (ι → C(ℝ, ℝ)) :=
    fun P => P.map unbundleProfiles
  have htuple : IsTightMeasureSet
      ((fun P : ProbabilityMeasure (ι → C(ℝ, ℝ)) => P.toMeasure) '' (U '' S)) := by
    apply isTightMeasureSet_finite_profiles_of_marginals_provider
    intro i
    have hcomp (P : ProbabilityMeasure C(ℝ, ι → ℝ)) :
        ((U P).map (fun f => f i)).toMeasure = (P.map (profileCoordinate i)).toMeasure := by
      change ((P.map unbundleProfiles).map (fun f => f i)).toMeasure = _
      simp only [ProbabilityMeasure.toMeasure_map,
        Measure.map_map (measurable_pi_apply i) continuous_unbundleProfiles_provider.measurable]
      rfl
    simpa only [Set.image_image, Function.comp_def, hcomp] using hcoord i
  -- Bundling the tight tuple laws recovers the original vector laws.
  have ht := htuple.map continuous_bundleProfiles_provider
  have hcomp (P : ProbabilityMeasure C(ℝ, ι → ℝ)) :
      (U P).toMeasure.map bundleProfiles = P.toMeasure := by
    change (P.map unbundleProfiles).toMeasure.map bundleProfiles = _
    rw [ProbabilityMeasure.toMeasure_map,
      Measure.map_map continuous_bundleProfiles_provider.measurable
        continuous_unbundleProfiles_provider.measurable]
    have hid : bundleProfiles ∘ unbundleProfiles = (id : C(ℝ, ι → ℝ) → C(ℝ, ι → ℝ)) := by
      funext f
      exact (ContinuousMap.piEquiv ℝ (fun _ : ι => ℝ)).apply_symm_apply f
    rw [hid, Measure.map_id]
  simpa only [Set.image_image, Function.comp_def, hcomp] using ht

/-- Tight compact-window scalar marginals and joint finite spatial
evaluations identify a vector-valued whole-line path limit. This is the
general concluding step of H `lem:mubetaweak`, consumed again when real
drift laws are identified in `prop:KPZH_cons`. -/
theorem tendsto_vector_paths_of_tight_window_marginals_of_fdd_provider
    {ι : Type*} [Finite ι] (Q : ℕ → ProbabilityMeasure C(ℝ, ι → ℝ))
    (P : ProbabilityMeasure C(ℝ, ι → ℝ))
    (htight : ∀ (i : ι) (m : ℕ), IsTightMeasureSet
      (range (fun n => ((Q n).map
        (fun f => restrictToWindow m (profileCoordinate i f))).toMeasure)))
    (hfdd : ∀ A : Finset ℝ,
      Tendsto (fun n => (Q n).map (finiteSpatialEval A)) atTop
        (𝓝 (P.map (finiteSpatialEval A)))) : Tendsto Q atTop (𝓝 P) := by
  let : Fintype ι := Fintype.ofFinite ι
  -- The scalar window bounds imply joint tightness; finite evaluations
  -- identify every cluster law by the continuous-path uniqueness theorem.
  have ht := isTightMeasureSet_vector_paths_of_tight_window_marginals_provider (range Q) (by
    intro i m
    simpa only [← Set.range_comp, Function.comp_def] using htight i m)
  apply tendsto_of_isTight_of_fdd Q P _ hfdd
  simpa only [← Set.range_comp, Function.comp_def] using ht

/-- Finite independent products preserve whole-line weak convergence.
This standard product-law companion to H `lem:mubetaweak` is separate
from the adapter for its dependent output coordinates. -/
theorem tendsto_finiteProductLaw_provider {ι : Type*} [Fintype ι]
    (Q : ℕ → ι → ProbabilityMeasure C(ℝ, ℝ)) (P : ι → ProbabilityMeasure C(ℝ, ℝ))
    (h : ∀ i : ι, Tendsto (fun n => Q n i) atTop (𝓝 (P i))) :
    Tendsto (fun n => finiteProductLaw (Q n)) atTop (𝓝 (finiteProductLaw P)) := by
  -- The finite product law depends continuously on its marginal laws.
  exact ProbabilityMeasure.continuous_pi.continuousAt.tendsto.comp (tendsto_pi_nhds.mpr h)

end PathLaws.WholeLine
