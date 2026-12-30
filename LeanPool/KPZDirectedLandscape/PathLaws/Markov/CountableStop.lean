/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianNaturalFiltration
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.Markov.BrownianIncrementPath
public import LeanPool.KPZDirectedLandscape.PathLaws.Markov.DeterministicStop
public import Mathlib.MeasureTheory.Measure.AEMeasurable

/-! # Countable stop -/

@[expose] public section

namespace PathLaws

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

/-- `lem:BBest`, strong Markov foundation: the restricted future identity holds at
every countable-range stopping time. -/
theorem map_brownianIncrementPath_restrict_of_countable_range :
    ∀ W : ProbabilityMeasure C(ℝ≥0, ℝ),
      IsBrownianReal (fun u w => w u) W.toMeasure →
      ∀ (τ : C(ℝ≥0, ℝ) → ℝ≥0)
        (hτ : IsStoppingTime brownianNaturalFiltration
          (fun w : C(ℝ≥0, ℝ) => (τ w : WithTop ℝ≥0))),
        (range τ).Countable →
        ∀ E : Set C(ℝ≥0, ℝ), MeasurableSet[hτ.measurableSpace] E →
          (W.toMeasure.restrict E).map (fun w => brownianIncrementPath (τ w) w) =
            (W.toMeasure E) • W.toMeasure := by
  intro W hW τ hτ hcount E hE
  classical
  let : Countable (range τ) := hcount.to_subtype
  let S : range τ → Set C(ℝ≥0, ℝ) := fun r => E ∩ {w | τ w = r.val}
  -- Each stopping atom, including the stopped event, belongs to the fixed-time past.
  have hcount_top : (range (fun w => (τ w : WithTop ℝ≥0))).Countable := by
    change (range ((fun r : ℝ≥0 => (r : WithTop ℝ≥0)) ∘ τ)).Countable
    rw [range_comp]
    exact hcount.image _
  have hS_past (r : range τ) : MeasurableSet[brownianNaturalFiltration r.val] (S r) := by
    have h_atom := hτ.measurableSet_eq_of_countable_range' hcount_top r.val
    have h_inter := (hτ.measurableSet_inter_eq_iff E r.val).mp (hE.inter h_atom)
    simpa only [WithTop.coe_inj] using h_inter
  have hS (r : range τ) : MeasurableSet (S r) :=
    brownianNaturalFiltration.le r.val _ (hS_past r)
  -- The countable, disjoint stopping atoms partition E and its restricted measure.
  have hdisjoint : Pairwise (fun r s => Disjoint (S r) (S s)) := by
    intro r s hrs
    exact (pairwiseDisjoint_fiber τ (range τ) r.property s.property
      (Subtype.coe_ne_coe.mpr hrs)).mono inter_subset_right inter_subset_right
  have hcover : (⋃ r, S r) = E := by
    change (⋃ r : range τ, E ∩ τ ⁻¹' {r.val}) = E
    rw [← inter_iUnion,
      ← biUnion_eq_iUnion (range τ) (fun r _ => τ ⁻¹' {r}),
      biUnion_range_preimage_singleton, inter_univ]
  have hsplit : W.toMeasure.restrict E =
      Measure.sum (fun r : range τ => W.toMeasure.restrict (S r)) := by
    rw [← hcover]
    exact Measure.restrict_iUnion hdisjoint hS
  -- On each atom the random future agrees with the corresponding fixed-time future.
  have hfixed_measurable (r : ℝ≥0) : Measurable (brownianIncrementPath r) := by
    apply ContinuousMap.measurable_iff_eval.mpr
    intro u
    exact (ContinuousMap.measurable_eval (r + u)).sub (ContinuousMap.measurable_eval r)
  have hfuture_eq (r : range τ) :
      (fun w => brownianIncrementPath (τ w) w) =ᵐ[W.toMeasure.restrict (S r)]
        brownianIncrementPath r.val := by
    apply ae_restrict_of_forall_mem (hS r)
    intro w hw
    exact congrArg (fun t => brownianIncrementPath t w) hw.2
  have hfuture_measurable : AEMeasurable (fun w => brownianIncrementPath (τ w) w)
      (Measure.sum (fun r : range τ => W.toMeasure.restrict (S r))) :=
    AEMeasurable.sum_measure fun r =>
      (hfixed_measurable r.val).aemeasurable.congr (hfuture_eq r).symm
  have hfuture_atom (r : range τ) :
      (W.toMeasure.restrict (S r)).map (fun w => brownianIncrementPath (τ w) w) =
        (W.toMeasure (S r)) • W.toMeasure := by
    rw [Measure.map_congr (hfuture_eq r)]
    exact PathLaws.map_brownianIncrementPath_restrict W hW r.val (S r) (hS_past r)
  -- Sum the fixed-time identities; the atom masses sum to the mass of E.
  have hmass : (∑' r : range τ, W.toMeasure (S r)) = W.toMeasure E := by
    have h := congrArg (fun μ : Measure C(ℝ≥0, ℝ) => μ univ) hsplit
    simpa only [Measure.restrict_apply MeasurableSet.univ, univ_inter,
      Measure.sum_apply _ MeasurableSet.univ] using h.symm
  rw [hsplit, Measure.map_sum hfuture_measurable]
  simp_rw [hfuture_atom]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA, smul_apply]
  change (∑' r : range τ, W.toMeasure (S r) * W.toMeasure A) =
    W.toMeasure E * W.toMeasure A
  rw [ENNReal.tsum_mul_right, hmass]

end PathLaws
