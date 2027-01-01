/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.WholeLineProducts
public import LeanPool.KPZDirectedLandscape.PathLaws.Convergence.CountableBoxJointTightness
public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.LineEnsembleExterior

/-! # Airy line path limit assembly -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace PathLaws.DL

open PathLaws.BrownianBridgeGibbs PathLaws.WholeLine

/-- Joint evaluation of a finite family of row-time pairs (Corwin–Hammond,
Proposition 3.6). -/
def lineFiniteEval (A : Finset (ℕ × ℝ)) (L : LineEnsemble) : A → ℝ :=
  fun a => L a.val.1 a.val.2

/-- Finite row-time evaluations determine a line ensemble law, using
`PathLaws.eq_of_finset_eval_map_eq_on_dense` and projective uniqueness. -/
theorem lineEnsemble_law_ext (P Q : ProbabilityMeasure LineEnsemble)
    (h : ∀ A : Finset (ℕ × ℝ), P.map (lineFiniteEval A) = Q.map (lineFiniteEval A)) :
    P = Q := by
  classical
  apply ProbabilityMeasure.toMeasure_injective
  -- Identify the joint path law on each finite family of rows.
  let R : (F : Finset ℕ) → Measure (F → C(ℝ, ℝ)) :=
    fun F => P.toMeasure.map (fun L i => L i.val)
  have heq (F : Finset ℕ) : P.toMeasure.map (fun L (i : F) => L i.val) =
      Q.toMeasure.map (fun L (i : F) => L i.val) := by
    let b : (F → C(ℝ, ℝ)) → C(ℝ, F → ℝ) := bundleProfiles
    have hb : Continuous b := continuous_bundleProfiles_provider
    have hpaths : (P.toMeasure.map (fun L (i : F) => L i.val)).map b =
        (Q.toMeasure.map (fun L (i : F) => L i.val)).map b := by
      -- Bundle the selected rows and compare their finite spatial evaluations.
      apply PathLaws.eq_of_finset_eval_map_eq_on_dense _ _ univ dense_univ
      intro T
      -- Reindex the rectangular row-time family into the prescribed joint law.
      let A : Finset (ℕ × ℝ) := F.product (T.image (fun t => t.val))
      let r : (A → ℝ) → (T → F → ℝ) := fun v t i =>
        v ⟨(i.val, t.val.val), Finset.mem_product.mpr ⟨i.property,
          Finset.mem_image.mpr ⟨t, t.property, rfl⟩⟩⟩
      have hr : Measurable r := .of_eval fun t => .of_eval fun i => measurable_pi_apply _
      have ha : Measurable (lineFiniteEval A) :=
        .of_eval fun a => (ContinuousMap.measurable_eval _).comp (measurable_pi_apply _)
      have hh := congrArg (fun M : ProbabilityMeasure (A → ℝ) => M.toMeasure.map r) (h A)
      simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map hr ha] at hh
      have ht : Measurable (fun f : C(ℝ, F → ℝ) => fun t : T => f t.val.val) :=
        .of_eval fun t => ContinuousMap.measurable_eval _
      have hf : Measurable (fun L : LineEnsemble => fun i : F => L i.val) :=
        .of_eval fun i => measurable_pi_apply i.val
      rw [Measure.map_map ht hb.measurable, Measure.map_map (ht.comp hb.measurable) hf,
        Measure.map_map ht hb.measurable, Measure.map_map (ht.comp hb.measurable) hf]
      change P.toMeasure.map (fun (L : LineEnsemble) (t : T) (i : F) => L i.val t.val.val) =
        Q.toMeasure.map (fun (L : LineEnsemble) (t : T) (i : F) => L i.val t.val.val)
      exact hh
    -- Unbundling recovers the finite joint path laws.
    have hu : Measurable (unbundleProfiles (ι := F))
      := continuous_unbundleProfiles_provider.measurable
    have hh := congrArg (fun μ => μ.map (unbundleProfiles (ι := F))) hpaths
    rw [Measure.map_map hu hb.measurable, Measure.map_map hu hb.measurable] at hh
    have hid : unbundleProfiles ∘ b = (id : (F → C(ℝ, ℝ)) → (F → C(ℝ, ℝ))) := by
      funext x
      exact (ContinuousMap.piEquiv ℝ (fun _ : F => ℝ)).symm_apply_apply x
    rw [hid, Measure.map_id, Measure.map_id] at hh
    exact hh
  -- Projective uniqueness retains all row dependencies and the empty marginal.
  have hp : IsProjectiveLimit P.toMeasure R := by
    intro F
    rfl
  have hq : IsProjectiveLimit Q.toMeasure R := by
    intro F
    exact (heq F).symm
  exact hp.unique hq

/-- Compact-window tightness and convergence of all joint row-time evaluations
give a unique ensemble law and weak convergence, as in the compactness
conclusion following Corwin–Hammond Proposition 3.6. -/
theorem lineEnsemble_weak_limit
    (Q : ℕ → ProbabilityMeasure LineEnsemble)
    (ν : (A : Finset (ℕ × ℝ)) → ProbabilityMeasure (A → ℝ))
    (htight : ∀ (i m : ℕ), IsTightMeasureSet
      (range (fun n => (((Q n).map (fun L => L i)).map
        (restrictToWindow m)).toMeasure)))
    (hfdd : ∀ A, Tendsto (fun n => (Q n).map (lineFiniteEval A)) atTop (𝓝 (ν A))) :
    ∃! P : ProbabilityMeasure LineEnsemble,
      (∀ A, P.map (lineFiniteEval A) = ν A) ∧ Tendsto Q atTop (𝓝 P) := by
  classical
  -- The compact exhaustion turns each row's window bounds into path tightness.
  have hrow (i : ℕ) : IsTightMeasureSet
      (range (fun n => ((Q n).map (fun L => L i)).toMeasure)) := by
    have ht := (isTightMeasureSet_iff_window_restrictions_provider
      (range (fun n => (Q n).map (fun L => L i)))).mpr (by
        intro m
        simpa only [← Set.range_comp, Function.comp_def] using htight i m)
    simpa only [← Set.range_comp, Function.comp_def] using ht
  -- Countable marginal tightness supplies a subsequential ensemble limit.
  obtain ⟨P, φ, hφ, hP⟩ :=
    exists_subseq_tendsto_of_countable_marginals (fun _ : ℕ => C(ℝ, ℝ)) Q hrow
  have heval (A : Finset (ℕ × ℝ)) : Continuous (lineFiniteEval A) :=
    continuous_pi fun a => (continuous_eval_const a.val.2).comp (continuous_apply a.val.1)
  have hlimit : ∀ A, P.map (lineFiniteEval A) = ν A := by
    intro A
    -- Continuous evaluations carry the same subsequence to both limits.
    have h₁ := (ProbabilityMeasure.continuous_map (heval A)).continuousAt.tendsto.comp hP
    have h₂ := (hfdd A).comp hφ.tendsto_atTop
    exact tendsto_nhds_unique h₁ h₂
  refine ⟨P, ⟨hlimit, ?_⟩, ?_⟩
  · -- Tightness makes the closure compact; every cluster point has these evaluations.
    have ht := isTightMeasureSet_countable_pi_of_marginals (fun _ : ℕ => C(ℝ, ℝ))
      (range Q) (by
        intro i
        simpa only [← Set.range_comp, Function.comp_def] using hrow i)
    have hc : IsCompact (closure (range Q)) :=
      isCompact_closure_of_isTightMeasureSet (by
        simpa only [Set.image, Set.range, mem_ofPred_eq, exists_exists_eq_and] using ht)
    apply hc.tendsto_nhds_of_unique_mapClusterPt
      (Eventually.of_forall fun n => subset_closure (mem_range_self n))
    intro R _ hR
    apply lineEnsemble_law_ext R P
    intro A
    have hmap := hR.map (ProbabilityMeasure.continuous_map (heval A)).continuousAt
      (tendsto_map'_iff.mpr (hfdd A))
    exact (eq_of_nhds_neBot hmap).trans (hlimit A).symm
  · intro R hR
    apply lineEnsemble_law_ext R P
    intro A
    exact (hR.1 A).trans (hlimit A).symm

end PathLaws.DL
