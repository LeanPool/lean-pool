/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.BrownianBridgeGibbs.Exterior

/-! The observables of Aggarwal–Huang, Definition 2.2. The Lean implementation is
native and does not copy the upstream implementation. Row zero is physical row one. -/

@[expose] public section

open MeasureTheory

namespace PathLaws.BrownianBridgeGibbs

/-- A sequence of continuous real-valued paths on the real line. -/
abbrev LineEnsemble := ℕ → C(ℝ, ℝ)

/-- The exterior evaluation coordinates in Aggarwal–Huang, Definition 2.2. -/
def ExteriorIndex (k m : ℕ) (a b : ℝ) :=
  {p : ℕ × ℝ // ¬ (p.1 ∈ Set.Icc k (k + m) ∧ p.2 ∈ Set.Ioo a b)}

/-- The exterior σ-field in Aggarwal–Huang, Definition 2.2. -/
@[instance_reducible] def lineEnsembleExterior (k m : ℕ) (a b : ℝ) : MeasurableSpace LineEnsemble :=
  ⨆ (i : ℕ) (t : ℝ) (_ : ¬ (i ∈ Set.Icc k (k + m) ∧ t ∈ Set.Ioo a b)),
    MeasurableSpace.comap (fun L : LineEnsemble => L i t) inferInstance

/-- All exterior evaluations, as in Aggarwal–Huang, Definition 2.2. -/
def exteriorObservation (k m : ℕ) (a b : ℝ) (L : LineEnsemble) :
    ExteriorIndex k m a b → ℝ := fun p => L p.val.1 p.val.2

/-- The exterior field is the field induced by the full exterior observation
of Aggarwal–Huang, Definition 2.2. -/
theorem lineEnsembleExterior_eq_comap (k m : ℕ) (a b : ℝ) :
    lineEnsembleExterior k m a b =
      MeasurableSpace.comap (exteriorObservation k m a b) inferInstance := by
  -- Each generator is a coordinate, and every coordinate is a generator.
  apply le_antisymm
  · unfold lineEnsembleExterior
    refine iSup_le fun i => iSup_le fun t => iSup_le fun h => ?_
    have hc : Measurable (fun f : ExteriorIndex k m a b → ℝ => f ⟨(i, t), h⟩) :=
      measurable_pi_apply _
    change MeasurableSpace.comap ((fun f : ExteriorIndex k m a b → ℝ =>
      f ⟨(i, t), h⟩) ∘ exteriorObservation k m a b) inferInstance ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono hc.comap_le
  · let _ := lineEnsembleExterior k m a b
    apply Measurable.comap_le
    apply measurable_pi_iff.mpr
    rintro ⟨⟨i, t⟩, h⟩
    exact measurable_iff_comap_le.mpr (le_iSup_of_le i (le_iSup_of_le t (le_iSup_of_le h le_rfl)))

/-- Every exterior evaluation is measurable for the field of Definition 2.2. -/
theorem measurable_exterior_eval (k m : ℕ) (a b : ℝ) (i : ℕ) (t : ℝ)
    (h : ¬ (i ∈ Set.Icc k (k + m) ∧ t ∈ Set.Ioo a b)) :
    Measurable[lineEnsembleExterior k m a b, inferInstance] (fun L : LineEnsemble => L i t) := by
  -- The evaluation is one of the generating coordinates.
  exact measurable_iff_comap_le.mpr (le_iSup_of_le i (le_iSup_of_le t (le_iSup_of_le h le_rfl)))

/-- The entrance vector of Definition 2.2 is exterior measurable. -/
theorem measurable_entrance (k m : ℕ) (a b : ℝ) :
    Measurable[lineEnsembleExterior k m a b, inferInstance]
      (fun L : LineEnsemble => fun i : Fin (m + 1) => L (k + i.val) a) := by
  -- The left endpoint is outside the open interval.
  let _ := lineEnsembleExterior k m a b
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_exterior_eval
  simp only [Set.mem_Ioo, lt_self_iff_false, false_and, and_false, not_false_eq_true]

/-- The exit vector of Definition 2.2 is exterior measurable. -/
theorem measurable_exit (k m : ℕ) (a b : ℝ) :
    Measurable[lineEnsembleExterior k m a b, inferInstance]
      (fun L : LineEnsemble => fun i : Fin (m + 1) => L (k + i.val) b) := by
  -- The right endpoint is outside the open interval.
  let _ := lineEnsembleExterior k m a b
  apply measurable_pi_iff.mpr
  intro i
  apply measurable_exterior_eval
  simp only [Set.mem_Ioo, lt_self_iff_false, and_false, not_false_eq_true]

/-- The restriction of the selected curves to the physical interval in Definition 2.2. -/
def interiorRestriction (k m : ℕ) (a b : ℝ) (L : LineEnsemble) :
    Fin (m + 1) → C(Set.Icc a b, ℝ) :=
  fun i => (L (k + i.val)).restrict (Set.Icc a b)

/-- The physical-interval block of Definition 2.2 is measurable. -/
theorem measurable_interiorRestriction (k m : ℕ) (a b : ℝ) :
    Measurable (interiorRestriction k m a b) := by
  -- Evaluation on the compact interval reduces to whole-line evaluation.
  apply measurable_pi_iff.mpr
  intro i
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact (ContinuousMap.measurable_eval t.val).comp (measurable_pi_apply (k + i.val))

/-- Any whole curve outside the selected rows is measurable from the exterior
field of Aggarwal–Huang, Definition 2.2. -/
theorem measurable_exterior_curve (k m : ℕ) (a b : ℝ) (i : ℕ)
    (hi : i ∉ Set.Icc k (k + m)) :
    Measurable[lineEnsembleExterior k m a b, inferInstance] (fun L : LineEnsemble => L i) := by
  -- All evaluations of an unselected row belong to the exterior.
  let _ := lineEnsembleExterior k m a b
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  exact measurable_exterior_eval k m a b i t (fun h => hi h.1)

/-- The lower neighboring curve in Definition 2.2 is exterior measurable. -/
theorem measurable_lower_neighbor (k m : ℕ) (a b : ℝ) :
    Measurable[lineEnsembleExterior k m a b, inferInstance]
      (fun L : LineEnsemble => (L (k + m + 1)).restrict (Set.Icc a b)) := by
  -- The lower neighbor is outside the selected row block.
  let _ := lineEnsembleExterior k m a b
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_exterior_eval
  simp only [Set.mem_Icc]
  omega

/-- If it exists, the upper neighboring curve in Definition 2.2 is exterior measurable. -/
theorem measurable_upper_neighbor (k m : ℕ) (a b : ℝ) (hk : 0 < k) :
    Measurable[lineEnsembleExterior k m a b, inferInstance]
      (fun L : LineEnsemble => (L (k - 1)).restrict (Set.Icc a b)) := by
  -- A positive first row has an upper neighbor outside the block.
  let _ := lineEnsembleExterior k m a b
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  apply measurable_exterior_eval
  simp only [Set.mem_Icc]
  omega

end PathLaws.BrownianBridgeGibbs
