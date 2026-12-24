/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.AiryTopRowCDFCylinders
public import LeanPool.KPZDirectedLandscape.ErgodicTheory.GeneratingPiSystemMixing
public import LeanPool.KPZDirectedLandscape.ErgodicTheory.Endomorphism.StationaryCurveTwoSidedAverage

/-! # Airy top row cylinder mixing -/

@[expose] public section

open Set MeasureTheory Filter
open scoped Topology Function

namespace PathLaws

/-- Reindex `continuousCurveUpperCylinders` by increasing times in the Lean
derivation of the shift input cited at DOV P:uniq-sheet. With an empty time
list the event is `Set.univ`. -/
theorem upperCylinder_increasing_presentation {A : Set C(ℝ, ℝ)}
    (hA : A ∈ continuousCurveUpperCylinders) :
    ∃ (n : ℕ) (t a : Fin n → ℝ), StrictMono t ∧
      A = {f | ∀ i, f (t i) ≤ a i} := by
  classical
  obtain ⟨s, _, U, hU, rfl⟩ := hA
  -- Enumerate the finite time set in increasing order and choose its thresholds.
  let t := s.orderEmbOfFin rfl
  have ha (i : Fin s.card) : ∃ a : ℝ, U (t i) = {f : C(ℝ, ℝ) | f (t i) ≤ a} := by
    obtain ⟨a, ha⟩ := hU (t i) (s.orderEmbOfFin_mem rfl i)
    exact ⟨a, ha.symm⟩
  choose a ha using ha
  refine ⟨s.card, t, a, t.strictMono, ?_⟩
  ext f
  simp only [mem_iInter, mem_ofPred_eq]
  constructor
  · intro h i
    have := h (t i) (s.orderEmbOfFin_mem rfl i)
    simpa only [ha i, mem_ofPred_eq] using this
  · intro h x hx
    have hx' : x ∈ Set.range t := by
      rw [s.range_orderEmbOfFin rfl]
      exact hx
    obtain ⟨i, rfl⟩ := hx'
    simpa only [ha i, mem_ofPred_eq] using h i


/-- Finite-dimensional upper-CDF stationarity and mixing yield the shift hypotheses
    used in DOV P:uniq-sheet, via `ergodic_of_mixing_on_pi`. -/
theorem stationary_ergodic_of_upper_cdf
    (μ : Measure C(ℝ, ℝ)) [IsProbabilityMeasure μ]
    (hstat : ∀ (n : ℕ) (t a : Fin n → ℝ), StrictMono t → ∀ s : ℝ,
      μ {f | ∀ i, f (t i + s) ≤ a i} = μ {f | ∀ i, f (t i) ≤ a i})
    (hmix : ∀ (n m : ℕ) (t a : Fin n → ℝ) (u b : Fin m → ℝ),
      StrictMono t → StrictMono u →
      Tendsto (fun k : ℕ => μ.real
        ({f | ∀ i, f (t i) ≤ a i} ∩ {f | ∀ j, f (u j + (k : ℝ)) ≤ b j}))
        atTop (𝓝 (μ.real {f | ∀ i, f (t i) ≤ a i} *
          μ.real {f | ∀ j, f (u j) ≤ b j}))) :
    (∀ s : ℝ, MeasurePreserving (ErgodicTheory.curveTimeShift s) μ μ) ∧
      Ergodic (ErgodicTheory.curveTimeShift 1) μ ∧
      Ergodic (ErgodicTheory.curveTimeShift (-1)) μ := by
  classical
  -- The generating family consists of measurable sets.
  have hC : ∀ A ∈ continuousCurveUpperCylinders, MeasurableSet A := by
    intro A hA
    change @MeasurableSet _ (inferInstance : MeasurableSpace C(ℝ, ℝ)) A
    rw [continuousCurveUpperCylinders_generate]
    exact MeasurableSpace.measurableSet_generateFrom hA
  -- Equality on cylinders identifies the translated law with the original law.
  have hs (s : ℝ) : MeasurePreserving (ErgodicTheory.curveTimeShift s) μ μ := by
    refine ⟨ErgodicTheory.measurable_curveTimeShift s, ?_⟩
    apply ext_of_generate_finite continuousCurveUpperCylinders
      continuousCurveUpperCylinders_generate continuousCurveUpperCylinders_isPiSystem
    · intro A hA
      obtain ⟨n, t, a, ht, rfl⟩ := upperCylinder_increasing_presentation hA
      rw [Measure.map_apply (ErgodicTheory.measurable_curveTimeShift s) (hC _ hA)]
      simpa only [preimage_ofPred_eq, ErgodicTheory.curveTimeShift,
        ContinuousMap.coe_comp, ContinuousMap.coe_mk, Function.comp_apply] using hstat n t a ht s
    · simp
  -- The nth iterate shifts every evaluation time by n.
  have hit (k : ℕ) (f : C(ℝ, ℝ)) (s : ℝ) :
      (ErgodicTheory.curveTimeShift 1)^[k] f s = f (s + (k : ℝ)) := by
    induction k generalizing s with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      simp only [ErgodicTheory.curveTimeShift, ContinuousMap.coe_comp,
        ContinuousMap.coe_mk, Function.comp_apply, Nat.cast_succ]
      rw [ih]
      congr 1
      ring
  -- Apply the finite-dimensional mixing limit on the generating pi-system.
  have hf : Ergodic (ErgodicTheory.curveTimeShift 1) μ := by
    apply ErgodicTheory.ergodic_of_mixing_on_pi μ _ (hs 1)
      continuousCurveUpperCylinders_generate continuousCurveUpperCylinders_isPiSystem hC
    intro A hA B hB
    obtain ⟨n, t, a, ht, rfl⟩ := upperCylinder_increasing_presentation hA
    obtain ⟨m, u, b, hu, rfl⟩ := upperCylinder_increasing_presentation hB
    simpa only [preimage_ofPred_eq, hit] using hmix n m t a u b ht hu
  -- Time shifts by one and minus one are inverse measurable maps.
  let e : C(ℝ, ℝ) ≃ᵐ C(ℝ, ℝ) :=
    { toFun := ErgodicTheory.curveTimeShift 1
      invFun := ErgodicTheory.curveTimeShift (-1)
      left_inv := by
        intro f
        ext s
        simp [ErgodicTheory.curveTimeShift]
      right_inv := by
        intro f
        ext s
        simp [ErgodicTheory.curveTimeShift]
      measurable_toFun := ErgodicTheory.measurable_curveTimeShift 1
      measurable_invFun := ErgodicTheory.measurable_curveTimeShift (-1) }
  exact ⟨hs, hf, (show Ergodic e μ from hf).symm⟩

end PathLaws
