/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.IntLocalEvent
import LeanPool.FPPFluctuations.Lattice.IntCondition
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.EfronStein.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model

/-! Extend ordered conditioning on a finite window by a common exterior field. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

theorem int_ordered_conditioning_of_cylinder
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (P : Measure (Config 1)) (hP : IsIIDWeights P F)
    {G : Set (Config 1)} (hG : IsLowerSet G)
    (S : Set (Edge 1)) (hS : S.Finite)
    (E : Set (S → ℝ≥0)) (hE : MeasurableSet E)
    (hGE : G = (fun (ω : Config 1) (e : S) => ω e) ⁻¹' E)
    (hpos : 0 < P G) :
    ∃ J : Measure (Config 1 × Config 1), J.map Prod.fst = P ∧
      J.map Prod.snd = (P G)⁻¹ • P.restrict G ∧ (∀ᵐ z ∂J, z.2 ≤ z.1) := by
  classical
  let := hS.fintype
  let μ := Measure.pi (fun _ : S => F)
  let ν := Measure.infinitePi (fun _ : {e : Edge 1 // e ∉ S} => F)
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Edge 1 => ℝ≥0) (· ∈ S)
  have he : MeasurePreserving e P (μ.prod ν) := by
    rw [IsIIDWeights.eq_infinitePi hP]
    simpa only [e, μ, ν, Measure.infinitePi_eq_pi] using
      Infra.EfronStein.measurePreserving_infinitePi_split (fun _ : Edge 1 => F) (· ∈ S)
  have hpre : G = e ⁻¹' (E ×ˢ univ) := by
    rw [hGE]
    ext ω
    simp [e, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd]
  have hmass : P G = μ E := by
    rw [hpre, he.measure_preimage ((hE.prod MeasurableSet.univ).nullMeasurableSet),
      Measure.prod_prod, measure_univ, mul_one]
  have hor (x y : (S → ℝ≥0) × ({i : Edge 1 // i ∉ S} → ℝ≥0))
      (h : x.1 ≤ y.1) (hc : x.2 = y.2) : e.symm x ≤ e.symm y := by
    intro i
    change (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ : Edge 1 => ℝ≥0)).symm x i ≤
      (Equiv.piEquivPiSubtypeProd (· ∈ S) (fun _ : Edge 1 => ℝ≥0)).symm y i
    by_cases hi : i ∈ S
    · simpa only [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_left hi] using h ⟨i, hi⟩
    · simp only [Equiv.piEquivPiSubtypeProd_symm_apply, dite_eq_right hi, hc, le_refl]
  have hlow : IsLowerSet E := by
    intro y x hxy hy
    let c : {i : Edge 1 // i ∉ S} → ℝ≥0 := 0
    have hg : e.symm (y, c) ∈ G := by
      rw [hpre]
      simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply, mem_prod, mem_univ, and_true]
        using hy
    have hx := hG (hor (x, c) (y, c) hxy rfl) hg
    rw [hpre] at hx
    simpa only [mem_preimage, MeasurableEquiv.apply_symm_apply, mem_prod, mem_univ, and_true]
      using hx
  obtain ⟨K, hK, hfst, hsnd, hord⟩ :=
    int_exists_ordered_conditioning_coupling F E hE hlow (hmass ▸ hpos)
  let := hK
  let L : ((S → ℝ≥0) × (S → ℝ≥0)) × ({i : Edge 1 // i ∉ S} → ℝ≥0) →
      Config 1 × Config 1 := fun z => (e.symm (z.1.1, z.2), e.symm (z.1.2, z.2))
  have hL : Measurable L :=
    (e.symm.measurable.comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
      (e.symm.measurable.comp (measurable_fst.snd.prodMk measurable_snd))
  refine ⟨(K.prod ν).map L, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst hL]
    change (K.prod ν).map (e.symm ∘ Prod.map Prod.fst id) = P
    rw [← Measure.map_map e.symm.measurable (measurable_fst.prodMap measurable_id),
      ← Measure.map_prod_map K ν measurable_fst measurable_id, hfst, Measure.map_id]
    exact (he.symm e).map_eq
  · rw [Measure.map_map measurable_snd hL]
    change (K.prod ν).map (e.symm ∘ Prod.map Prod.snd id) = (P G)⁻¹ • P.restrict G
    rw [← Measure.map_map e.symm.measurable (measurable_snd.prodMap measurable_id),
      ← Measure.map_prod_map K ν measurable_snd measurable_id, hsnd, Measure.map_id,
      Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ, hmass,
      Measure.map_smul _ e.symm.measurable.aemeasurable, ← he.map_eq, e.restrict_map,
      ← hpre, Measure.map_map e.symm.measurable e.measurable]
    simp [μ]
  · have hm : MeasurableSet {z : Config 1 × Config 1 | z.2 ≤ z.1} := by
      rw [show {z : Config 1 × Config 1 | z.2 ≤ z.1} =
        ⋂ i : Edge 1, {z | z.2 i ≤ z.1 i} by ext z; simp [Pi.le_def]]
      exact MeasurableSet.iInter fun i =>
        measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
          ((measurable_pi_apply i).comp measurable_fst)
    rw [ae_map_iff hL.aemeasurable hm]
    exact (Measure.quasiMeasurePreserving_fst.ae hord).mono fun z hz => hor (z.1.2, z.2) (z.1.1,
      z.2) hz rfl

end FPPLattice
