/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Mixing of independent product systems. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Function

namespace ErgodicTheory

private theorem real_iUnion {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] (f : ℕ → Set X) (hd : Pairwise (Disjoint on f))
    (hm : ∀ n, MeasurableSet (f n)) :
    μ.real (⋃ n, f n) = ∑' n, μ.real (f n) := by
  simp only [Measure.real, measure_iUnion hd hm, ENNReal.tsum_toReal_eq
    (fun _ => measure_ne_top μ _)]

/-- Extend convergence of finite dominated measures to every measurable set.
Assume convergence on a generating π-system and on the whole space. Reused by
`tendsto_prod_inter_preimage` (source label `lm:marginal`). -/
theorem tendsto_on_pi {X I : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (ν : I → Measure X)
    (ρ : Measure X) [IsFiniteMeasure ρ] (l : Filter I)
    (hν : ∀ i, ν i ≤ μ) {C : Set (Set X)}
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C)
    (hu : Tendsto (fun i => (ν i).real univ) l (𝓝 (ρ.real univ)))
    (hc : ∀ s ∈ C, Tendsto (fun i => (ν i).real s) l (𝓝 (ρ.real s))) :
    ∀ s, MeasurableSet s → Tendsto (fun i => (ν i).real s) l (𝓝 (ρ.real s)) := by
  have (i : I) : IsFiniteMeasure (ν i) := isFiniteMeasure_of_le μ (hν i)
  refine MeasurableSpace.induction_on_inter hgen hpi ?_ hc ?_ ?_
  · simpa only [measureReal_empty] using (tendsto_const_nhds :
      Tendsto (fun _ : I => (0 : ℝ)) l (𝓝 0))
  · intro s hs hlim
    simpa only [measureReal_compl hs] using hu.sub hlim
  · intro f hd hm hlim
    have hsum := summable_measure_toReal (μ := μ) hm hd
    have hbound : ∀ᶠ i in l, ∀ n, ‖(ν i).real (f n)‖ ≤ μ.real (f n) := by
      exact Filter.Eventually.of_forall fun i n => by
        rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
        exact ENNReal.toReal_mono (measure_ne_top μ _) (hν i (f n))
    simpa only [real_iUnion _ f hd hm] using
      (tendsto_tsum_of_dominated_convergence hsum hlim hbound)

/-- If two families of probability-preserving transformations are mixing along
one filter, their independent product is mixing along the same filter.
This is the product-mixing step used in `lm:marginal`. -/
theorem tendsto_prod_inter_preimage
    {X Y I : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (T : I → X → X) (S : I → Y → Y) (l : Filter I)
    (hT : ∀ i, MeasurePreserving (T i) μ μ)
    (hS : ∀ i, MeasurePreserving (S i) ν ν)
    (hmT : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i => μ.real (A ∩ T i ⁻¹' B)) l (𝓝 (μ.real A * μ.real B)))
    (hmS : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i => ν.real (A ∩ S i ⁻¹' B)) l (𝓝 (ν.real A * ν.real B))) :
    ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun i => (μ.prod ν).real
        (A ∩ (fun p => (T i p.1, S i p.2)) ⁻¹' B)) l
        (𝓝 ((μ.prod ν).real A * (μ.prod ν).real B)) := by
  let P := μ.prod ν
  let R : I → X × Y → X × Y := fun i p => (T i p.1, S i p.2)
  have hR (i) : MeasurePreserving (R i) P P := (hT i).prod (hS i)
  have hPu : P.real univ = 1 := by simp [P, Measure.real]
  -- On rectangles the correlations factor into the two marginal correlations.
  have hrect (A B : Set X) (C D : Set Y)
      (hA : MeasurableSet A) (hB : MeasurableSet B)
      (hC : MeasurableSet C) (hD : MeasurableSet D) :
      Tendsto (fun i => P.real ((A ×ˢ C) ∩ R i ⁻¹' (B ×ˢ D))) l
        (𝓝 (P.real (A ×ˢ C) * P.real (B ×ˢ D))) := by
    have heq (i) : (A ×ˢ C) ∩ R i ⁻¹' (B ×ˢ D) =
        (A ∩ T i ⁻¹' B) ×ˢ (C ∩ S i ⁻¹' D) := by
      ext p
      simp only [mem_inter_iff, mem_prod, mem_preimage, R]
      tauto
    simp only [heq, P, measureReal_prod_prod]
    simpa only [mul_mul_mul_comm] using (hmT A B hA hB).mul (hmS C D hC hD)
  -- First extend the target rectangle, with a source rectangle fixed.
  have hfirst (A : Set X) (C : Set Y) (hA : MeasurableSet A)
      (hC : MeasurableSet C) (B : Set (X × Y)) (hB : MeasurableSet B) :
      Tendsto (fun i => P.real ((A ×ˢ C) ∩ R i ⁻¹' B)) l
        (𝓝 (P.real (A ×ˢ C) * P.real B)) := by
    let κ : I → Measure (X × Y) := fun i => (P.restrict (A ×ˢ C)).map (R i)
    have hk (i) : κ i ≤ P := by
      calc
        κ i ≤ P.map (R i) := Measure.map_mono Measure.restrict_le_self (hR i).measurable
        _ = P := (hR i).map_eq
    have heval (i) (E) (hE : MeasurableSet E) :
        (κ i).real E = P.real ((A ×ˢ C) ∩ R i ⁻¹' E) := by
      rw [Measure.real, Measure.map_apply (hR i).measurable hE,
        Measure.restrict_apply ((hR i).measurable hE), inter_comm]
      rfl
    have hρ (E : Set (X × Y)) :
        ((P (A ×ˢ C)) • P).real E = P.real (A ×ˢ C) * P.real E := by
      rw [measureReal_ennreal_smul_apply]
      rfl
    have : IsFiniteMeasure ((P (A ×ˢ C)) • P) := P.smul_finite (measure_ne_top P _)
    have hu : Tendsto (fun i => (κ i).real univ) l
        (𝓝 (((P (A ×ˢ C)) • P).real univ)) := by
      simp only [heval _ _ MeasurableSet.univ, preimage_univ, inter_univ, hρ,
        hPu, mul_one]
      exact tendsto_const_nhds
    have hc : ∀ E ∈ {E : Set (X × Y) | ∃ a, MeasurableSet a ∧
        ∃ c, MeasurableSet c ∧ a ×ˢ c = E},
        Tendsto (fun i => (κ i).real E) l (𝓝 (((P (A ×ˢ C)) • P).real E)) := by
      rintro E ⟨a, ha, c, hc, rfl⟩
      simpa only [heval _ _ (ha.prod hc), hρ] using hrect A a C c hA ha hC hc
    simpa only [heval _ _ hB, hρ] using
      tendsto_on_pi P κ _ l hk generateFrom_prod.symm
        isPiSystem_prod hu hc B hB
  -- Then extend the source rectangle, with an arbitrary target fixed.
  intro A B hA hB
  let κ : I → Measure (X × Y) := fun i => P.restrict (R i ⁻¹' B)
  have hk (i) : κ i ≤ P := Measure.restrict_le_self
  have heval (i) (E) (hE : MeasurableSet E) :
      (κ i).real E = P.real (E ∩ R i ⁻¹' B) :=
    measureReal_restrict_apply hE
  have hρ (E : Set (X × Y)) :
      ((P B) • P).real E = P.real E * P.real B := by
    rw [measureReal_ennreal_smul_apply, mul_comm]
    rfl
  have : IsFiniteMeasure ((P B) • P) := P.smul_finite (measure_ne_top P _)
  have hu : Tendsto (fun i => (κ i).real univ) l (𝓝 (((P B) • P).real univ)) := by
    simp only [heval _ _ MeasurableSet.univ, univ_inter, hρ, hPu,
      one_mul, (hR _).measureReal_preimage hB.nullMeasurableSet]
    exact tendsto_const_nhds
  have hc : ∀ E ∈ {E : Set (X × Y) | ∃ a, MeasurableSet a ∧
      ∃ c, MeasurableSet c ∧ a ×ˢ c = E},
      Tendsto (fun i => (κ i).real E) l (𝓝 (((P B) • P).real E)) := by
    rintro E ⟨a, ha, c, hc, rfl⟩
    simpa only [heval _ _ (ha.prod hc), hρ] using hfirst a c ha hc B hB
  simpa only [heval _ _ hA, hρ] using
    tendsto_on_pi P κ _ l hk generateFrom_prod.symm
      isPiSystem_prod hu hc A hA

end ErgodicTheory
