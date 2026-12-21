/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.DZ.Branching.BrownianSymm
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Basic

import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# The window events of Dauvergne–Zhang §4

Coordinates around a grid point `z`: `b₁, b₂` are the increments of the two Brownian motions and
`m₁, m₂` those of the columns `M₁, M₂` (functions of an independent variable `k`). With error `ε`:
* `windowTwo` is the event `E₁′ ∩ E₂′` of Lemma 4.2: `b₁ + m₁ < ε` on `[-1, 1]` and
  `b₂ - b₁ < ε` on `[-1, 0]`;
* `windowThree` is the event `E₃′` of Lemma 4.4: `b₂ + m₂ < ε` on `[0, 1]`.

`windowLaw` is the law of `((b₁, k), b₂)`.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace KPZIdentification.DZ.Branching

open KPZDirectedLandscape.Brownian

/-- Paths below `ε` on `[a, b]`. -/
@[expose] def belowOn (a b ε : ℝ) : Set C(ℝ, ℝ) := {f | ∀ x ∈ Icc a b, f x < ε}

theorem measurableSet_belowOn (a b ε : ℝ) : MeasurableSet (belowOn a b ε) :=
  (ContinuousMap.isOpen_setOfPred_mapsTo isCompact_Icc isOpen_Iio :
    IsOpen {f : C(ℝ, ℝ) | MapsTo f (Icc a b) (Iio ε)}).measurableSet

variable {β : Type*} [MeasurableSpace β]

/-- The event `E₁′ ∩ E₂′` of DZ Lemma 4.2. -/
@[expose] def windowTwo (ε : ℝ) (m₁ : β → C(ℝ, ℝ)) : Set ((C(ℝ, ℝ) × β) × C(ℝ, ℝ)) :=
  {p | p.1.1 + m₁ p.1.2 ∈ belowOn (-1) 1 ε ∧ p.2 - p.1.1 ∈ belowOn (-1) 0 ε}

/-- The event `E₃′` of DZ Lemma 4.4. -/
@[expose] def windowThree (ε : ℝ) (m₂ : β → C(ℝ, ℝ)) : Set ((C(ℝ, ℝ) × β) × C(ℝ, ℝ)) :=
  {p | p.2 + m₂ p.1.2 ∈ belowOn 0 1 ε}

/-- The law of `((b₁, k), b₂)`. -/
@[expose] noncomputable def windowLaw (a₁ a₂ : ℝ) (μ : Measure β) :
    Measure ((C(ℝ, ℝ) × β) × C(ℝ, ℝ)) :=
  ((brownianLaw 2 a₁ : Measure C(ℝ, ℝ)).prod μ).prod (brownianLaw 2 a₂ : Measure C(ℝ, ℝ))

instance (a₁ a₂ : ℝ) (μ : Measure β) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (windowLaw a₁ a₂ μ) := by
  unfold windowLaw; infer_instance

theorem measurable_pathAdd : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => p.1 + p.2 :=
  (continuous_fst.add continuous_snd).measurable

theorem measurable_pathSub : Measurable fun p : C(ℝ, ℝ) × C(ℝ, ℝ) => p.1 - p.2 :=
  (continuous_fst.sub continuous_snd).measurable

theorem measurableSet_windowTwo (ε : ℝ) {m₁ : β → C(ℝ, ℝ)} (hm : Measurable m₁) :
    MeasurableSet (windowTwo ε m₁) :=
  (measurable_pathAdd.comp ((measurable_fst.comp measurable_fst).prodMk
      (hm.comp (measurable_snd.comp measurable_fst))) (measurableSet_belowOn _ _ _)).inter
    (measurable_pathSub.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      (measurableSet_belowOn _ _ _))

theorem measurableSet_windowThree (ε : ℝ) {m₂ : β → C(ℝ, ℝ)} (hm : Measurable m₂) :
    MeasurableSet (windowThree ε m₂) :=
  measurable_pathAdd.comp (measurable_snd.prodMk (hm.comp (measurable_snd.comp measurable_fst)))
    (measurableSet_belowOn _ _ _)

/-- Brownian paths start at `0`. -/
theorem ae_brownianLaw_zero (a : ℝ) : ∀ᵐ f ∂(brownianLaw 2 a : Measure C(ℝ, ℝ)), f 0 = 0 :=
  (is_two_sided_brownian_brownianLaw 2 a).1

/-- Functions of the three coordinates of a product measure are independent. -/
theorem iIndepFun_prod_three {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (μ₁ μ₂ μ₃ : Measure S) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    [IsProbabilityMeasure μ₃] {f g h : S → T} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) :
    iIndepFun ![fun p : S × S × S => f p.1, fun p => g p.2.1, fun p => h p.2.2]
      (μ₁.prod (μ₂.prod μ₃)) := by
  have hF : Measurable fun p : S × S × S => f p.1 := hf.comp measurable_fst
  have hG : Measurable fun p : S × S × S => g p.2.1 :=
    hg.comp (measurable_fst.comp measurable_snd)
  have hH : Measurable fun p : S × S × S => h p.2.2 :=
    hh.comp (measurable_snd.comp measurable_snd)
  have hm : ∀ i, Measurable (![fun p : S × S × S => f p.1, fun p => g p.2.1,
      fun p => h p.2.2] i) := by
    intro i; fin_cases i <;> assumption
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro F A hA
  classical
  let B : Fin 3 → Set T := fun i => if i ∈ F then A i else univ
  have hB : ∀ i, MeasurableSet (B i) := by
    intro i
    by_cases hi : i ∈ F
    · simp only [B, hi, ite_true]; exact hA i hi
    · simp only [B, hi, ite_false, MeasurableSet.univ]
  have key : ∀ C : Fin 3 → Set T, (∀ i, MeasurableSet (C i)) →
      (μ₁.prod (μ₂.prod μ₃)) ((f ⁻¹' C 0) ×ˢ ((g ⁻¹' C 1) ×ˢ (h ⁻¹' C 2))) =
        μ₁ (f ⁻¹' C 0) * (μ₂ (g ⁻¹' C 1) * μ₃ (h ⁻¹' C 2)) := by
    intro C _
    rw [Measure.prod_prod, Measure.prod_prod]
  have hset : (⋂ i ∈ F, ![fun p : S × S × S => f p.1, fun p => g p.2.1, fun p => h p.2.2] i ⁻¹'
      A i) = (f ⁻¹' B 0) ×ˢ ((g ⁻¹' B 1) ×ˢ (h ⁻¹' B 2)) := by
    have h1 : (⋂ i ∈ F, ![fun p : S × S × S => f p.1, fun p => g p.2.1, fun p => h p.2.2] i ⁻¹'
        A i) = ⋂ i, ![fun p : S × S × S => f p.1, fun p => g p.2.1, fun p => h p.2.2] i ⁻¹'
          B i := by
      ext p
      simp only [mem_iInter, mem_preimage, B]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ F <;> simp [hi]
    rw [h1]
    ext p
    simp only [mem_iInter, Fin.forall_fin_succ, mem_preimage, mem_prod]
    simp
  have hprod : ∏ i ∈ F, (μ₁.prod (μ₂.prod μ₃)) (![fun p : S × S × S => f p.1, fun p => g p.2.1,
      fun p => h p.2.2] i ⁻¹' A i) = ∏ i, (μ₁.prod (μ₂.prod μ₃)) (![fun p : S × S × S => f p.1,
        fun p => g p.2.1, fun p => h p.2.2] i ⁻¹' B i) := by
    rw [← Finset.prod_subset (Finset.subset_univ F)]
    · exact Finset.prod_congr rfl fun i hi => by simp [B, hi]
    · intro i _ hi
      simp [B, hi]
  rw [hset, hprod, key B hB, Fin.prod_univ_three]
  have e0 : (μ₁.prod (μ₂.prod μ₃)) ((fun p : S × S × S => f p.1) ⁻¹' B 0) = μ₁ (f ⁻¹' B 0) := by
    have h := (measurePreserving_fst (μ := μ₁) (ν := μ₂.prod μ₃)).measure_preimage
      (hf (hB 0)).nullMeasurableSet
    exact h
  have e1 : (μ₁.prod (μ₂.prod μ₃)) ((fun p : S × S × S => g p.2.1) ⁻¹' B 1) = μ₂ (g ⁻¹' B 1) := by
    have h := ((measurePreserving_fst (μ := μ₂) (ν := μ₃)).comp
      (measurePreserving_snd (μ := μ₁) (ν := μ₂.prod μ₃))).measure_preimage
      (hg (hB 1)).nullMeasurableSet
    exact h
  have e2 : (μ₁.prod (μ₂.prod μ₃)) ((fun p : S × S × S => h p.2.2) ⁻¹' B 2) = μ₃ (h ⁻¹' B 2) := by
    have h := ((measurePreserving_snd (μ := μ₂) (ν := μ₃)).comp
      (measurePreserving_snd (μ := μ₁) (ν := μ₂.prod μ₃))).measure_preimage
      (hh (hB 2)).nullMeasurableSet
    exact h
  change _ = (μ₁.prod (μ₂.prod μ₃)) ((fun p : S × S × S => f p.1) ⁻¹' B 0) *
    (μ₁.prod (μ₂.prod μ₃)) ((fun p : S × S × S => g p.2.1) ⁻¹' B 1) *
    (μ₁.prod (μ₂.prod μ₃)) ((fun p : S × S × S => h p.2.2) ⁻¹' B 2)
  rw [e0, e1, e2, mul_assoc]

end KPZIdentification.DZ.Branching

end
