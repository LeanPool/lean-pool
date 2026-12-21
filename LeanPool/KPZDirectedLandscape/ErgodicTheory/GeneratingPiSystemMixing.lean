/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.ErgodicTheory.ProductMixing
public import Mathlib.Dynamics.Ergodic.Ergodic

/-! Extension of mixing from a generating π-system. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Function

namespace ErgodicTheory

/-- Lean auxiliary result extending cylinder mixing to measurable sets via
`tendsto_on_pi`. This supplies a step in the Lean derivation from cylinder mixing
of the ergodicity that DOV P:uniq-sheet cites from Prähofer–Spohn Eq. (5.15). -/
theorem tendsto_inter_preimage_iterate_of_pi
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ) {C : Set (Set X)}
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (hC : ∀ A ∈ C, MeasurableSet A)
    (hm : ∀ A ∈ C, ∀ B ∈ C,
      Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop
        (𝓝 (μ.real A * μ.real B))) :
    ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop
        (𝓝 (μ.real A * μ.real B)) := by
  have hiter (n : ℕ) : MeasurePreserving (T^[n]) μ μ := hT.iterate n
  have huμ : μ.real univ = 1 := by simp [Measure.real]
  -- Fix a generator source and extend the target using mapped restrictions.
  have hfirst (A : Set X) (hA : A ∈ C) (B : Set X) (hB : MeasurableSet B) :
      Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop
        (𝓝 (μ.real A * μ.real B)) := by
    let κ : ℕ → Measure X := fun n => (μ.restrict A).map (T^[n])
    have hk (n) : κ n ≤ μ := by
      calc
        κ n ≤ μ.map (T^[n]) := Measure.map_mono Measure.restrict_le_self (hiter n).measurable
        _ = μ := (hiter n).map_eq
    have heval (n) (E) (hE : MeasurableSet E) :
        (κ n).real E = μ.real (A ∩ (T^[n]) ⁻¹' E) := by
      rw [Measure.real, Measure.map_apply (hiter n).measurable hE,
        Measure.restrict_apply ((hiter n).measurable hE), inter_comm]
      rfl
    have hρ (E : Set X) : ((μ A) • μ).real E = μ.real A * μ.real E := by
      rw [measureReal_ennreal_smul_apply]
      rfl
    have : IsFiniteMeasure ((μ A) • μ) := μ.smul_finite (measure_ne_top μ _)
    have hu : Tendsto (fun n => (κ n).real univ) atTop
        (𝓝 (((μ A) • μ).real univ)) := by
      simp only [heval _ _ MeasurableSet.univ, preimage_univ, inter_univ, hρ, huμ, mul_one]
      exact tendsto_const_nhds
    have hc : ∀ E ∈ C, Tendsto (fun n => (κ n).real E) atTop
        (𝓝 (((μ A) • μ).real E)) := by
      intro E hE
      simpa only [heval _ _ (hC E hE), hρ] using hm A hA E hE
    simpa only [heval _ _ hB, hρ] using tendsto_on_pi μ κ _ atTop hk hgen hpi hu hc B hB
  -- Fix an arbitrary target and extend the source using restrictions.
  intro A B hA hB
  let κ : ℕ → Measure X := fun n => μ.restrict ((T^[n]) ⁻¹' B)
  have hk (n) : κ n ≤ μ := Measure.restrict_le_self
  have heval (n) (E) (hE : MeasurableSet E) :
      (κ n).real E = μ.real (E ∩ (T^[n]) ⁻¹' B) := measureReal_restrict_apply hE
  have hρ (E : Set X) : ((μ B) • μ).real E = μ.real E * μ.real B := by
    rw [measureReal_ennreal_smul_apply, mul_comm]
    rfl
  have : IsFiniteMeasure ((μ B) • μ) := μ.smul_finite (measure_ne_top μ _)
  have hu : Tendsto (fun n => (κ n).real univ) atTop
      (𝓝 (((μ B) • μ).real univ)) := by
    simp only [heval _ _ MeasurableSet.univ, univ_inter, hρ, huμ,
      one_mul, (hiter _).measureReal_preimage hB.nullMeasurableSet]
    exact tendsto_const_nhds
  have hc : ∀ E ∈ C, Tendsto (fun n => (κ n).real E) atTop
      (𝓝 (((μ B) • μ).real E)) := by
    intro E hE
    simpa only [heval _ _ (hC E hE), hρ] using hfirst E hE B hB
  simpa only [heval _ _ hA, hρ] using tendsto_on_pi μ κ _ atTop hk hgen hpi hu hc A hA

/-- Lean auxiliary result deriving ergodicity from measurable-set mixing via the
invariant-event zero-one argument. This supplies a step in the Lean derivation
from cylinder mixing of the ergodicity that DOV P:uniq-sheet cites from
Prähofer–Spohn Eq. (5.15). -/
theorem ergodic_of_tendsto_inter_preimage_iterate
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ)
    (hm : ∀ A B, MeasurableSet A → MeasurableSet B →
      Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop
        (𝓝 (μ.real A * μ.real B))) : Ergodic T μ := by
  refine Ergodic.of_preimage_eq hT ?_
  intro A hA hinv
  -- Invariance makes every iterate correlation equal to the event's measure.
  have hit (n : ℕ) : (T^[n]) ⁻¹' A = A := Function.IsFixedPt.preimage_iterate hinv n
  have hlim : Tendsto (fun _ : ℕ => μ.real A) atTop (𝓝 (μ.real A * μ.real A)) := by
    simpa only [hit, inter_self] using hm A A hA hA
  have heq : μ.real A = μ.real A * μ.real A :=
    tendsto_nhds_unique tendsto_const_nhds hlim
  have hzero : μ.real A = 0 ∨ μ.real A = 1 := by
    have hprod : μ.real A * (μ.real A - 1) = 0 := by nlinarith only [heq]
    rcases mul_eq_zero.mp hprod with h | h
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.mp h)
  -- Translate the two real-measure cases to almost-empty or almost-full.
  apply eventuallyEmptyOrUniv_iff'.2
  rcases hzero with hzero | hone
  · left
    simpa only [ae_eq_empty] using (measureReal_eq_zero_iff (measure_ne_top μ A)).1 hzero
  · right
    have hc : μ.real Aᶜ = 0 := by
      rw [measureReal_compl hA]
      rw [show μ.real univ = 1 by simp [Measure.real], hone, sub_self]
    have hc' : μ Aᶜ = 0 := (measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).1 hc
    simpa only [ae_eq_univ] using hc'

/-- Lean auxiliary result deriving ergodicity from cylinder mixing using the
measurable-set extension and invariant-event zero-one argument. This derives the
ergodicity that DOV P:uniq-sheet cites from Prähofer–Spohn Eq. (5.15) once cylinder
mixing is available. -/
theorem ergodic_of_mixing_on_pi
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (T : X → X) (hT : MeasurePreserving T μ μ) {C : Set (Set X)}
    (hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom C)
    (hpi : IsPiSystem C) (hC : ∀ A ∈ C, MeasurableSet A)
    (hm : ∀ A ∈ C, ∀ B ∈ C,
      Tendsto (fun n : ℕ => μ.real (A ∩ (T^[n]) ⁻¹' B)) atTop
        (𝓝 (μ.real A * μ.real B))) : Ergodic T μ := by
  -- Extend correlations, then apply the zero-one criterion.
  exact ergodic_of_tendsto_inter_preimage_iterate μ T hT
    (tendsto_inter_preimage_iterate_of_pi μ T hT hgen hpi hC hm)

end ErgodicTheory
