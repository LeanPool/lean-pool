/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.MeasurableSpace.Pi

/-!
# Laws of extended-real random functions

A metric composition `f ◇ K` with `f = -∞` off a set takes values in `EReal`. This file shows
that a probability law on `ι → EReal` (product σ-algebra, any index type `ι`) is determined by
its joint distribution functions `P(G j ≤ b j for all j ∈ J)` over finite sets `J` of
coordinates and thresholds `b j ≠ ⊥`.
-/

public section

open MeasureTheory Set

namespace KPZIdentification.DZ

/-- The lower half-lines of `EReal` with a threshold other than `⊥`. -/
@[expose] def erealIicNeBot : Set (Set EReal) := {S | ∃ b : EReal, b ≠ ⊥ ∧ S = Iic b}

theorem isPiSystem_erealIicNeBot : IsPiSystem erealIicNeBot := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
  refine ⟨a ⊓ b, ?_, Iic_inter_Iic⟩
  rcases le_total a b with h | h <;> simp [h, ha, hb]

theorem iic_bot_eq_iInter : (Iic (⊥ : EReal)) = ⋂ n : ℕ, Iic (((-(n : ℝ)) : ℝ) : EReal) := by
  ext x
  simp only [mem_Iic, le_bot_iff, mem_iInter]
  constructor
  · rintro rfl n
    exact bot_le
  · intro h
    induction x using EReal.rec with
    | bot => rfl
    | coe r =>
      obtain ⟨n, hn⟩ := exists_nat_gt (-r)
      have := EReal.coe_le_coe_iff.mp (h n)
      linarith
    | top => exact absurd (h 0) (by simp)

theorem generateFrom_erealIicNeBot :
    MeasurableSpace.generateFrom erealIicNeBot = (inferInstance : MeasurableSpace EReal) := by
  refine le_antisymm (MeasurableSpace.generateFrom_le ?_) ?_
  · rintro _ ⟨b, -, rfl⟩
    exact measurableSet_Iic
  · rw [BorelSpace.measurable_eq (α := EReal), borel_eq_generateFrom_Iic]
    refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨b, rfl⟩
    by_cases hb : b = ⊥
    · subst hb
      rw [iic_bot_eq_iInter]
      exact MeasurableSet.iInter fun n =>
        MeasurableSpace.measurableSet_generateFrom ⟨_, EReal.coe_ne_bot _, rfl⟩
    · exact MeasurableSpace.measurableSet_generateFrom ⟨b, hb, rfl⟩

theorem isCountablySpanning_erealIicNeBot : IsCountablySpanning erealIicNeBot :=
  ⟨fun _ => Iic ⊤, fun _ => ⟨⊤, by simp, rfl⟩, by simp [iUnion_const]⟩

/-- A probability law on `κ → EReal`, `κ` finite, is determined by its values on the lower
orthants `Iic b` with no coordinate of `b` equal to `⊥`. -/
theorem ereal_measure_eq_of_forall_Iic {κ : Type*} [Finite κ] (μ ν : Measure (κ → EReal))
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∀ b : κ → EReal, (∀ k, b k ≠ ⊥) → μ (Iic b) = ν (Iic b)) : μ = ν := by
  refine ext_of_generate_finite _
    (generateFrom_eq_pi (fun _ => generateFrom_erealIicNeBot)
      fun _ => isCountablySpanning_erealIicNeBot).symm
    (IsPiSystem.pi fun _ => isPiSystem_erealIicNeBot) ?_ (by simp)
  rintro _ ⟨T, hT, rfl⟩
  choose b hb hTb using fun k => hT k (mem_univ k)
  have hbox : pi univ T = Iic b := by
    rw [← pi_univ_Iic]
    exact congrArg (pi univ) (funext hTb)
  rw [hbox, h b hb]

/-- **EReal laws.** Two probability laws on `ι → EReal` (product σ-algebra) agree if they give the
same probability to every event `{G | ∀ j ∈ J, G j ≤ b j}` with `J` finite and `b j ≠ ⊥`. -/
theorem ereal_pi_measure_eq {ι : Type*} (μ ν : Measure (ι → EReal)) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν]
    (h : ∀ (J : Finset ι) (b : J → EReal), (∀ j, b j ≠ ⊥) →
      μ {G | ∀ j : J, G j ≤ b j} = ν {G | ∀ j : J, G j ≤ b j}) : μ = ν := by
  refine ext_of_generate_finite _ generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders ?_ (by simp)
  intro C hC
  obtain ⟨J, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
  have hres : Measurable (J.restrict : (ι → EReal) → (J → EReal)) := Finset.measurable_restrict _
  have hmap : μ.map J.restrict = ν.map J.restrict := by
    refine ereal_measure_eq_of_forall_Iic _ _ fun b hb => ?_
    rw [Measure.map_apply hres measurableSet_Iic, Measure.map_apply hres measurableSet_Iic]
    exact h J b hb
  change μ (J.restrict ⁻¹' S) = ν (J.restrict ⁻¹' S)
  rw [← Measure.map_apply hres hS, ← Measure.map_apply hres hS, hmap]

/-- The pushforward form of `ereal_pi_measure_eq`. -/
theorem map_eq_of_ereal_cdf {Ω ι : Type*} [MeasurableSpace Ω] (μ ν : Measure Ω)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {G : Ω → ι → EReal} (hG : Measurable G)
    (h : ∀ (J : Finset ι) (b : J → EReal), (∀ j, b j ≠ ⊥) →
      μ {ω | ∀ j : J, G ω j ≤ b j} = ν {ω | ∀ j : J, G ω j ≤ b j}) :
    μ.map G = ν.map G := by
  refine ereal_pi_measure_eq _ _ fun J b hb => ?_
  have hmeas : MeasurableSet {F : ι → EReal | ∀ j : J, F j ≤ b j} := by
    have : {F : ι → EReal | ∀ j : J, F j ≤ b j} = ⋂ j : J, (fun F => F j) ⁻¹' Iic (b j) := by
      ext F
      simp
    rw [this]
    exact MeasurableSet.iInter fun j => measurableSet_Iic.preimage (measurable_pi_apply _)
  rw [Measure.map_apply hG hmeas, Measure.map_apply hG hmeas]
  exact h J b hb

end KPZIdentification.DZ

end
