/-
Copyright (c) 2027 Junchi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Junchi Wang
-/

module

public import LeanPool.SignalProcessingLib.Signals.Energy
public import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Point sampling and almost-everywhere equality

One can prescribe all values on a uniform grid independently of the almost-everywhere
class. A continuous representative, if available, removes that ambiguity. These facts
concern point samples. They make no band-limiting or reconstruction assumption.
-/

@[expose] public section

namespace SignalProcessingLib

open MeasureTheory

variable {V : Type*} {x y : CTSignal V} {τ : ℝ}

/-- Total energy is unchanged by edits on a null set. -/
theorem hasCTEnergy_congr_ae [Norm V] (h : x =ᵐ[volume] y) (E : ℝ) :
    HasCTEnergy x E ↔ HasCTEnergy y E := by
  have he : (fun t => ‖x t‖ ^ 2) =ᵐ[volume] (fun t => ‖y t‖ ^ 2) := by
    filter_upwards [h] with t ht
    simp only [ht]
  rw [HasCTEnergy, HasCTEnergy, integrable_congr he, integral_congr_ae he]

/-- At any nonzero spacing, a representative of the same almost-everywhere class
can have any prescribed sequence of point samples. -/
theorem exists_ae_eq_with_samples (hτ : τ ≠ 0) (u : CTSignal V) (z : DTSignal V) :
    ∃ v : CTSignal V, v =ᵐ[volume] u ∧ sample τ v = z := by
  let grid := fun n : ℤ => (n : ℝ) * τ
  have hinj : Function.Injective grid := by
    intro m n he
    have hm : (m : ℝ) = n := mul_right_cancel₀ hτ he
    exact_mod_cast hm
  refine ⟨Function.extend grid z u, ?_, funext (hinj.extend_apply z u)⟩
  have hn : ∀ᵐ t : ℝ ∂volume, t ∉ Set.range grid := by
    rw [ae_iff]
    simp only [not_not]
    exact (Set.countable_range grid).measure_zero (μ := (volume : Measure ℝ))
  filter_upwards [hn] with t ht
  exact Function.extend_apply' z u t ht

/-- The same total energy is compatible with arbitrary samples unless more
regularity is imposed on the signal. -/
theorem HasCTEnergy.with_samples [Norm V] {E : ℝ} (he : HasCTEnergy x E)
    (hτ : τ ≠ 0) (z : DTSignal V) :
    ∃ y : CTSignal V, y =ᵐ[volume] x ∧ HasCTEnergy y E ∧ sample τ y = z := by
  obtain ⟨v, h, hv⟩ := exists_ae_eq_with_samples hτ x z
  exact ⟨v, h, (hasCTEnergy_congr_ae h E).2 he, hv⟩

/-- Continuous representatives of an almost-everywhere class agree on every grid. -/
theorem sample_eq_of_continuous_ae [TopologicalSpace V] [T2Space V]
    (hx : Continuous x) (hy : Continuous y) (h : x =ᵐ[volume] y) (spacing : ℝ) :
    sample spacing x = sample spacing y :=
  congrArg (sample spacing) ((Continuous.ae_eq_iff_eq volume hx hy).mp h)

end SignalProcessingLib
