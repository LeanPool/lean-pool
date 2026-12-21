/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import Mathlib.MeasureTheory.MeasurableSpace.Invariants
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Invariant versions -/

@[expose] public section

open MeasureTheory

namespace ErgodicTheory

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)

/-- The invariant version used in the proof of `lm:Bus54` agrees almost everywhere
with the original measurable function and is measurable for the whole invariant field. -/
theorem invariant_version
    {G : Type*} [Group G] [Countable G]
    (T : G → Ω ≃ᵐ Ω)
    (h1 : ∀ ω, T 1 ω = ω)
    (hmul : ∀ g h ω, T (g * h) ω = T g (T h ω))
    (hT : ∀ g, MeasurePreserving (T g) μ μ)
    (f : Ω → ℝ) (hf : Measurable f)
    (hinv : ∀ g, (fun ω => f (T g ω)) =ᵐ[μ] f) :
    ∃ v : Ω → ℝ,
      Measurable[⨅ g, MeasurableSpace.invariants (T g)] v ∧
      v =ᵐ[μ] f := by
  classical
  -- Intersect the countably many equality events.
  let A : Set Ω := {ω | ∀ g, f (T g ω) = f ω}
  have hAm : MeasurableSet A := by
    dsimp only [A]
    simp only [Set.ofPred_forall]
    exact MeasurableSet.iInter fun g =>
      measurableSet_eq_fun (hf.comp (hT g).measurable) hf
  have hAfull : ∀ᵐ ω ∂μ, ω ∈ A := ae_all_iff.mpr hinv
  -- The group law makes this common equality event invariant.
  have hforward : ∀ g ω, ω ∈ A → T g ω ∈ A := by
    intro g ω hω h
    rw [← hmul, hω (h * g), hω g]
  have hAinv : ∀ g ω, T g ω ∈ A ↔ ω ∈ A := by
    intro g ω
    constructor
    · intro hω
      have hi := hforward g⁻¹ (T g ω) hω
      simpa only [← hmul, inv_mul_cancel, h1] using hi
    · exact hforward g ω
  -- Preserve the representative on the invariant full set.
  let v : Ω → ℝ := A.piecewise f (fun _ => 0)
  have hvm : Measurable v := hf.piecewise hAm measurable_const
  have hvinv : ∀ g ω, v (T g ω) = v ω := by
    intro g ω
    by_cases hω : ω ∈ A
    · simp only [v, Set.piecewise, ite_eq_left hω, ite_eq_left ((hAinv g ω).2 hω)]
      exact hω g
    · simp only [v, Set.piecewise, ite_eq_right hω,
        ite_eq_right (mt (hAinv g ω).1 hω)]
  refine ⟨v, ?_, ?_⟩
  · intro s hs
    apply MeasurableSpace.measurableSet_iInf.mpr
    intro g
    refine MeasurableSpace.measurableSet_invariants.mpr ⟨hvm hs, ?_⟩
    ext ω
    change v (T g ω) ∈ s ↔ v ω ∈ s
    rw [hvinv]
  · filter_upwards [hAfull] with ω hω
    exact Set.piecewise_eq_of_mem A f (fun _ => 0) hω

end ErgodicTheory
