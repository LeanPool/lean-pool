/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Topology.Sequences

public import Mathlib.Topology.UniformSpace.UniformEmbedding
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# KC-03b: measurable continuous extension from a dense set

Interface of helper item KC-03b.
-/

@[expose] public section

namespace PathLaws

/-- H14: for `ω ∈ Ω₀` extend the uniformly continuous `x ↦ f x ω` from the dense set `D`
(`Dense.extend`); off `Ω₀` use `g ω`. Every path is continuous and each `Y t` is measurable
(Krätschmer–Urusov, Theorem 1.1, extension step). -/
theorem exists_measurable_continuous_extension {T S Ω : Type*} [MetricSpace T]
    [MetricSpace S] [CompleteSpace S] [MeasurableSpace S] [BorelSpace S] [MeasurableSpace Ω]
    {D : Set T} (hD : Dense D) (f : D → Ω → S) (hf : ∀ x, Measurable (f x))
    {Ω₀ : Set Ω} (hΩ₀ : MeasurableSet Ω₀)
    (huc : ∀ ω ∈ Ω₀, UniformContinuous fun x => f x ω) (g : Ω → S) (hg : Measurable g) :
    ∃ Y : T → Ω → S, (∀ ω, Continuous fun t => Y t ω) ∧ (∀ t, Measurable (Y t)) ∧
      (∀ x : D, ∀ ω ∈ Ω₀, Y x ω = f x ω) ∧ (∀ ω ∉ Ω₀, ∀ t, Y t ω = g ω) := by
  classical
  let Y : T → Ω → S := fun t ω => if ω ∈ Ω₀ then hD.extend (fun x => f x ω) t else g ω
  have hcont : ∀ ω, Continuous fun t => Y t ω := by
    intro ω
    by_cases hω : ω ∈ Ω₀
    · simpa only [Y, ite_eq_left hω] using (hD.uniformContinuous_extend (huc ω hω)).continuous
    · simpa only [Y, ite_eq_right hω] using (continuous_const : Continuous fun _ : T => g ω)
  have heq : ∀ x : D, ∀ ω ∈ Ω₀, Y x ω = f x ω := by
    intro x ω hω
    simp only [Y, ite_eq_left hω, hD.extend_of_ind (huc ω hω) x]
  refine ⟨Y, hcont, ?_, heq, ?_⟩
  · intro t
    obtain ⟨x, hx, hxt⟩ := mem_closure_iff_seq_limit.mp (hD t)
    let F : ℕ → Ω → S := fun n => Ω₀.piecewise (f ⟨x n, hx n⟩) g
    apply measurable_of_tendsto_metrizable (f := F)
    · intro n
      exact Measurable.piecewise hΩ₀ (hf ⟨x n, hx n⟩) hg
    · apply tendsto_pi_nhds.mpr
      intro ω
      by_cases hω : ω ∈ Ω₀
      · have hlim := (hcont ω).tendsto t |>.comp hxt
        have hF : (fun n => F n ω) = fun n => Y (x n) ω := by
          funext n
          simp only [F, Set.piecewise, ite_eq_left hω, heq ⟨x n, hx n⟩ ω hω]
        rw [hF]
        exact hlim
      · simpa only [F, Set.piecewise, Y, ite_eq_right hω] using
          (tendsto_const_nhds : Filter.Tendsto (fun _ : ℕ => g ω) Filter.atTop (nhds (g ω)))
  · intro ω hω t
    simp only [Y, ite_eq_right hω]

end PathLaws

end
