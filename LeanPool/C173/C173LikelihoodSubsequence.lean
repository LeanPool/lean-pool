/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Common almost-sure subsequences of finite likelihood families -/

@[expose] public section

open Filter MeasureTheory Finset
open scoped Topology

namespace C173

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- Finitely many sequences convergent in measure have a common almost-surely
convergent subsequence within any prescribed subsequence. -/
theorem finite_likelihood_subsequence {I : Type*} {E : Type*} [PseudoEMetricSpace E]
    (s : Finset I) {f : I → ℕ → Ω → E} {g : I → Ω → E}
    (h : ∀ i ∈ s, TendstoInMeasure P (f i) atTop (g i))
    (q : ℕ → ℕ) (hq : StrictMono q) :
    ∃ r : ℕ → ℕ, StrictMono r ∧
      ∀ i ∈ s, ∀ᵐ w ∂P, Tendsto (fun j ↦ f i (q (r j)) w) atTop (𝓝 (g i w)) := by
  classical
  induction s using Finset.induction_on generalizing q with
  | empty => exact ⟨id, strictMono_id, fun i hi ↦ (Finset.notMem_empty i hi).elim⟩
  | insert i s hi ih =>
    obtain ⟨p, hp, hs⟩ := ih (fun j hj ↦ h j (Finset.mem_insert_of_mem hj)) q hq
    obtain ⟨r, hr, hir⟩ := ((h i (Finset.mem_insert_self i s)).comp
      (hq.comp hp).tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨p ∘ r, hp.comp hr, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj'
    · exact hir
    · exact (hs j hj').mono (fun w hw ↦ hw.comp hr.tendsto_atTop)

end C173
