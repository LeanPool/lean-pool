/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for Lean 4.36.0, Mathlib, and shared project imports.

module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Analysis.Complex.Basic

/-! Can always take dense extensions (e.g., adjoining i). -/

public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Complex

theorem dense_of_I_mem {K : IntermediateField ℚ ℂ} (h : I ∈ K) : Dense (K : Set ℂ) := by
  have hxy (x y : ℝ) : (x : ℂ) + y * I ∈ closure (K : Set ℂ) := by
    induction x using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
    | hp => exact isClosed_closure.preimage (by fun_prop)
    | ih x =>
      induction y using (Rat.denseRange_cast (𝕜 := ℝ)).induction_on with
      | hp => exact isClosed_closure.preimage (by fun_prop)
      | ih y =>
        simp only [ofReal_ratCast]
        apply subset_closure
        exact K.add_mem (K.algebraMap_mem x) (K.mul_mem (K.algebraMap_mem y) h)
  intro z
  simpa using hxy z.re z.im

open IntermediateField

theorem exists_dense_nf (K : IntermediateField ℚ ℂ) [NumberField K] :
    ∃ L : IntermediateField ℚ ℂ, NumberField L ∧ K ≤ L ∧ Dense (L : Set ℂ) := by
  have : FiniteDimensional ℚ ℚ⟮I⟯ := adjoin.finiteDimensional (by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [I_sq]
    exact isIntegral_one.neg)
  refine ⟨K ⊔ ℚ⟮I⟯, NumberField.of_module_finite ℚ _, le_sup_left, dense_of_I_mem ?_⟩
  exact (le_sup_right (a := K) (b := ℚ⟮I⟯)) (mem_adjoin_simple_self _ _)

end OAI.NumberTheory.Transcendence
