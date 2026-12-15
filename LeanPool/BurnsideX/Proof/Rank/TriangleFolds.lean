/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Definitions
public import LeanPool.BurnsideX.ART.Rank.TriangleFolding

/-!
# Literal folds and the corrected triangle predicate

These deductions supply no triangle-existence assumptions. They recognize the
new triangle after the necessary side-freeness estimate has been proved.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Literal subwords inherit power-freeness modulo the same rank. -/
theorem IsPowerFreeModulo.of_infix {m n r exponent : ℕ}
    {A B : FreeGroup (Fin m)} (hA : IsPowerFreeModulo n r exponent A)
    (hsub : B.toWord <:+: A.toWord) : IsPowerFreeModulo n r exponent B := by
  apply (isPowerFreeModulo_iff n r exponent B).mpr
  intro a ha hnot hpower
  exact (isPowerFreeModulo_iff n r exponent A).mp hA a ha hnot (hpower.trans hsub)

/-- Left folding preserves the normal-subgroup triangle relation by
conjugation. Freeness of the new first side must be supplied explicitly; the
third side inherits freeness as a literal suffix of its old value. -/
theorem isCanonicalTriangle_of_left_fold {m : ℕ} (n r : ℕ)
    (d₁ d₂ d₃ w e₁ e₃ : FreeGroup (Fin m))
    (hword₁ : d₁.toWord = w.toWord ++ e₁.toWord)
    (hword₃ : d₃.toWord = w.toWord ++ e₃.toWord)
    (hfree₁ : IsPowerFreeModulo n r 15 e₁)
    (hfree₂ : IsPowerFreeModulo n r 15 d₂)
    (hfree₃ : IsPowerFreeModulo n r 15 d₃)
    (hrel : d₁ * d₂ * d₃⁻¹ ∈ Subgroup.normalClosure (⋃ i ≤ r, relators n i)) :
    IsCanonicalTriangle n r e₁ d₂ e₃ := by
  have hd₁ : d₁ = w * e₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword₁
  have hd₃ : d₃ = w * e₃ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword₃
  have he₃ : IsPowerFreeModulo n r 15 e₃ := hfree₃.of_infix
    (by rw [hword₃]; exact List.infix_append_right)
  apply (isCanonicalTriangle_iff n r _ _ _).mpr
  refine ⟨hfree₁, hfree₂, he₃, ?_⟩
  apply (TriangleFolding.fold_left_mem_iff _ w e₁ d₂ e₃).mp
  simpa only [← hd₁, ← hd₃] using hrel

end BurnsideX.Proof
