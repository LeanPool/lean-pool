/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.OneLetterFreeness
public import LeanPool.BurnsideX.Proof.Relators.Stability

/-!
# Suffix one-letter freeness from bounded earlier-stage laws

Inverting the suffix problem uses only the previously constructed canonical
rank and separately proved inverse stability of the new relator rank. It does
not assume a new-rank canonical interface to prove that interface.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Inversion of power-freeness requires only inverse stability of the relator
sets through the specified rank, not an entire realized rank interface. -/
theorem IsPowerFreeModulo.inv_of_relators_inv {m n r exponent : ℕ}
    {x : FreeGroup (Fin m)} (hx : IsPowerFreeModulo n r exponent x)
    (hrel : ∀ i, i ≤ r → ∀ a ∈ relators (m := m) n i, a⁻¹ ∈ relators n i) :
    IsPowerFreeModulo n r exponent x⁻¹ := by
  apply (isPowerFreeModulo_iff n r exponent x⁻¹).mpr
  intro a ha hnot hsub
  have hsubinv : (List.replicate exponent a⁻¹.toWord).flatten <:+: x.toWord := by
    simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv,
      FreeGroup.invRev_invRev] using invRev_isInfix hsub
  have hnotinv : a⁻¹ ^ n ∉ (⋃ i ≤ r, relators n i) := by
    intro hinv
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hinv
    obtain ⟨hir, hai⟩ := Set.mem_iUnion.mp hi
    have hback := hrel i hir (a⁻¹ ^ n) hai
    rw [inv_pow, inv_inv] at hback
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hir, hback⟩⟩)
  exact (isPowerFreeModulo_iff n r exponent x).mp hx a⁻¹ ha.inv hnotinv hsubinv

/-- At r ≥ 3, adjoining a last letter preserves the required next-rank
freeness inside a previous-rank canonical ambient word. Only earlier-stage
canonical laws and independently proved new-rank relator stability are used. -/
theorem isPowerFreeModulo_append_singleton_of_core (m n : ℕ) (hm : 2 ≤ m)
    (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 3 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ j, j ≤ r - 1 → RankCoreHypotheses m n j triangles)
    (A E D : FreeGroup (Fin m)) (c : Fin m × Bool)
    (hA : A ∈ canonicalWords n (r - 1))
    (hword : D.toWord = E.toWord ++ [c]) (hsub : D.toWord <:+: A.toWord)
    (hfree : IsPowerFreeModulo n (r - 1) 15 E) : IsPowerFreeModulo n r 15 D := by
  have hAinv := canonicalWords_inv (hprev (r - 1) le_rfl) A hA
  have hwordinv : D⁻¹.toWord = (c.1, !c.2) :: E⁻¹.toWord := by
    rw [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, ← FreeGroup.toWord_inv E]
    rfl
  have hsubinv : D⁻¹.toWord <:+: A⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isInfix hsub
  have hEfree := hfree.inv_of_relators_inv
    (fun i hi a ha => (hprev i hi).rel_inv a ha)
  have hDfree := isPowerFreeModulo_cons_of_core m n hm hn hbound r hr
    (hprev (r - 1) le_rfl) A⁻¹ E⁻¹ D⁻¹ (c.1, !c.2) hAinv hwordinv hsubinv hEfree
  have hrel : ∀ i, i ≤ r → ∀ a ∈ relators (m := m) n i, a⁻¹ ∈ relators n i := by
    intro i hir a ha
    by_cases hi : i = r
    · subst i
      exact relators_inv_of_core n r (by omega) (by omega) hprev a ha
    · exact (hprev i (by omega)).rel_inv a ha
  simpa only [inv_inv] using hDfree.inv_of_relators_inv hrel

end BurnsideX.Proof
