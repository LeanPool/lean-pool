/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Relators.Nesting
public import LeanPool.BurnsideX.ART.Word.ConstantRuns

/-!
# One-letter bounds at higher-rank protected triangle boundaries

The ambient canonical word is retained explicitly. This is the context present
in the paper's folding construction, not a claim about arbitrary free words.
The exceptional rank-two case is handled separately by rank-one side provenance.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- At r ≥ 3, adjoining the supplied first letter preserves the required
freeness when the result remains a subword of an earlier-rank canonical word.
The canonical ambient supplies the cyclic-canonical hypothesis for nesting. -/
theorem isPowerFreeModulo_cons_of_core (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 3 ≤ r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n (r - 1) triangles)
    (A E D : FreeGroup (Fin m)) (c : Fin m × Bool)
    (hA : A ∈ canonicalWords n (r - 1))
    (hword : D.toWord = c :: E.toWord) (hsub : D.toWord <:+: A.toWord)
    (hfree : IsPowerFreeModulo n (r - 1) 15 E) : IsPowerFreeModulo n r 15 D := by
  apply (isPowerFreeModulo_iff n r 15 D).mpr
  intro a ha hnot hpower
  have hnotprev : a ^ n ∉ (⋃ i ≤ r - 1, relators n i) := by
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hir, hrel⟩ := Set.mem_iUnion.mp hi
    exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨by omega, hrel⟩⟩)
  have hcan := isCyclicallyCanonical_of_power_occurrence a ha hnotprev
    ⟨A, hA, hpower.trans hsub⟩
  obtain ⟨b, hb, _, hrel, hba⟩ := exists_rank_relator_cyclicPowerSubword
    m n hm hn hbound r hr hcore a ha hcan hnot
  have hthree : a.toWord ++ a.toWord ++ a.toWord <:+: c :: E.toWord := by
    have hp := flatten_replicate_prefix a.toWord (show 3 ≤ 15 by omega)
    have heq : (List.replicate 3 a.toWord).flatten =
        a.toWord ++ a.toWord ++ a.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil, List.append_assoc]
    rw [heq] at hp
    rw [hword] at hpower
    exact hp.isInfix.trans hpower
  have hdouble := infix_double_of_infix_triple_cons a.toWord E.toWord c
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) hthree
  have hbpower := hba.power_isInfix_double.trans hdouble
  have hbnot := relator_not_mem_earlier_of_definition n r (by omega) (by omega) (b ^ n) hrel
  exact (isPowerFreeModulo_iff n (r - 1) 15 E).mp hfree b hb hbnot hbpower

end BurnsideX.Proof
