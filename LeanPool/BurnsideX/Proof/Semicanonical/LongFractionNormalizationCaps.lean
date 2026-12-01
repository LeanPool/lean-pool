/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.NormalizedFactorCaps
public import LeanPool.BurnsideX.Proof.Relators.Nesting

/-! # Actual correcting caps of a long aligned current-relator fraction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long aligned fragment fits inside a canonical periodic context. Its
ending correction cannot cover fifteen periods of that SAME new root. The
two prefix/suffix corrections therefore leave a factor of the original U. -/
theorem exists_long_current_fraction_normalized_caps (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (a U : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : U.toWord <+: (List.replicate K a.toWord).flatten)
    (hlong : 15 * a.toWord.length ≤ U.toWord.length) :
    ∃ D P E : FreeGroup (Fin m),
      (rankCanonicalForm n (s - 1) U).toWord = D.toWord ++ P.toWord ++ E.toWord ∧
      P.toWord <:+: U.toWord ∧ IsPowerFreeModulo n (s - 1) 15 D ∧
        IsPowerFreeModulo n (s - 1) 15 E := by
  have hroot := root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha
  have hnot := relator_not_mem_earlier_of_definition n s (by omega) (by omega) (a ^ n) ha
  have hcyc := cyclicallyCanonical_of_pow_mem_relators n s (by omega) (by omega) a ha
  obtain ⟨_, hocc, _⟩ :=
    (isCyclicallyCanonical_pos_iff n (s - 1) (by omega) a).mp hcyc
  obtain ⟨W, hW, L, T, hWT⟩ := exists_canonical_with_power m n hm hn hbound
    (s - 1) (hprev (s - 1) le_rfl) a hroot.1 hroot.2 hnot hocc
      (max 15 K) (le_max_left _ _)
  have huW := hu.trans (flatten_replicate_prefix a.toWord (le_max_right 15 K))
  obtain ⟨V, hV⟩ := huW
  have hwordW : W.toWord = (L ++ U.toWord) ++ (V ++ T) := by
    rw [← hWT, ← hV]
    simp only [List.append_assoc]
  have hred : FreeGroup.IsReduced ((L ++ U.toWord) ++ (V ++ T)) := by
    rw [← hwordW]
    exact FreeGroup.isReduced_toWord
  let A := FreeGroup.mk (L ++ U.toWord)
  have hAword : A.toWord = L ++ U.toWord := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append]
  have hApre : A.toWord <+: W.toWord := ⟨V ++ T, by rw [hAword]; exact hwordW.symm⟩
  obtain ⟨p, e₁, e₃, htri, hin, hout⟩ :=
    (hprev (s - 1) le_rfl).prefix_triangle W hW A hApre
  have hmarker : (List.replicate 15 a.toWord).flatten <+: U.toWord := by
    apply List.prefix_of_prefix_length_le
      (flatten_replicate_prefix a.toWord (by omega : 15 ≤ K + 15))
      (hu.trans (flatten_replicate_prefix a.toWord (by omega : K ≤ K + 15)))
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id] using hlong
  have hsize : e₁.toWord.length ≤ U.toWord.length := by
    by_contra htoo
    have heA : e₁.toWord <:+ A.toWord := ⟨p.toWord, hin.symm⟩
    have huA : U.toWord <:+ A.toWord := ⟨L, hAword.symm⟩
    have hue := List.suffix_of_suffix_length_le huA heA (by omega)
    exact (isPowerFreeModulo_iff n (s - 1) 15 e₁).mp htri.free.1 a hroot.1 hnot
      (hmarker.isInfix.trans hue.isInfix)
  exact exists_normalized_factor_caps_of_short_ending_cut n (s - 1) hprev
    A U p e₁ e₃ L hAword htri hin hout hsize

end BurnsideX.Proof
