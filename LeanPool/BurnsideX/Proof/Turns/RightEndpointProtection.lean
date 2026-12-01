/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Alignment
public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions
public import LeanPool.BurnsideX.ART.Word.PeriodGluing
public import LeanPool.BurnsideX.ART.Word.OccurrenceContainment

/-! # A long retained old suffix protects the unchanged right endpoint -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- An occurrence containing a long retained suffix of the old maximal word
cannot cross both outside cuts and extend into the old right context. Such an
extension would glue to a forbidden one-letter extension of the old word. -/
theorem not_cross_both_cuts_of_long_old_suffix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R P X t M v S : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hwordB : B.toWord = P ++ X ++ t ++ R)
    (hocc : B.toWord = M ++ v ++ S)
    (a b : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (K J : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (htsuffix : t <:+ u) (htlong : 16 * a.toWord.length ≤ t.length)
    (hleft : M.length < P.length)
    (hright : P.length + X.length + t.length < M.length + v.length) : False := by
  have hane : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr hane
  have htotal := congrArg List.length (hwordB.symm.trans hocc)
  simp only [List.length_append] at htotal
  have hRne : R ≠ [] := by
    intro hz
    have hzero : R.length = 0 := by rw [hz]; rfl
    omega
  obtain ⟨c, R', hR⟩ := List.exists_cons_of_ne_nil hRne
  have hseedword : B.toWord = (P ++ X) ++ (t ++ [c]) ++ R' := by
    simpa only [hR, List.append_assoc, List.singleton_append] using hwordB
  have hseed : t ++ [c] <:+: v := isInfix_of_literal_interval_containment B.toWord
    (P ++ X) (t ++ [c]) R' M v S hseedword hocc
      (by simp only [List.length_append]; omega)
      (by simp only [List.length_append, List.length_singleton]; omega)
  have htin : t <:+: (List.replicate K a.toWord).flatten := htsuffix.isInfix.trans hu.isInfix
  obtain ⟨d, N, hd, hdlen, htd⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev a ha t K
      htin
  have htinnew : t <:+: (List.replicate J b.toWord).flatten :=
    (show t <:+: t ++ [c] from List.infix_append_left).trans (hseed.trans hv.isInfix)
  have hblen : b.toWord.length = a.toWord.length :=
    (rank_period_length_eq_of_long_overlap m n hm hn hbound r hr hprev d b hd hb t N J
      htd htinnew (by simpa only [hdlen] using htlong)).trans hdlen
  have hsecond : List.HasPeriod (t ++ [c]) a.toWord.length := by
    have h := (hasPeriod_flatten_replicate b.toWord J).infix (hseed.trans hv.isInfix)
    simpa only [hblen] using h
  have hulen := htsuffix.length_le
  obtain ⟨H, hH⟩ := htsuffix
  have hfirst : List.HasPeriod (H ++ t) a.toWord.length := by
    simpa only [hH] using (hasPeriod_flatten_replicate a.toWord K).infix hu.isInfix
  have hall := hasPeriod_append_of_overlap H t [c] a.toWord.length hfirst hsecond (by omega)
  have hperiod : List.HasPeriod (u ++ [c]) a.toWord.length := by simpa only [hH] using hall
  have hK : 1 ≤ K := by
    have hsize := hu.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id] at hsize
    by_contra hz
    have hzero : K = 0 := by omega
    rw [hzero, zero_mul] at hsize
    omega
  have hrootPrefix : a.toWord <+: (List.replicate K a.toWord).flatten := by
    simpa only [List.replicate_one, List.flatten_singleton] using flatten_replicate_prefix
        a.toWord hK
  have haPrefix : a.toWord <+: u := List.prefix_of_prefix_length_le hrootPrefix hu (by omega)
  obtain ⟨N', hnew⟩ := exists_replicate_prefix_of_hasPeriod a.toWord (u ++ [c]) hane
    (haPrefix.trans (List.prefix_append _ _)) hperiod
  exact hmax.not_extend_right a N' ha c hnew R' hR

end BurnsideX.Proof
