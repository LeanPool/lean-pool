/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LongPrefixMaximality

/-! # A long cropped prefix at the same actual preceding letter -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long initial part of an actual maximal occurrence has a maximal
right extension at the prescribed new START and with the same aligned root.
Only the preceding letter is matched; the two whole prefixes may differ. -/
theorem exists_maximal_rank_occurrence_of_long_prefix_at_same_left_letter (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (L u R v M S : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten) (hprefix : v <+: u)
    (hlong : 16 * a.toWord.length ≤ v.length)
    (hLast : L.getLast? = M.getLast?) (hwordB : B.toWord = M ++ v ++ S) :
    ∃ w T : List (Fin m × Bool), ∃ J : ℕ,
      IsMaximalRankOccurrence n r B M w T ∧
        w <+: (List.replicate J a.toWord).flatten ∧ v <+: w := by
  have hv := hprefix.trans hu
  obtain ⟨M', w, T, hnew, hstart, hend⟩ :=
    exists_maximalRankOccurrence_containing n r hr B M v S hwordB ⟨a, K, ha, hv⟩
  have hnewword := ((isMaximalRankOccurrence_iff n r B M' w T).mp hnew).2.1
  obtain ⟨s, t, hM, _, hw⟩ := exists_pieces_of_literal_interval_containment
    B.toWord M v S M' w T hwordB hnewword hstart hend
  obtain ⟨b, J, hb, hperiod⟩ :=
    ((isMaximalRankOccurrence_iff n r B M' w T).mp hnew).2.2.1
  have hs : s = [] := by
    by_contra hne
    obtain ⟨s₀, c, hsword⟩ : ∃ s₀ : List (Fin m × Bool), ∃ c, s = s₀ ++ [c] := by
      induction s using List.reverseRecOn with
      | nil => exact False.elim (hne rfl)
      | append_singleton s c _ => exact ⟨s, c, rfl⟩
    have hcv : c :: v <:+: w := ⟨s₀, t, by
      simp only [hw, hsword, List.append_assoc, List.singleton_append]⟩
    obtain ⟨b', J', hb', _, hcvPeriod⟩ := exists_aligned_rank_period
      m n hm hn hbound r hr hprev b hb (c :: v) J (hcv.trans hperiod.isInfix)
    have hlastM : M.getLast? = some c := by
      rw [hM, hsword, ← List.append_assoc,
        List.getLast?_append_of_ne_nil _ (by simp : [c] ≠ []), List.getLast?_singleton]
    obtain ⟨L₀, hL₀⟩ := List.getLast?_eq_some_iff.mp (hLast.trans hlastM)
    exact hmax.not_extend_left_long_prefix m n hm hn hbound r hr hprev A L u R v
      a ha K hu hprefix hlong c L₀ hL₀ b' J' hb' hcvPeriod
  have hMM : M' = M := by simpa only [hs, List.append_nil] using hM.symm
  subst M'
  have hvw : v <+: w := ⟨t, by simpa only [hs, List.nil_append] using hw.symm⟩
  have hab := eq_of_aligned_rank_periods_long n r (by omega) hr a b ha hb v K J hv
    (hvw.trans hperiod) hlong
  subst b
  exact ⟨w, T, J, hnew, hperiod, hvw⟩

end BurnsideX.Proof
