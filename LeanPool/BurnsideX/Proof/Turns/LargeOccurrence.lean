/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.UniqueMaximal

/-!
# Selecting a large maximal rank occurrence

A sufficiently long fractional occurrence determines the period length of
every maximal prolongation. Thus maximizing its literal interval preserves
the actual fractional-measure threshold, despite changing the aligned period.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A rank power exceeding a threshold at least sixteen lies in a maximal
occurrence exceeding the same threshold. Only already constructed smaller
ranks are used to align periods; no canonical ambient-word hypothesis is needed. -/
theorem HasLargeRankPower.exists_maximal_occurrence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (μ : ℚ) (hμ : 16 ≤ μ) (A : FreeGroup (Fin m))
    (hlarge : HasLargeRankPower n r μ A) :
    ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
      IsMaximalRankOccurrence n r A L u R ∧ a ^ n ∈ relators n r ∧
        u <+: (List.replicate K a.toWord).flatten ∧
          μ * (a.toWord.length : ℚ) < (u.length : ℚ) := by
  obtain ⟨a, _, _, ha, k, u, hupower, huA, hmeasure⟩ :=
    (hasLargeRankPower_iff n r μ A).mp hlarge
  have h16q : (16 : ℚ) * (a.toWord.length : ℚ) < (u.length : ℚ) :=
    (mul_le_mul_of_nonneg_right hμ (Nat.cast_nonneg _)).trans_lt hmeasure
  have h16 : 16 * a.toWord.length ≤ u.length := by
    exact_mod_cast h16q.le
  obtain ⟨b, N, hb, hblen, hub⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev a ha u k hupower
  obtain ⟨L, R, hword⟩ := huA
  obtain ⟨L', v, R', hmax, hleft, hright⟩ := exists_maximalRankOccurrence_containing
    n r hr A L u R hword.symm ⟨b, N, hb, hub⟩
  have hmaxword := ((isMaximalRankOccurrence_iff n r A L' v R').mp hmax).2.1
  have hsub : u <:+: v := by
    have hp : L <+: A.toWord := ⟨u ++ R, by simpa only [List.append_assoc] using hword⟩
    have hp' : L' <+: A.toWord := ⟨v ++ R', by simpa only [List.append_assoc] using hmaxword.symm⟩
    obtain ⟨P, hP⟩ := List.prefix_of_prefix_length_le hp' hp hleft
    have htail : P ++ u ++ R = v ++ R' := by
      apply List.append_cancel_left (as := L')
      simpa only [← hP, List.append_assoc] using hword.trans hmaxword
    have hPlen := congrArg List.length hP
    simp only [List.length_append] at hPlen
    have hPu : P ++ u <+: v ++ R' := ⟨R, htail⟩
    have hPuv := List.prefix_of_prefix_length_le hPu (List.prefix_append v R')
      (by simp only [List.length_append]; omega)
    exact List.infix_append_right.trans hPuv.isInfix
  obtain ⟨c, M, hc, hvc, hclen⟩ := hmax.exists_period_length_eq_of_long_infix
    m n hm hn hbound r hprev A L' v R' b hb u N hub (by rwa [hblen]) hsub
  refine ⟨L', v, R', c, M, hmax, hc, hvc, ?_⟩
  rw [hclen, hblen]
  exact hmeasure.trans_le (Nat.cast_le.mpr hsub.length_le)

end BurnsideX.Proof
