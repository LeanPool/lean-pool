/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementBounds
public import LeanPool.BurnsideX.Proof.Semicanonical.FirstAfter
public import LeanPool.BurnsideX.Proof.Semicanonical.BoundedTurn
public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementBarrier
public import LeanPool.BurnsideX.Proof.Turns.Measured

/-! # Constructing the next step of the finite refinement scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Every nonterminal scan state has an actual next turn satisfying the
same invariant and strictly shortening the unchanged right tail. -/
theorem exists_semicanonical_refinement_step (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ κ : ℚ) (hθ : (n : ℚ) / 2 + 15 ≤ θ) (hband : θ + 31 ≤ κ)
    (hκmax : κ ≤ (n : ℚ) - 108) (hκhi : κ + 31 ≤ (n - 46 : ℕ))
    (A : FreeGroup (Fin m)) (P X v Y S M z T : List (Fin m × Bool))
    (a b : FreeGroup (Fin m))
    (h : SemicanonicalRefinementHypotheses m n r θ κ A P X v Y S M z T a b)
    (hbad : HasLargeRankPower n r (θ + 31) A) :
    ∃ B : FreeGroup (Fin m), ∃ P' X' v' Y' S' M' z' T' : List (Fin m × Bool),
    ∃ a' b' : FreeGroup (Fin m),
      SemicanonicalRefinementHypotheses m n r θ κ B P' X' v' Y' S' M' z' T' a' b' ∧
      IsRankTurnAtLeast n r θ A B ∧ S'.length < S.length := by
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hθ47 : (47 : ℚ) ≤ θ := by linarith only [hnQ, hθ]
  have hθ16 : (16 : ℚ) ≤ θ := (by norm_num : (16 : ℚ) ≤ 47).trans hθ47
  have hθκ : θ ≤ κ := by linarith only [hband]
  obtain ⟨Kold, hseedOld⟩ := h.seed_fractional
  obtain ⟨Iold, hcompOld⟩ := h.fractional
  have hmaxWord := ((isMaximalRankOccurrence_iff n r A M z T).mp h.maximal).2.1
  have hprefixReduced : FreeGroup.IsReduced (M ++ z) := by
    have hred : FreeGroup.IsReduced ((M ++ z) ++ T) := by rw [← hmaxWord]; exact
        FreeGroup.isReduced_toWord
    exact hred.left_of_append
  have hprefixWord : (FreeGroup.mk (M ++ z)).toWord = M ++ z := by
    rw [FreeGroup.toWord_mk, hprefixReduced.reduce_eq]
  obtain ⟨Lₜ, uₜ, Rₜ, c, Kₜ, hmaxTurn, hc, hperiodTurn, hlargeTurn, hafter, hleft, hfirst⟩ :=
    exists_first_large_occurrence_after_bounded_prefix m n hm hn hbound r hr hprev θ (θ + 31) hθ16
      (by linarith) A (FreeGroup.mk (M ++ z)) M z T h.maximal hprefixWord h.passed hbad
  have hturnLong : 47 * c.toWord.length ≤ uₜ.length := by
    have hq := (mul_le_mul_of_nonneg_right hθ47 (Nat.cast_nonneg c.toWord.length)).trans
        hlargeTurn.le
    exact_mod_cast hq
  obtain ⟨hRtail, hRlength⟩ := right_context_strict_suffix_after_retained_middle m n hm hn hbound
      r hr hprev
    A P X v Y S Lₜ uₜ Rₜ M z T h.word hmaxTurn h.maximal hafter a c b h.seed_relator hc h.relator
    Kold Kₜ Iold hseedOld hperiodTurn hcompOld h.seed_long hturnLong h.seed_start h.seed_end
        h.left_free h.right_free
  have hleftκ : ¬HasLargeRankPower n r κ (FreeGroup.mk Lₜ) := fun hx => hleft (hx.mono_threshold
      hband)
  have hrightκ : ¬HasLargeRankPower n r κ (FreeGroup.mk Rₜ) := by
    apply not_hasLargeRankPower_of_infix h.tail_bounded
    have hSred : FreeGroup.IsReduced S := by
      have hred : FreeGroup.IsReduced ((P ++ X ++ v ++ Y) ++ S) := by rw [← h.word]; exact
          FreeGroup.isReduced_toWord
      exact hred.right_of_append
    rw [FreeGroup.toWord_mk, FreeGroup.toWord_mk, hmaxTurn.reduced_parts.2.2.reduce_eq,
        hSred.reduce_eq]
    exact hRtail.isInfix
  have hturnUpper := hmaxTurn.length_le_of_not_hasLargeRankPower n r (by omega) hr (κ + 31)
    A Lₜ uₜ Rₜ c hc Kₜ hperiodTurn h.bounded
  have hturnHi : uₜ.length ≤ (n - 46) * c.toWord.length := by
    have hq := hturnUpper.trans (mul_le_mul_of_nonneg_right hκhi (Nat.cast_nonneg c.toWord.length))
    exact_mod_cast hq
  obtain ⟨B, M', z', T', b', I', hturn, hforward, hboundedB, hmaxComp, hb', hcompPeriod, hblen,
      hcompLower, hcompUpper, hinverse, _, hgeometry⟩ :=
    exists_bounded_long_rank_turn m n hm hn hbound r hr hprev κ θ hθ hθκ A c h.canonical hc
      Lₜ uₜ Rₜ Kₜ hmaxTurn hperiodTurn hleftκ hrightκ hlargeTurn.le hturnHi
  obtain ⟨P', X', v', Y', S', a', K', hwordB, hP', hS', htailBound, ha', hseedPeriod,
      hseedLong, hstart, hend, hX', hY'⟩ := hgeometry
  obtain ⟨hcompLong, hcompShort⟩ := refinement_complement_bounds n c.toWord.length uₜ.length
      z'.length
    hbound θ κ hθ hκmax hturnUpper hcompLower hcompUpper
  have hcompLong' : 47 * b'.toWord.length ≤ z'.length := by simpa only [hblen] using hcompLong
  have hcompShort' : (z'.length : ℚ) ≤ θ * b'.toWord.length := by simpa only [hblen] using
      hcompShort.le
  have hcompHi : z'.length ≤ (n - 46) * b'.toWord.length := by
    have hθHi : θ ≤ ((n - 46 : ℕ) : ℚ) := hθκ.trans ((by linarith : κ ≤ κ + 31).trans hκhi)
    have hq := hcompShort'.trans (mul_le_mul_of_nonneg_right hθHi (Nat.cast_nonneg
        b'.toWord.length))
    exact_mod_cast hq
  have hpassedB := not_hasLargeRankPower_in_refinement_prefix_after_barrier m n hm hn hbound r hr
      hprev
    θ hθ16 A B (FreeGroup.mk (M ++ z)) c a' b' b h.canonical (hturn.mem_canonicalWords (hprev (r -
        1) le_rfl))
    Lₜ uₜ Rₜ M z T P' X' v' Y' S' M' z' T' Kₜ K' I' Iold hc ha' hb' h.relator
    hmaxTurn hperiodTurn (by omega) (hturnHi.trans (Nat.mul_le_mul_right c.toWord.length
        (by omega))) hforward
    h.maximal hcompOld h.long h.short hafter hprefixWord h.passed hfirst hwordB hP' hseedPeriod
        hseedLong
    hmaxComp hcompPeriod (by omega) hcompHi hcompShort' hstart hend hinverse hX' hY'
  have hmeasured : IsRankTurnAtLeast n r θ A B := (isRankTurnAtLeast_iff n r θ A B).mpr
    ⟨h.canonical, Lₜ, uₜ, Rₜ, c, Kₜ, hmaxTurn, hc, hperiodTurn, hlargeTurn.le, hforward⟩
  refine ⟨B, P', X', v', Y', S', M', z', T', a', b', ?_, hmeasured, hS'.length_le.trans_lt hRlength⟩
  exact {
    canonical := hturn.mem_canonicalWords (hprev (r - 1) le_rfl)
    bounded := hboundedB
    word := hwordB
    tail_bounded := htailBound
    seed_relator := ha'
    seed_fractional := ⟨K', hseedPeriod⟩
    seed_long := hseedLong
    maximal := hmaxComp
    relator := hb'
    fractional := ⟨I', hcompPeriod⟩
    long := hcompLong'
    short := hcompShort'
    seed_start := hstart
    seed_end := hend
    passed := hpassedB
    left_free := hX'
    right_free := hY' }

end BurnsideX.Proof
