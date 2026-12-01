/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LargeOccurrence
public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection
public import Mathlib.Tactic.Linarith

/-! # A large trace in a passed prefix has an earlier maximal occurrence -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A large trace before the end of a θ-bounded maximal occurrence extends
to a large maximal occurrence starting strictly earlier in the full word. -/
theorem exists_earlier_maximal_occurrence_of_large_prefix (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ : ℚ) (hθ : 16 ≤ θ) (B H c : FreeGroup (Fin m))
    (L₀ v₀ R₀ : List (Fin m × Bool)) (hc : c ^ n ∈ relators n r) (I : ℕ)
    (hmax₀ : IsMaximalRankOccurrence n r B L₀ v₀ R₀)
    (hv₀ : v₀ <+: (List.replicate I c.toWord).flatten)
    (hcentral : (v₀.length : ℚ) ≤ θ * c.toWord.length)
    (hH : H.toWord = L₀ ++ v₀) (hlarge : HasLargeRankPower n r (θ + 31) H) :
    ∃ L u R : List (Fin m × Bool), ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsMaximalRankOccurrence n r B L u R ∧ b ^ n ∈ relators n r ∧
      u <+: (List.replicate J b.toWord).flatten ∧
      (θ + 31) * b.toWord.length < (u.length : ℚ) ∧ L.length < L₀.length := by
  obtain ⟨N, x, U, d, K, hxMax, hd, hx, hmeasure⟩ := hlarge.exists_maximal_occurrence
    m n hm hn hbound r hr hprev (θ + 31) (by linarith) H
  have hxlong : 16 * d.toWord.length ≤ x.length := by
    have hq := (mul_le_mul_of_nonneg_right (by linarith : (16 : ℚ) ≤ θ + 31) (Nat.cast_nonneg
        d.toWord.length)).trans hmeasure.le
    exact_mod_cast hq
  have hHword := ((isMaximalRankOccurrence_iff n r H N x U).mp hxMax).2.1
  have hBword := ((isMaximalRankOccurrence_iff n r B L₀ v₀ R₀).mp hmax₀).2.1
  have htrace : B.toWord = N ++ x ++ (U ++ R₀) := by
    rw [← hH, hHword] at hBword
    simpa only [List.append_assoc] using hBword
  obtain ⟨L, u, R, b, J, hmax, hb, hu, hblen, hleft, hright, hxu⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
      B N x (U ++ R₀) htrace d hd K hx hxlong
  have hnewLarge : (θ + 31) * b.toWord.length < (u.length : ℚ) := by
    rw [hblen]
    exact hmeasure.trans_le (Nat.cast_le.mpr hxu.length_le)
  have hprefixLen := congrArg List.length (hHword.symm.trans hH)
  simp only [List.length_append] at hprefixLen
  have hne : ¬(L = L₀ ∧ u = v₀ ∧ R = R₀) := by
    intro heq
    have hxv₀ : x <:+: v₀ := by simpa only [heq.2.1] using hxu
    have hclen := rank_period_length_eq_of_long_overlap m n hm hn hbound r hr hprev d c hd hc
      x K I hx (hxv₀.trans hv₀.isInfix) hxlong
    have hsmall : (x.length : ℚ) ≤ θ * d.toWord.length :=
      (Nat.cast_le.mpr hxv₀.length_le).trans (by simpa only [hclen] using hcentral)
    have hdnonneg : (0 : ℚ) ≤ d.toWord.length := Nat.cast_nonneg _
    rw [add_mul] at hmeasure
    linarith only [hmeasure, hsmall, hdnonneg]
  have hmeet := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev
    B L u R L₀ v₀ R₀ hmax hmax₀ hne b c hb hc J I hu hv₀).1
  rw [hblen] at hmeet
  exact ⟨L, u, R, b, J, hmax, hb, hu, hnewLarge, by omega⟩

end BurnsideX.Proof
