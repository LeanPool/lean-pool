/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerCapLocalization
public import LeanPool.BurnsideX.Proof.Rank.PowerOccurrenceTransport
public import LeanPool.BurnsideX.Proof.Semicanonical.CorrectingCapBounds

/-! # The selected endpoint estimate for a bounded periodic family -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble the cap estimate used in `prop:IH 18`. These are the actual
coherent caps of old canonical powers, including their free ends and literal
boundary equations. For a sufficiently long middle, a next-rank occurrence
can gain at most fifteen periods at a fixed endpoint. -/
theorem exists_rank_power_boundary_semicanonical_bound (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (hleft : ∃ D : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
      IsPowerFreeModulo n r 15 D ∧ v <:+ (List.replicate 15 a.toWord).flatten ∧
        L.toWord = D.toWord ++ v)
    (hright : ∃ E : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
      IsPowerFreeModulo n r 15 E ∧ v <+: (List.replicate 15 a.toWord).flatten ∧
        R.toWord = v ++ E.toWord)
    (hshape : ∀ M, 60 ≤ M → (rankCanonicalForm n r (a ^ M)).toWord =
      L.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ R.toWord)
    (hraw : ∀ M : ℕ, 1 ≤ M →
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (a ^ M)) :
    ∃ Nbase : ℕ, 30 ≤ Nbase ∧ ∀ N, Nbase ≤ N →
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L * a ^ N * R) := by
  obtain ⟨D, v, hD, hv, hL⟩ := hleft
  obtain ⟨E, w, hE, hw, hR⟩ := hright
  obtain ⟨Nbase, hbase, hlocal⟩ := exists_rank_power_one_cap_trace_localization
    m n hm hn hbound r hr triangles hprev a L R D E v w ha hacyc hnot
      hD hE hv hw hL hR hshape
  refine ⟨Nbase, hbase, ?_⟩
  intro N hN
  let middle := v ++ (List.replicate N a.toWord).flatten ++ w
  have hword : (L * a ^ N * R).toWord = D.toWord ++ middle ++ E.toWord := by
    have hcanword := hshape (N + 30) (by omega)
    simp only [Nat.add_sub_cancel] at hcanword
    have hgroup : rankCanonicalForm n r (a ^ (N + 30)) = L * a ^ N * R := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
        congrArg FreeGroup.mk hcanword
    rw [← hgroup, hcanword, hL, hR]
    simp only [middle, List.append_assoc]
  have hred : FreeGroup.IsReduced (D.toWord ++ middle ++ E.toWord) := by
    rw [← hword]
    exact FreeGroup.isReduced_toWord
  have hredR : FreeGroup.IsReduced (middle ++ E.toWord) := by
    have h : FreeGroup.IsReduced (D.toWord ++ (middle ++ E.toWord)) := by
      simpa only [List.append_assoc] using hred
    exact h.right_of_append
  let P := FreeGroup.mk middle
  let BL := FreeGroup.mk (D.toWord ++ middle)
  let BR := FreeGroup.mk (middle ++ E.toWord)
  have hPword : P.toWord = middle := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append.right_of_append]
  have hBL : BL.toWord = D.toWord ++ middle := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append]
  have hBR : BR.toWord = middle ++ E.toWord := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hredR]
  have hmiddle : middle <:+: (a ^ (N + 30)).toWord := by
    rw [word_pow_of_cyclicallyReduced a hacyc]
    obtain ⟨P₀, hP₀⟩ := hv
    obtain ⟨R₀, hR₀⟩ := hw
    refine ⟨P₀, R₀, ?_⟩
    calc
      P₀ ++ middle ++ R₀ = (P₀ ++ v) ++ (List.replicate N a.toWord).flatten ++ (w ++ R₀) := by
        simp only [middle, List.append_assoc]
      _ = (List.replicate 15 a.toWord).flatten ++ (List.replicate N a.toWord).flatten ++
          (List.replicate 15 a.toWord).flatten := by rw [hP₀, hR₀]
      _ = _ := by
        rw [← List.flatten_append, ← List.replicate_add, ← List.flatten_append,
            ← List.replicate_add]
        rw [show 15 + N + 15 = N + 30 by omega]
  have hP : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) P := by
    intro h
    exact hraw (N + 30) (by omega) (h.of_toWord_infix (by rw [hPword]; exact hmiddle))
  have hprevCore : ∀ i, i ≤ r + 1 - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hleftBound := not_hasLargeRankPower_powerFreeModulo_cap_append m n hm hn hbound
    (r + 1) (by omega) hprevCore ((n : ℚ) - 138) D P BL (by rw [hBL, hPword]) hP
      (by simpa only [Nat.add_sub_cancel] using hD)
  have hrightBound := not_hasLargeRankPower_append_powerFreeModulo_cap m n hm hn hbound
    (r + 1) (by omega) hprevCore ((n : ℚ) - 138) P E BR (by rw [hBR, hPword]) hP
      (by simpa only [Nat.add_sub_cancel] using hE)
  have hleftBound' : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) BL := by
    simpa only [show (n : ℚ) - 138 + 15 = (n : ℚ) - 123 by ring] using hleftBound
  have hrightBound' : ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) BR := by
    simpa only [show (n : ℚ) - 138 + 15 = (n : ℚ) - 123 by ring] using hrightBound
  intro hlarge
  obtain ⟨b, hb, hbcyc, hbn, K, u, hperiod, hu, hmeasure⟩ :=
    (hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 123) (L * a ^ N * R)).mp hlarge
  rw [hword] at hu
  rcases hlocal N hN b hb hbcyc hbn K u hperiod hmeasure hu with hleftTrace | hrightTrace
  · apply hleftBound'
    apply (hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 123) BL).mpr
    exact ⟨b, hb, hbcyc, hbn, K, u, hperiod, by rw [hBL]; exact hleftTrace, hmeasure⟩
  · apply hrightBound'
    apply (hasLargeRankPower_iff n (r + 1) ((n : ℚ) - 123) BR).mpr
    exact ⟨b, hb, hbcyc, hbn, K, u, hperiod, by rw [hBR]; exact hrightTrace, hmeasure⟩

end BurnsideX.Proof
