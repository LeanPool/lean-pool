/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.EndpointExtensions
public import LeanPool.BurnsideX.Proof.Turns.Alignment

/-!
# Maximal occurrences protect the uncancelled seam

The maximal occurrence belongs to the original ambient word.  Its left
endpoint prevents further free cancellation after a common periodic cap is
removed.  Period alignment uses only the bounded earlier-rank hypotheses.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A periodic left context cannot cancel against the inverse of the context
preceding a maximal occurrence.  The period in the one-letter extension may
be a cyclic rotation of the supplied rank-j period. -/
theorem IsMaximalRankOccurrence.isReduced_append_of_periodic_left_context
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (R u T w : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n j A (FreeGroup.invRev R) u T)
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j) (K : ℕ)
    (hperiod : w ++ u <:+: (List.replicate K a.toWord).flatten)
    (hw : FreeGroup.IsReduced w) : FreeGroup.IsReduced (w ++ R) := by
  have hj := ((isMaximalRankOccurrence_iff n j A (FreeGroup.invRev R) u T).mp hmax).1
  have hR : FreeGroup.IsReduced R := by
    apply FreeGroup.isReduced_iff_reduce_eq.mpr
    simpa only [FreeGroup.reduce_invRev, FreeGroup.invRev_invRev] using
      congrArg FreeGroup.invRev hmax.reduced_parts.1.reduce_eq
  induction w using List.reverseRecOn with
  | nil => simpa only [List.nil_append] using hR
  | append_singleton w c _ =>
    cases R with
    | nil => simpa only [List.append_nil] using hw
    | cons b R =>
      have hboundary : b ≠ (c.1, !c.2) := by
        intro hb
        subst b
        have hsub : c :: u <:+: (w ++ [c]) ++ u :=
          ⟨w, [], by simp only [List.append_nil, List.append_assoc, List.singleton_append]⟩
        obtain ⟨d, N, hd, _, hext⟩ := exists_aligned_rank_period
          m n hm hn hbound j hj hprev a ha (c :: u) K (hsub.trans hperiod)
        apply hmax.not_extend_left d N hd c hext (FreeGroup.invRev R)
        rw [FreeGroup.invRev_cons]
        congr 1
        simp only [FreeGroup.invRev, List.map_cons, List.map_nil, List.reverse_cons,
          List.reverse_nil, List.nil_append, Bool.not_not, Prod.mk.eta]
      apply List.isChain_append.mpr
      refine ⟨hw, hR, ?_⟩
      intro x hx y hy hxy
      have hx' : x = c := by
        simpa only [List.getLast?_concat, Option.mem_def, Option.some.injEq] using hx.symm
      have hy' : y = b := by
        simpa only [List.head?_cons, Option.mem_def, Option.some.injEq] using hy.symm
      subst x
      subst y
      by_contra hbool
      exact hboundary (Prod.ext hxy.symm (Bool.eq_not.mpr (Ne.symm hbool)))

/-- In the product-preparation configuration, cancelling the common suffix
leaves exactly a reduced residual seam.  Suffixes may be the entire period;
the exponents need only be at least fifteen, allowing the fractional bound
of thirty periods to be attained with exponent twenty-nine. -/
theorem exists_reduced_periodic_cancellation (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (j : ℕ) (hj : 0 < j)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ j - 1 → RankCoreHypotheses m n i triangles)
    (A : FreeGroup (Fin m)) (L R T Z a₂ a₃ : List (Fin m × Bool))
    (a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n j)
    (ha₂ : a₂ <:+ a.toWord) (ha₃ : a₃ <:+ a.toWord)
    (M K : ℕ) (hM : 15 ≤ M) (hK : 15 ≤ K)
    (hmax : IsMaximalRankOccurrence n j A (FreeGroup.invRev R)
      (a₃ ++ (List.replicate K a.toWord).flatten) T)
    (hinput : FreeGroup.IsReduced
      (L ++ (a₂ ++ (List.replicate (M - 15) a.toWord).flatten) ++ Z))
    (hgap : (a₃ ++ (List.replicate K a.toWord).flatten).length +
      15 * a.toWord.length ≤ (a₂ ++ (List.replicate M a.toWord).flatten).length) :
    ∃ w : List (Fin m × Bool),
      a₂ ++ (List.replicate (M - 15) a.toWord).flatten =
        w ++ (a₃ ++ (List.replicate (K - 15) a.toWord).flatten) ∧
      15 * a.toWord.length ≤ w.length ∧ FreeGroup.IsReduced (L ++ w ++ R) := by
  have hsplit (c : List (Fin m × Bool)) (N : ℕ) (hN : 15 ≤ N) :
      c ++ (List.replicate N a.toWord).flatten =
        (c ++ (List.replicate (N - 15) a.toWord).flatten) ++
          (List.replicate 15 a.toWord).flatten := by
    rw [List.append_assoc, ← List.flatten_append, ← List.replicate_add,
      Nat.sub_add_cancel hN]
  have hgap' :
      (a₃ ++ (List.replicate (K - 15) a.toWord).flatten).length +
        15 * a.toWord.length ≤
      (a₂ ++ (List.replicate (M - 15) a.toWord).flatten).length := by
    rw [hsplit a₂ M hM, hsplit a₃ K hK] at hgap
    simp only [List.length_append] at hgap ⊢
    omega
  have hsuffix (c : List (Fin m × Bool)) (hc : c <:+ a.toWord) (N : ℕ) :
      c ++ (List.replicate N a.toWord).flatten <:+
        (List.replicate (N + 1) a.toWord).flatten := by
    obtain ⟨P, hP⟩ := hc
    refine ⟨P, ?_⟩
    rw [List.replicate_succ, List.flatten_cons, ← hP, List.append_assoc]
  have hpowsuffix (s t : ℕ) (hst : s ≤ t) :
      (List.replicate s a.toWord).flatten <:+
        (List.replicate t a.toWord).flatten := by
    refine ⟨(List.replicate (t - s) a.toWord).flatten, ?_⟩
    rw [← List.flatten_append, ← List.replicate_add]
    congr 2
    omega
  have hp := (hsuffix a₂ ha₂ (M - 15)).trans
    (hpowsuffix (M - 15 + 1) (M + K + 1) (by omega))
  have hq := (hsuffix a₃ ha₃ (K - 15)).trans
    (hpowsuffix (K - 15 + 1) (M + K + 1) (by omega))
  have hqle : (a₃ ++ (List.replicate (K - 15) a.toWord).flatten).length ≤
      (a₂ ++ (List.replicate (M - 15) a.toWord).flatten).length := by omega
  obtain ⟨w, hw⟩ := List.suffix_of_suffix_length_le hq hp hqle
  have hwlen := congrArg List.length hw
  simp only [List.length_append] at hwlen hgap'
  have hlong : 15 * a.toWord.length ≤ w.length := by omega
  have hfull : w ++ (a₃ ++ (List.replicate K a.toWord).flatten) =
      a₂ ++ (List.replicate M a.toWord).flatten := by
    rw [hsplit a₂ M hM, hsplit a₃ K hK]
    simpa only [List.append_assoc] using
      congrArg (fun v => v ++ (List.replicate 15 a.toWord).flatten) hw
  have hperiod : w ++ (a₃ ++ (List.replicate K a.toWord).flatten) <:+:
      (List.replicate (M + 1) a.toWord).flatten := by
    rw [hfull]
    exact (hsuffix a₂ ha₂ M).isInfix
  have hLw : FreeGroup.IsReduced (L ++ w) := by
    apply hinput.infix
    refine ⟨[], (a₃ ++ (List.replicate (K - 15) a.toWord).flatten) ++ Z, ?_⟩
    simp only [List.nil_append, List.append_assoc, ← hw]
  have hwR := hmax.isReduced_append_of_periodic_left_context
    m n hm hn hbound j hprev A R
      (a₃ ++ (List.replicate K a.toWord).flatten) T w a ha (M + 1)
        hperiod hLw.right_of_append
  have ha_nonempty : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n j (by omega) hj a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  have hw_nonempty : w ≠ [] := by
    have hapos := List.length_pos_iff.mpr ha_nonempty
    intro hzero
    rw [hzero, List.length_nil] at hlong
    omega
  refine ⟨w, hw.symm, hlong, ?_⟩
  exact FreeGroup.IsReduced.append_overlap hLw hwR hw_nonempty

end BurnsideX.Proof
