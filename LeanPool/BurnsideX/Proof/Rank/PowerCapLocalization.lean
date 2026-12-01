/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorInterface
public import LeanPool.BurnsideX.Proof.Relators.Stability
public import LeanPool.BurnsideX.ART.Word.SpanningFactor
public import LeanPool.BurnsideX.ART.Word.PrimitiveOverlap
public import Mathlib.Tactic.Linarith

/-! # Long-window localization for the actual selected periodic caps -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: in a sufficiently long actual periodic power window, a large
next-rank fractional trace cannot meet both free endpoint caps. The conclusion
locates the same literal trace in one of the two one-cap windows; it does not
assume the semicanonical estimate that its consumer will derive. -/
theorem exists_rank_power_one_cap_trace_localization (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (a L R D E : FreeGroup (Fin m)) (v w : List (Fin m × Bool))
    (ha : IsPrimitive a) (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (_hD : IsPowerFreeModulo n r 15 D) (_hE : IsPowerFreeModulo n r 15 E)
    (_hv : v <:+ (List.replicate 15 a.toWord).flatten)
    (_hw : w <+: (List.replicate 15 a.toWord).flatten)
    (_hL : L.toWord = D.toWord ++ v) (_hR : R.toWord = w ++ E.toWord)
    (_hshape : ∀ M, 60 ≤ M → (rankCanonicalForm n r (a ^ M)).toWord =
      L.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ R.toWord) :
    ∃ Nbase : ℕ, 30 ≤ Nbase ∧ ∀ N, Nbase ≤ N →
      ∀ b : FreeGroup (Fin m), IsPrimitive b → FreeGroup.IsCyclicallyReduced b.toWord →
      b ^ n ∈ relators n (r + 1) → ∀ K : ℕ, ∀ u : List (Fin m × Bool),
      u <:+: (List.replicate K b.toWord).flatten →
      ((n : ℚ) - 123) * (b.toWord.length : ℚ) < (u.length : ℚ) →
      u <:+: D.toWord ++ (v ++ (List.replicate N a.toWord).flatten ++ w) ++ E.toWord →
      u <:+: D.toWord ++ (v ++ (List.replicate N a.toWord).flatten ++ w) ∨
        u <:+: (v ++ (List.replicate N a.toWord).flatten ++ w) ++ E.toWord := by
  classical
  let capLength := D.toWord.length + v.length + w.length + E.toWord.length
  refine ⟨capLength + 30, by omega, ?_⟩
  intro N hN b hb hbcyc hbrel K u hperiod hlarge hu
  by_cases hleft : u <:+: D.toWord ++ (v ++ (List.replicate N a.toWord).flatten ++ w)
  · exact Or.inl hleft
  by_cases hright : u <:+: (v ++ (List.replicate N a.toWord).flatten ++ w) ++ E.toWord
  · exact Or.inr hright
  have hmiddle := middle_infix_of_not_infix_one_sided u D.toWord
    (v ++ (List.replicate N a.toWord).flatten ++ w) E.toWord hu hleft hright
  have hpower : (List.replicate N a.toWord).flatten <:+:
      (List.replicate K b.toWord).flatten :=
    (show (List.replicate N a.toWord).flatten <:+:
        v ++ (List.replicate N a.toWord).flatten ++ w from
      ⟨v, w, by simp only [List.append_assoc]⟩).trans (hmiddle.trans hperiod)
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hcaps : capLength ≤ N := by omega
  have hcapPower : capLength ≤ N * a.toWord.length := by
    have hmul : N * 1 ≤ N * a.toWord.length := Nat.mul_le_mul_left N hapos
    exact hcaps.trans (by simpa only [Nat.mul_one] using hmul)
  have htwoA : 2 * a.toWord.length ≤ N * a.toWord.length :=
    Nat.mul_le_mul_right a.toWord.length (by omega)
  have hulength : u.length ≤ capLength + N * a.toWord.length := by
    have h := hu.length_le
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id] at h
    dsimp only [capLength]
    omega
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hbnonneg : (0 : ℚ) ≤ b.toWord.length := Nat.cast_nonneg _
  have hfour : (4 : ℚ) * b.toWord.length < u.length := by
    have hq : (4 : ℚ) ≤ (n : ℚ) - 123 := by linarith only [hnQ]
    exact (mul_le_mul_of_nonneg_right hq hbnonneg).trans_lt hlarge
  have hfourNat : 4 * b.toWord.length < u.length := by exact_mod_cast hfour
  have hlong : a.toWord.length + b.toWord.length ≤ N * a.toWord.length := by omega
  obtain ⟨k, hak⟩ := exists_rotate_eq_of_long_power_infix a b ha hb hacyc hbcyc
    N K (by omega) hlong hpower
  have hprevCore : ∀ i, i ≤ (r + 1) - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i (by omega)).toRankCoreHypotheses
  have hrel := relators_rotate_of_core m n hm hn hbound (r + 1) (by omega)
    hprevCore (b ^ n) hbrel k
  rw [← pow_mk_rotate_of_cyclicallyReduced b hbcyc n k, ← hak] at hrel
  exact False.elim (hnot (Set.mem_iUnion.mpr ⟨r + 1,
    Set.mem_iUnion.mpr ⟨le_rfl, hrel⟩⟩))

end BurnsideX.Proof
