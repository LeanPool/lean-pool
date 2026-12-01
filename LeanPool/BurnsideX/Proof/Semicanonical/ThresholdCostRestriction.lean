/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.TraceTransport
public import LeanPool.BurnsideX.Proof.Turns.FiniteOccurrences
public import LeanPool.BurnsideX.ART.Word.OccurrenceIntersection
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # Restricting the actual maximal-occurrence cost to a literal subword -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A maximal occurrence in a literal subword fills the entire intersection
with any enclosing ambient fractional occurrence. The two equations retain
the actual endpoints; no identification of unpositioned infix witnesses is used. -/
theorem maximal_local_occurrence_fills_global_intersection (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (P R L u T V v W : List (Fin m × Bool))
    (hword : A.toWord = P ++ B.toWord ++ R)
    (hlocal : IsMaximalRankOccurrence n r B L u T)
    (hglobal : A.toWord = V ++ v ++ W)
    (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n r) (J : ℕ)
    (hv : v <+: (List.replicate J b.toWord).flatten)
    (hstart : V.length ≤ P.length + L.length)
    (hend : P.length + L.length + u.length ≤ V.length + v.length) :
    max V.length P.length = P.length + L.length ∧
      min (V.length + v.length) (P.length + B.toWord.length) =
        P.length + L.length + u.length := by
  have hlocalword := ((isMaximalRankOccurrence_iff n r B L u T).mp hlocal).2.1
  have hlocallen := congrArg List.length hlocalword
  have hgloballen := congrArg List.length hglobal
  simp only [List.length_append] at hlocallen hgloballen
  let lo := max V.length P.length
  let hi := min (V.length + v.length) (P.length + B.toWord.length)
  let y := (A.toWord.drop lo).take (hi - lo)
  have hlohi : lo ≤ hi := by dsimp only [lo, hi]; omega
  have hhi : hi ≤ A.toWord.length := by dsimp only [hi]; omega
  have hleftlen : (A.toWord.take lo).length = lo := by
    simp only [List.length_take, min_eq_left (hlohi.trans hhi)]
  have hylen : y.length = hi - lo := by
    simp only [y, List.length_take, List.length_drop,
      min_eq_left (show hi - lo ≤ A.toWord.length - lo by omega)]
  have hslice : A.toWord = A.toWord.take lo ++ y ++ A.toWord.drop hi :=
    (take_slice_drop_eq A.toWord lo hi hlohi).symm
  obtain ⟨x, z, hx, _, hB⟩ := exists_pieces_of_literal_interval_containment
    A.toWord (A.toWord.take lo) y (A.toWord.drop hi) P B.toWord R
    hslice hword (by rw [hleftlen]; dsimp only [lo]; omega)
    (by rw [hleftlen, hylen]; dsimp only [hi]; omega)
  have hxlen := congrArg List.length hx
  simp only [List.length_append, hleftlen] at hxlen
  have hyv : y <:+: v := isInfix_of_literal_interval_containment
    A.toWord (A.toWord.take lo) y (A.toWord.drop hi) V v W
    hslice hglobal (by rw [hleftlen]; dsimp only [lo]; omega)
    (by rw [hleftlen, hylen]; dsimp only [hi]; omega)
  obtain ⟨c, N, hc, _, hyc⟩ := exists_aligned_rank_period
    m n hm hn hbound r hr hprev b hb y J (hyv.trans hv.isInfix)
  have hmax := ((isMaximalRankOccurrence_iff n r B L u T).mp hlocal).2.2.2
    x y z hB ⟨c, N, hc, hyc⟩
    (by dsimp only [lo] at hxlen; omega)
    (by dsimp only [hi] at hylen; omega)
  dsimp only [lo, hi] at hxlen hylen hlohi hmax
  constructor <;> omega

/-- The local cost is bounded by the normalized positioned intersection
mass of the ambient maximal family. Every local maximal occurrence extends
at the same period length, and local maximality makes this assignment injective. -/
theorem rank_occurrence_cost_le_global_intersection_mass (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (threshold : ℚ) (hthreshold : 16 ≤ threshold)
    (A B : FreeGroup (Fin m)) (P R : List (Fin m × Bool))
    (hword : A.toWord = P ++ B.toWord ++ R) :
    (∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
      threshold hthreshold).toFinset, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤
    ∑ p ∈ (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      threshold hthreshold).toFinset,
      ((min (p.1.1.length + p.1.2.1.length) (P.length + B.toWord.length) -
        max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length := by
  classical
  let family (C : FreeGroup (Fin m)) :=
    (finite_maximal_rank_occurrences_at_least n r (by omega) hr C threshold hthreshold).toFinset
  let mass (p : ((List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool)) × FreeGroup (Fin m))) : ℚ :=
    ((min (p.1.1.length + p.1.2.1.length) (P.length + B.toWord.length) -
      max p.1.1.length P.length : ℕ) : ℚ) / p.2.toWord.length
  have hex (p) (hp : p ∈ family B) : ∃ q, q ∈ family A ∧
      max q.1.1.length P.length = P.length + p.1.1.length ∧
      min (q.1.1.length + q.1.2.1.length) (P.length + B.toWord.length) =
        P.length + p.1.1.length + p.1.2.1.length ∧
      q.2.toWord.length = p.2.toWord.length := by
    obtain ⟨hmax, ha, K, hu, hmeasure⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
        threshold hthreshold).mem_toFinset.mp hp
    have h16q : (16 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length :=
      (mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg _)).trans hmeasure
    have h16 : 16 * p.2.toWord.length ≤ p.1.2.1.length := by exact_mod_cast h16q
    have hw : A.toWord = (P ++ p.1.1) ++ p.1.2.1 ++ (p.1.2.2 ++ R) := by
      simpa only [((isMaximalRankOccurrence_iff n r B _ _ _).mp hmax).2.1,
        List.append_assoc] using hword
    obtain ⟨V, v, W, b, J, hglobal, hb, hv, hdenom, hstart, hend, _⟩ :=
      exists_maximalRankOccurrence_containing_same_period_length
        m n hm hn hbound r hr hprev A (P ++ p.1.1) p.1.2.1 (p.1.2.2 ++ R)
        hw p.2 ha K hu h16
    simp only [List.length_append] at hstart hend
    have hclip := maximal_local_occurrence_fills_global_intersection
      m n hm hn hbound r hr hprev A B P R p.1.1 p.1.2.1 p.1.2.2 V v W
      hword hmax ((isMaximalRankOccurrence_iff n r A V v W).mp hglobal).2.1
      b hb J hv hstart hend
    refine ⟨((V, v, W), b), ?_, hclip.1, hclip.2, hdenom⟩
    apply (finite_maximal_rank_occurrences_at_least n r (by omega) hr A
      threshold hthreshold).mem_toFinset.mpr
    refine ⟨hglobal, hb, J, hv, ?_⟩
    rw [hdenom]
    have hvlen : p.1.2.1.length ≤ v.length := by omega
    exact hmeasure.trans (Nat.cast_le.mpr hvlen)
  let f (p) := if hp : p ∈ family B then (hex p hp).choose else p
  have hf (p) (hp : p ∈ family B) : f p ∈ family A ∧
      max (f p).1.1.length P.length = P.length + p.1.1.length ∧
      min ((f p).1.1.length + (f p).1.2.1.length) (P.length + B.toWord.length) =
        P.length + p.1.1.length + p.1.2.1.length ∧
      (f p).2.toWord.length = p.2.toWord.length := by
    dsimp only [f]
    rw [dite_eq_left hp]
    exact (hex p hp).choose_spec
  have hinj : Set.InjOn f (↑(family B)) := by
    intro p hp q hq heq
    obtain ⟨hpmax, hpa, K, hpu, hpm⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
        threshold hthreshold).mem_toFinset.mp hp
    obtain ⟨hqmax, hqa, J, hqu, _⟩ :=
      (finite_maximal_rank_occurrences_at_least n r (by omega) hr B
        threshold hthreshold).mem_toFinset.mp hq
    have hpstart := (hf p hp).2.1
    have hqstart := (hf q hq).2.1
    rw [heq] at hpstart
    have hocc : p.1 = q.1 := maximalRankOccurrence_start_injOn n r B hpmax hqmax (by
      change p.1.1.length = q.1.1.length
      omega)
    have hbody : p.1.2.1 = q.1.2.1 := congrArg (fun t => t.2.1) hocc
    rw [← hbody] at hqu
    have h16q : (16 : ℚ) * p.2.toWord.length ≤ p.1.2.1.length :=
      (mul_le_mul_of_nonneg_right hthreshold (Nat.cast_nonneg _)).trans hpm
    have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr
      p.2 q.2 hpa hqa p.1.2.1 K J hpu hqu (by exact_mod_cast h16q)
    exact Prod.ext hocc hroot
  have hweight (p) (hp : p ∈ family B) :
      mass (f p) = (p.1.2.1.length : ℚ) / p.2.toWord.length := by
    obtain ⟨_, hleft, hright, hdenom⟩ := hf p hp
    have hnum : min ((f p).1.1.length + (f p).1.2.1.length)
        (P.length + B.toWord.length) - max (f p).1.1.length P.length =
        p.1.2.1.length := by omega
    dsimp only [mass]
    rw [hnum, hdenom]
  change (∑ p ∈ family B, (p.1.2.1.length : ℚ) / p.2.toWord.length) ≤
    ∑ p ∈ family A, mass p
  exact Finset.sum_le_sum_of_injOn f hinj
    (by intro p hp; obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hp; exact (hf q hq).1)
    (fun p hp => (hweight p hp).symm.le)
    (by intro p _ _; exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

end BurnsideX.Proof
