/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementPairInterface
public import LeanPool.BurnsideX.Proof.Turns.CanonicalEnlargement

/-! # Source-prefix classes of matching complementary diagrams

Equal normalized negative turns give the same positive insertion class.
Canonical periodic enlargement then compares the actual preserved source
cuts inside one enlarged word. The parent assembly recovers the full
original mark and its aligned root from this positioned prefix equality.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Equal normalized turns at two long marks identify their source cuts.
Positive multiples of the inserted relator enlarge both actual marks inside
old-canonical words. Their quotient classes agree, so the enlarged words
agree literally; a sufficiently large enlargement forces long overlap. -/
theorem rank_turn_source_prefix_eq_of_same_normal_output (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (x y : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a c : FreeGroup (Fin m))
    (hx : IsMaximalRankOccurrence n r A x.1 x.2.1 x.2.2)
    (hy : IsMaximalRankOccurrence n r A y.1 y.2.1 y.2.2)
    (ha : a ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hfx : ∃ K, x.2.1 <+: (List.replicate K a.toWord).flatten)
    (hfy : ∃ K, y.2.1 <+: (List.replicate K c.toWord).flatten)
    (hloX : 16 * a.toWord.length ≤ x.2.1.length)
    (hloY : 16 * c.toWord.length ≤ y.2.1.length)
    (hperiod : a.toWord.length = c.toWord.length)
    (hBx : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk x.1 * (a ^ n)⁻¹ * FreeGroup.mk x.2.1 * FreeGroup.mk x.2.2))
    (hBy : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk y.1 * (c ^ n)⁻¹ * FreeGroup.mk y.2.1 * FreeGroup.mk y.2.2)) :
    x.1 = y.1 := by
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  let P := FreeGroup.mk x.1 * a ^ n * (FreeGroup.mk x.1)⁻¹
  let Q := FreeGroup.mk y.1 * c ^ n * (FreeGroup.mk y.1)⁻¹
  have hwordX := ((isMaximalRankOccurrence_iff n r A x.1 x.2.1 x.2.2).mp hx).2.1
  have hwordY := ((isMaximalRankOccurrence_iff n r A y.1 y.2.1 y.2.2).mp hy).2.1
  have hAX : A = FreeGroup.mk x.1 * FreeGroup.mk x.2.1 * FreeGroup.mk x.2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hwordX
  have hAY : A = FreeGroup.mk y.1 * FreeGroup.mk y.2.1 * FreeGroup.mk y.2.2 := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hwordY
  have hnegative : (f P)⁻¹ * f A = (f Q)⁻¹ * f A := by
    have hcoset := ((hprev (r - 1) le_rfl).classify _ _).mp (hBx.symm.trans hBy)
    have hxraw : FreeGroup.mk x.1 * (a ^ n)⁻¹ * FreeGroup.mk x.2.1 * FreeGroup.mk x.2.2 =
        P⁻¹ * A := by
      rw [hAX]
      simp only [P, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    have hyraw : FreeGroup.mk y.1 * (c ^ n)⁻¹ * FreeGroup.mk y.2.1 * FreeGroup.mk y.2.2 =
        Q⁻¹ * A := by
      rw [hAY]
      simp only [Q, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]
    simpa only [hxraw, hyraw, map_mul, map_inv] using hcoset
  have hpositive : f P = f Q := inv_injective (mul_right_cancel hnegative)
  let J := A.toWord.length + 16
  let N := n * J
  obtain ⟨Kx, hKx⟩ := hfx
  obtain ⟨Ky, hKy⟩ := hfy
  obtain ⟨AX, hAXcan, hAXword, hAXmax⟩ := exists_canonical_periodic_enlargement
    m n hm hn hbound r hr hprev A a hA ha x.1 x.2.1 x.2.2 Kx hx hKx
      (by omega) N
  obtain ⟨AY, hAYcan, hAYword, hAYmax⟩ := exists_canonical_periodic_enlargement
    m n hm hn hbound r hr hprev A c hA hc y.1 y.2.1 y.2.2 Ky hy hKy
      (by omega) N
  have hAXgroup : AX = P ^ J * A := by
    have hgroup : AX = FreeGroup.mk x.1 * a ^ N * FreeGroup.mk x.2.1 * FreeGroup.mk x.2.2 := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, mul_assoc] using
        congrArg FreeGroup.mk hAXword
    rw [hgroup, hAX]
    dsimp only [P]
    rw [conj_pow]
    simp only [N, pow_mul, mul_assoc, inv_mul_cancel_left]
  have hAYgroup : AY = Q ^ J * A := by
    have hgroup : AY = FreeGroup.mk y.1 * c ^ N * FreeGroup.mk y.2.1 * FreeGroup.mk y.2.2 := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, mul_assoc] using
        congrArg FreeGroup.mk hAYword
    rw [hgroup, hAY]
    dsimp only [Q]
    rw [conj_pow]
    simp only [N, pow_mul, mul_assoc, inv_mul_cancel_left]
  have hsame : AX = AY := by
    have hnormal := ((hprev (r - 1) le_rfl).classify AX AY).mpr (by
      change f AX = f AY
      rw [hAXgroup, hAYgroup, map_mul, map_mul, map_pow, map_pow, hpositive])
    rw [(hprev (r - 1) le_rfl).fixed AX hAXcan,
      (hprev (r - 1) le_rfl).fixed AY hAYcan] at hnormal
    exact hnormal
  have hyMax : IsMaximalRankOccurrence n r AX y.1
      ((List.replicate N c.toWord).flatten ++ y.2.1) y.2.2 := by
    rw [hsame]
    exact hAYmax
  have hperiodX : (List.replicate N a.toWord).flatten ++ x.2.1 <+:
      (List.replicate (N + Kx) a.toWord).flatten := by
    obtain ⟨R, hR⟩ := hKx
    refine ⟨R, ?_⟩
    rw [List.replicate_add, List.flatten_append]
    simpa only [List.append_assoc] using congrArg ((List.replicate N a.toWord).flatten ++ ·) hR
  have hperiodY : (List.replicate N c.toWord).flatten ++ y.2.1 <+:
      (List.replicate (N + Ky) c.toWord).flatten := by
    obtain ⟨R, hR⟩ := hKy
    refine ⟨R, ?_⟩
    rw [List.replicate_add, List.flatten_append]
    simpa only [List.append_assoc] using congrArg ((List.replicate N c.toWord).flatten ++ ·) hR
  have hdpos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun hzero =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp hzero))
  have hNlarge : J ≤ N := by
    simpa only [N, one_mul] using Nat.mul_le_mul_right J (show 1 ≤ n by omega)
  have hbaseMul : A.toWord.length ≤ A.toWord.length * a.toWord.length := by
    simpa only [Nat.mul_one] using
      Nat.mul_le_mul_left A.toWord.length (show 1 ≤ a.toWord.length by omega)
  have hlarge : A.toWord.length + 16 * a.toWord.length ≤ N * a.toWord.length := by
    have hJmul : A.toWord.length + 16 * a.toWord.length ≤ J * a.toWord.length := by
      dsimp only [J]
      rw [Nat.add_mul]
      omega
    exact hJmul.trans (Nat.mul_le_mul_right a.toWord.length hNlarge)
  have hleftX : x.1.length ≤ A.toWord.length := by
    have h := congrArg List.length hwordX
    simp only [List.length_append] at h
    omega
  have hleftY : y.1.length ≤ A.toWord.length := by
    have h := congrArg List.length hwordY
    simp only [List.length_append] at h
    omega
  have hlenX : ((List.replicate N a.toWord).flatten ++ x.2.1).length =
      N * a.toWord.length + x.2.1.length := by
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id]
  have hlenY : ((List.replicate N c.toWord).flatten ++ y.2.1).length =
      N * a.toWord.length + y.2.1.length := by
    simp only [List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id, ← hperiod]
  by_contra hprefix
  have hnot : ¬(x.1 = y.1 ∧
      (List.replicate N a.toWord).flatten ++ x.2.1 =
        (List.replicate N c.toWord).flatten ++ y.2.1 ∧ x.2.2 = y.2.2) :=
    fun h => hprefix h.1
  have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev AX
    x.1 ((List.replicate N a.toWord).flatten ++ x.2.1) x.2.2
    y.1 ((List.replicate N c.toWord).flatten ++ y.2.1) y.2.2
    hAXmax hyMax hnot a c ha hc (N + Kx) (N + Ky) hperiodX hperiodY).1
  rw [hlenX, hlenY] at hsmall
  omega

/-- Higher: matching the same complementary face, either directly or by
the prescribed return diagram, identifies the original source-prefix class
in the preceding-rank quotient. No bound is added to the observer. -/
theorem rank_marked_complement_source_prefix_class_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B : FreeGroup (Fin m))
    (original observer recovered : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (a b c : FreeGroup (Fin m))
    (hforward : RankMarkedComplementPairHypotheses m n r A B original observer a b)
    (hmatch : RankMarkedComplementPairHypotheses m n r A B recovered observer c b ∨
      RankMarkedComplementPairHypotheses m n r B A observer recovered b c) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
      (FreeGroup.mk original.1) =
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
      (FreeGroup.mk recovered.1) := by
  have hprefix : original.1 = recovered.1 := by
    rcases hmatch with hsame | hreverse
    · exact rank_turn_source_prefix_eq_of_same_normal_output m n hm hn hbound r hr hprev
        A B hforward.source_canonical original recovered a c
        hforward.original_maximal hsame.original_maximal
        hforward.original_relator hsame.original_relator
        hforward.original_fractional hsame.original_fractional
        hforward.original_lower hsame.original_lower
        (hforward.period_length.symm.trans hsame.period_length) hforward.forward hsame.forward
    · apply rank_turn_source_prefix_eq_of_same_normal_output m n hm hn hbound r hr hprev
        A B hforward.source_canonical original recovered a c
        hforward.original_maximal hreverse.observer_maximal
        hforward.original_relator hreverse.observer_relator
        hforward.original_fractional hreverse.observer_fractional
        hforward.original_lower
        (by simpa only [hreverse.period_length] using hreverse.observer_lower)
        (hforward.period_length.symm.trans hreverse.period_length.symm)
        hforward.forward hreverse.backward
  rw [hprefix]

end BurnsideX.Proof
