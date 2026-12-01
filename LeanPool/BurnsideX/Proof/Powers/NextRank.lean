/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.BoundaryFreeCuts
public import LeanPool.BurnsideX.Proof.Word.ThreePartBound
import LeanPool.BurnsideX.ART.Word.PowerRemainder
import LeanPool.BurnsideX.ART.Word.PrimitiveOverlap
import LeanPool.BurnsideX.ART.Word.RotationPowers
import LeanPool.BurnsideX.ART.Word.SpanningFactor

/-!
# Powers: NextRank

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- When the periodic interior is sufficiently long relative to the fixed end
contexts, a long periodic factor either lies in a one-cap window or identifies
the two primitive periods up to rotation. -/
private theorem one_cap_or_rotate {m : ℕ} (a b : FreeGroup (Fin m))
    (ha : IsPrimitive a) (hb : IsPrimitive b)
    (hacyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hbcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (D vL vR E u : List (Fin m × Bool)) (N k : ℕ) (hN : 2 ≤ N)
    (hcaps : D.length + vL.length + vR.length + E.length ≤ N)
    (hlong : 4 * b.toWord.length < u.length)
    (hperiod : u <:+: (List.replicate k b.toWord).flatten)
    (hword : u <:+: D ++ (vL ++ (List.replicate N a.toWord).flatten ++ vR) ++ E) :
    u <:+: D ++ (vL ++ (List.replicate N a.toWord).flatten ++ vR) ∨
    u <:+: (vL ++ (List.replicate N a.toWord).flatten ++ vR) ++ E ∨
    ∃ j : ℕ, a = FreeGroup.mk (b.toWord.rotate j) := by
  let P := (List.replicate N a.toWord).flatten
  by_cases hleft : u <:+: D ++ (vL ++ P ++ vR)
  · exact Or.inl hleft
  by_cases hright : u <:+: (vL ++ P ++ vR) ++ E
  · exact Or.inr (Or.inl hright)
  refine Or.inr (Or.inr ?_)
  have hmid := middle_infix_of_not_infix_one_sided u D (vL ++ P ++ vR) E hword hleft hright
  have hpower : P <:+: (List.replicate k b.toWord).flatten :=
    (show P <:+: vL ++ P ++ vR from ⟨vL, vR, rfl⟩).trans (hmid.trans hperiod)
  have haLen : 1 ≤ a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  let T := N * a.toWord.length
  have hNT : N ≤ T := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left N haLen
  have htotal : (D ++ (vL ++ P ++ vR) ++ E).length =
      (D.length + vL.length + vR.length + E.length) + T := by
    simp only [List.length_append, P, PowerRemainder.length_flatten_replicate]
    change D.length + (vL.length + T + vR.length) + E.length = _
    rw [Nat.add_right_comm vL.length T vR.length, ← Nat.add_assoc D.length,
      Nat.add_right_comm (D.length + (vL.length + vR.length)) T E.length,
      ← Nat.add_assoc D.length vL.length vR.length]
  have hU : u.length ≤ T + T := hword.length_le.trans
    (htotal.symm ▸ Nat.add_le_add_right (hcaps.trans hNT) T)
  have hbT : 2 * b.toWord.length ≤ T := le_of_not_gt fun h => by
    have hshort : T + T < 4 * b.toWord.length := calc
      _ < 2 * b.toWord.length + 2 * b.toWord.length := Nat.add_lt_add h h
      _ = _ := (Nat.add_mul 2 2 b.toWord.length).symm
    exact (Nat.not_lt_of_ge hU) (hshort.trans hlong)
  have haT : 2 * a.toWord.length ≤ T := Nat.mul_le_mul_right a.toWord.length hN
  have hsum2 : 2 * (a.toWord.length + b.toWord.length) ≤ 2 * T := by
    rw [Nat.mul_add, Nat.two_mul T]
    exact Nat.add_le_add haT hbT
  exact exists_rotate_eq_of_long_power_infix a b ha hb hacyc hbcyc N k
    ((Nat.succ_pos 1).trans_le hN) (Nat.le_of_mul_le_mul_left hsum2 (Nat.succ_pos 1)) hpower

private theorem canonical_power_middle_infix {α : Type*}
    (a vL vR : List α) (M : ℕ) (h30 : 30 ≤ M)
    (hvL : vL <:+ (List.replicate 15 a).flatten) (hvR : vR <+: (List.replicate 15 a).flatten) :
    vL ++ (List.replicate (M - 30) a).flatten ++ vR <:+: (List.replicate M a).flatten := by
  obtain ⟨L₀, hL₀⟩ := hvL
  obtain ⟨R₀, hR₀⟩ := hvR
  refine ⟨L₀, R₀, ?_⟩
  calc
    L₀ ++ (vL ++ (List.replicate (M - 30) a).flatten ++ vR) ++ R₀ =
        (L₀ ++ vL) ++ (List.replicate (M - 30) a).flatten ++ (vR ++ R₀) := by
      simp only [List.append_assoc]
    _ = (List.replicate 15 a).flatten ++ (List.replicate (M - 30) a).flatten ++
        (List.replicate 15 a).flatten := by rw [hL₀, hR₀]
    _ = (List.replicate (15 + (M - 30) + 15) a).flatten := by
      rw [← List.flatten_append, ← List.replicate_add, ← List.flatten_append, ← List.replicate_add]
    _ = _ := by
      rw [Nat.add_comm 15 (M - 30), Nat.add_assoc, show 15 + 15 = 30 from rfl,
        Nat.sub_add_cancel h30]

/-- Large canonical powers avoid rank-`r+1` traces of measure greater than
180. Once the interior dominates the two fixed contexts, a large trace can meet
only one 15-free correction end. Aligning its phase with a cyclic shift of its
rank-`r+1` relator uses no additional period. -/
theorem canonical_power_eventually_not_hasLarge_next (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r + 1 → RankCoreHypotheses m n j triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r, (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (hfree : ∀ b : FreeGroup (Fin m), IsPrimitive b → b ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∃ M₀ : ℕ, 60 ≤ M₀ ∧ ∀ M, M₀ ≤ M →
      ¬HasLargeRankPower n (r + 1) 180 (rankCanonicalForm n r (a ^ M)) := by
  obtain ⟨Y, X, _, _, ⟨D, vL, hD, hvL, hY⟩, ⟨E, vR, hE, hvR, hX⟩, hshape⟩ :=
    canonical_power_shape_with_boundaries m n hm hn hbound r
      (fun j hj => hcore j (hj.trans (Nat.le_succ r))) a ha hcyc hnot hocc
  let capLength := D.toWord.length + vL.length + vR.length + E.toWord.length
  refine ⟨capLength + 60, Nat.le_add_left 60 capLength, ?_⟩
  intro M hM hlarge
  obtain ⟨b, hb, hbcyc, hrel, k, u, hperiod, hword, hlen⟩ :=
    (hasLargeRankPower_iff n (r + 1) 180 (rankCanonicalForm n r (a ^ M))).mp hlarge
  let N := M - 30
  let middle := vL ++ (List.replicate N a.toWord).flatten ++ vR
  have h60 : 60 ≤ M := (Nat.le_add_left 60 capLength).trans hM
  have h30 : 30 ≤ M := (Nat.le_add_right 30 30).trans h60
  have hN : 30 ≤ N := Nat.le_sub_of_add_le h60
  have hcaps : capLength ≤ N := Nat.le_sub_of_add_le
    ((Nat.add_le_add_left (show 30 ≤ 60 from Nat.le_add_right 30 30) capLength).trans hM)
  have htotal : (rankCanonicalForm n r (a ^ M)).toWord = D.toWord ++ middle ++ E.toWord := by
    rw [hshape M h60, hY, hX]
    simp only [middle, N, List.append_assoc]
  rw [htotal] at hword
  have hlenNat : 180 * b.toWord.length < u.length :=
    Nat.cast_lt.mp (show ((180 * b.toWord.length : ℕ) : ℚ) < u.length from by
      rw [Nat.cast_mul, Nat.cast_ofNat]
      exact hlen)
  have hfour : 4 * b.toWord.length < u.length :=
    (Nat.mul_le_mul_right b.toWord.length (show 4 ≤ 180 from Nat.le_add_right 4 176)).trans_lt
        hlenNat
  have hside : u <:+: D.toWord ++ middle ∨ u <:+: middle ++ E.toWord := by
    rcases one_cap_or_rotate a b ha hb hcyc hbcyc D.toWord vL vR E.toWord u N k
        ((show 2 ≤ 30 from Nat.le_add_right 2 28).trans hN) hcaps hfour hperiod hword with
      hleft | hright | ⟨j, hj⟩
    · exact Or.inl hleft
    · exact Or.inr hright
    · have hrelA := (hcore (r + 1) le_rfl).rel_rotate (b ^ n) hrel j
      rw [← pow_mk_rotate_of_cyclicallyReduced b hbcyc n j, ← hj] at hrelA
      exact False.elim (hfree a ha hrelA 165 (List.infix_refl _))
  have hmid : middle <:+: (List.replicate M a.toWord).flatten :=
    canonical_power_middle_infix a.toWord vL vR M h30 hvL hvR
  obtain ⟨P, Q, hcut, hprefix⟩ := exists_cyclic_cut_of_replicate_infix b.toWord u k hperiod
  let c := FreeGroup.mk (b.toWord.rotate P.length)
  have hcword : c.toWord = Q ++ P := by
    rw [FreeGroup.toWord_mk, (cyclicallyReduced_rotate b.toWord hbcyc P.length).isReduced.reduce_eq,
      hcut, List.rotate_append_length_eq]
  have hclen : c.toWord.length = b.toWord.length := by
    rw [hcword, hcut, List.length_append, List.length_append, Nat.add_comm]
  have hc := hb.rotate P.length
  have hrelC : c ^ n ∈ relators n (r + 1) := by
    change (FreeGroup.mk (b.toWord.rotate P.length)) ^ n ∈ _
    rw [pow_mk_rotate_of_cyclicallyReduced b hbcyc]
    exact (hcore (r + 1) le_rfl).rel_rotate (b ^ n) hrel P.length
  let J := max 180 (k + 1)
  have hpre : u <+: (List.replicate J c.toWord).flatten := by
    rw [hcword]
    exact hprefix.trans (flatten_replicate_prefix _ (Nat.le_max_right _ _))
  have hcopy : (List.replicate 180 c.toWord).flatten <+: u := by
    apply List.prefix_of_prefix_length_le (flatten_replicate_prefix _ (Nat.le_max_left _ _)) hpre
    rw [PowerRemainder.length_flatten_replicate, hclen]
    exact hlenNat.le
  have hnoD := IsPowerFreeModulo.not_next_rank_power_of_core (hcore (r + 1) le_rfl) hD c hc hrelC
  have hnoE := IsPowerFreeModulo.not_next_rank_power_of_core (hcore (r + 1) le_rfl) hE c hc hrelC
  have hnoMid : ¬(List.replicate 165 c.toWord).flatten <:+: middle :=
    fun h => hfree c hc hrelC M (h.trans hmid)
  rcases hside with hleft | hright
  · exact (not_replicate_infix_append c.toWord D.toWord middle 15 165 hnoD hnoMid)
      (hcopy.isInfix.trans hleft)
  · exact (not_replicate_infix_append c.toWord middle E.toWord 165 15 hnoMid hnoE)
      (hcopy.isInfix.trans hright)

/-- Beyond a fixed onset, these canonical powers are fixed by the next rank. -/
theorem canonical_power_eventually_fixed_next (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r + 1 → RankCoreHypotheses m n j triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r, (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (hfree : ∀ b : FreeGroup (Fin m), IsPrimitive b → b ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∃ M₀ : ℕ, 60 ≤ M₀ ∧ ∀ M, M₀ ≤ M →
      rankCanonicalForm n (r + 1) (a ^ M) = rankCanonicalForm n r (a ^ M) := by
  have h483 : 483 ≤ n := (Nat.le_add_right 483 8).trans hbound
  have hinterior : 165 ≤ rankImmediateThreshold n :=
    le_rankImmediateThreshold_of_twice_add_le (show 165 * 2 + 153 ≤ n from h483)
  obtain ⟨M₀, hM₀, hglobal⟩ :=
    canonical_power_eventually_not_hasLarge_next m n hm hn hbound r hcore a ha hcyc hnot hocc hfree
  have hprev : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles :=
    fun j hj => hcore j (hj.trans (Nat.le_succ r))
  obtain ⟨Y, X, _, _, ⟨D, vL, hD, hvL, hY⟩, ⟨E, vR, hE, hvR, hX⟩, hshape⟩ :=
    canonical_power_shape_with_boundaries m n hm hn hbound r hprev a ha hcyc hnot hocc
  refine ⟨M₀, hM₀, ?_⟩
  intro M hM
  let A := rankCanonicalForm n r (a ^ M)
  let N := M - 30
  let mid := vL ++ (List.replicate N a.toWord).flatten ++ vR
  have h60 : 60 ≤ M := hM₀.trans hM
  have h30 : 30 ≤ M := (Nat.le_add_right 30 30).trans h60
  have hword : A.toWord = D.toWord ++ mid ++ E.toWord := by
    change (rankCanonicalForm n r (a ^ M)).toWord = _
    rw [hshape M h60, hY, hX]
    simp only [mid, N, List.append_assoc]
  have hmid : mid <:+: (List.replicate M a.toWord).flatten :=
    canonical_power_middle_infix a.toWord vL vR M h30 hvL hvR
  have hnpos : 0 < n := (Nat.succ_pos 482).trans_le h483
  have hprimitive (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1)) : IsPrimitive b :=
    (root_properties_of_pow_mem_relators n (r + 1) hnpos (Nat.succ_pos _) b hb).1
  have hRank := hcore (r + 1) le_rfl
  have hbefore : ∀ j, j ≤ r + 1 - 1 → RankCoreHypotheses m n j triangles := by
    simpa only [Nat.add_sub_cancel] using hprev
  have hDfree (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord :=
    IsPowerFreeModulo.not_next_rank_power_of_core hRank hD b (hprimitive b hb) hb
  have hEfree (b : FreeGroup (Fin m)) (hb : b ^ n ∈ relators n (r + 1)) :
      ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord :=
    IsPowerFreeModulo.not_next_rank_power_of_core hRank hE b (hprimitive b hb) hb
  have hbounds : RankPowerBoundaryBounds n (r + 1) (rankImmediateThreshold n) A :=
    rankPowerBoundaryBounds_of_free_cuts hm hn hbound (Nat.succ_pos _) hbefore
      A D.toWord mid E.toWord hword hDfree
      (fun b hb h => hfree b (hprimitive b hb) hb M (h.trans hmid))
      hEfree hinterior (hglobal M hM)
  have hAcan : A ∈ canonicalWords n r := rankCanonicalForm_mem (hprev r le_rfl) _
  rw [← rankCanonicalForm_comp_of_core (hprev r le_rfl) hRank (Nat.le_succ r) (a ^ M)]
  exact hRank.fixed A (hRank.boundary_immediate (Nat.succ_pos _) A
    (by simpa only [Nat.add_sub_cancel] using hAcan) hbounds)

/-- Sixty copies already suffice for the two-cap estimate. The retained
middle need only exclude the next-rank 166th powers. -/
theorem canonical_power_not_hasLarge_next (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    (hcore : ∀ j, j ≤ r + 1 → RankCoreHypotheses m n j triangles) (a : FreeGroup (Fin m))
    (ha : IsPrimitive a) (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r, (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (hfree : ∀ b : FreeGroup (Fin m), IsPrimitive b → b ^ n ∈ relators n (r + 1) →
      ∀ N, ¬ (List.replicate 166 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∀ M, 60 ≤ M → ¬ HasLargeRankPower n (r + 1) 197 (rankCanonicalForm n r (a ^ M)) := by
  obtain ⟨Y, X, _, _, ⟨D, vL, hD, hvL, hY⟩, ⟨E, vR, hE, hvR, hX⟩, hshape⟩ :=
    canonical_power_shape_with_boundaries m n hm hn hbound r
      (fun j hj => hcore j (hj.trans (Nat.le_succ r))) a ha hcyc hnot hocc
  intro M hM hlarge
  obtain ⟨b, hb, _, hrel, k, u, hperiod, hword, hlen⟩ :=
    (hasLargeRankPower_iff n (r + 1) 197 (rankCanonicalForm n r (a ^ M))).mp hlarge
  let middle := vL ++ (List.replicate (M - 30) a.toWord).flatten ++ vR
  have htotal : (rankCanonicalForm n r (a ^ M)).toWord = D.toWord ++ middle ++ E.toWord := by
    rw [hshape M hM, hY, hX]
    simp only [middle, List.append_assoc]
  have hmid : middle <:+: (List.replicate M a.toWord).flatten :=
    canonical_power_middle_infix a.toWord vL vR M ((Nat.le_add_right 30 30).trans hM) hvL hvR
  have hnoD := IsPowerFreeModulo.not_next_rank_power_of_core (hcore (r + 1) le_rfl) hD b hb hrel
  have hnoE := IsPowerFreeModulo.not_next_rank_power_of_core (hcore (r + 1) le_rfl) hE b hb hrel
  have hnoMid : ¬ (List.replicate 166 b.toWord).flatten <:+: middle :=
    fun h => hfree b hb hrel M (h.trans hmid)
  rw [htotal] at hword
  have hSmall : u.length < 197 * b.toWord.length :=
    periodic_factor_length_lt_three_parts_one_reserve b.toWord D.toWord middle E.toWord
      15 166 15 k hnoD hnoMid hnoE u hword hperiod
  have hSmallQ : (u.length : ℚ) < 197 * b.toWord.length := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_lt (α := ℚ)).mpr hSmall
  exact hlen.not_ge hSmallQ.le

/-- When the 197 bound lies inside immediate canonicality, each of these
powers from onset sixty is fixed by the next rank. -/
theorem canonical_power_fixed_next (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 547 ≤ n) (r : ℕ)
    (hcore : ∀ j, j ≤ r + 1 → RankCoreHypotheses m n j triangles) (a : FreeGroup (Fin m))
    (ha : IsPrimitive a) (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r, (List.replicate 15 a.toWord).flatten <:+: A.toWord)
    (hfree : ∀ b : FreeGroup (Fin m), IsPrimitive b → b ^ n ∈ relators n (r + 1) →
      ∀ N, ¬ (List.replicate 166 b.toWord).flatten <:+: (List.replicate N a.toWord).flatten) :
    ∀ M, 60 ≤ M → rankCanonicalForm n (r + 1) (a ^ M) = rankCanonicalForm n r (a ^ M) := by
  intro M hM
  have hSmall := canonical_power_not_hasLarge_next m n hm hn
    ((Nat.le_add_right 491 56).trans hbound) r hcore a ha hcyc hnot hocc hfree M hM
  have hThresholdNat : 197 ≤ rankImmediateThreshold n :=
    le_rankImmediateThreshold_of_twice_add_le (show 197 * 2 + 153 ≤ n from hbound)
  have hThreshold : (197 : ℚ) ≤ (rankImmediateThreshold n : ℚ) := Nat.cast_le.mpr hThresholdNat
  have hMem : rankCanonicalForm n r (a ^ M) ∈ canonicalWords n (r + 1) := by
    apply (hcore (r + 1) le_rfl).immediate (Nat.zero_lt_succ r)
    · simpa only [Nat.add_sub_cancel] using rankCanonicalForm_mem (hcore r (Nat.le_succ r)) (a ^ M)
    · intro hlarge
      exact hSmall (hlarge.mono_threshold hThreshold)
  rw [← rankCanonicalForm_comp_of_core (hcore r (Nat.le_succ r))
    (hcore (r + 1) le_rfl) (Nat.le_succ r) (a ^ M)]
  exact (hcore (r + 1) le_rfl).fixed _ hMem

end BurnsideX.Proof
