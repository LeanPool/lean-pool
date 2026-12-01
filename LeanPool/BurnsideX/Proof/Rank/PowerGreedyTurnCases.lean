/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PowerGreedyPositionedMark
public import LeanPool.BurnsideX.Proof.Rank.PowerMarkedPeriodBound

/-! # Immediate local cases of cyclic power descent -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble Cases 1--3 of `lem:greedy powers` over their common positioned
mark and the two actual body-length branches. One oversized periodic
occurrence either yields the quantitative simultaneous-turn descent or an
actual one-period canonical representative with a small cyclic core or
the worst-case 169 bound. The numerical descent is on the opaque paper cost. -/
theorem exists_rank_periodic_greedy_turn_outcome (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (M : ℕ) (hM : 1 ≤ M) (hlarge : HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (B ^ M)) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      ((IsCyclicallyCanonical n r C ∧ rankCyclicOccurrenceCost n (r + 1) C +
          ((n : ℚ) - 490) ≤ rankCyclicOccurrenceCost n (r + 1) B) ∨
        (C ∈ canonicalWords n r ∧
          ((∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
            ¬HasLargeRankPower n (r + 1) 169 C))) := by
  obtain ⟨A, X, Y, L, u, R, N, a, J, hmark⟩ := exists_rank_greedy_positioned_mark
    m n hm hn hbound r hr triangles hprev hcore B hB hnon M hM hlarge
  by_cases hshort : u.length ≤ B.toWord.length
  · exact rank_greedy_outcome_of_short_periodic_mark m n hm hn hbound r hr triangles hprev hcore
        B A hB hnon X Y L u R N a J hmark hshort
  · exact rank_greedy_outcome_of_long_periodic_mark m n hm hn hbound r hr triangles hprev hcore
      B A hB hnon X Y L u R N a J hmark (by omega)

/-- Assemble the marked-core power lemma in the bounded output cases from
the existing actual square smoothing and the sharp periodic-merging dichotomy. A
169-bounded canonical word whose cyclic core is not 45-free has a uniformly
353-bounded cyclically canonical periodic representative. The alternative
primitive-relator power is excluded through the finite normal closure. -/
theorem exists_rank_bounded_canonical_power_core (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (C : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n r)
    (hnon : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hbounded : ¬HasLargeRankPower n (r + 1) 169 C)
    (hnotfree : ¬∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) :
    ∃ D : FreeGroup (Fin m), IsCyclicallyCanonical n r D ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) D) ∧
      ∀ M : ℕ, 1 ≤ M → ¬HasLargeRankPower n (r + 1) 353 (D ^ M) := by
  have hex : ∃ a : FreeGroup (Fin m), IsPrimitive a ∧ a ^ n ∈ relators n (r + 1) ∧
      (List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord := by
    simpa only [not_forall, not_imp, not_not, exists_prop] using hnotfree
  obtain ⟨a, ha, hrel, hmarker⟩ := hex
  have hnot : a ^ n ∉ (⋃ i ≤ r, relators n i) := by
    simpa only [Nat.add_sub_cancel] using hcore.rel_not_mem_earlier _ hrel
  have hreal := ((hprev r le_rfl).triangle C hC C hC).1
  generalize htuple : triangles r C C = tuple at hreal
  obtain ⟨p, q, X, d₁, d₂, d₃⟩ := tuple
  obtain ⟨M, hcut, hM, hpowers⟩ := TriangleRealizes.canonical_powers_of_marked_core
    (hprev r le_rfl).toRankCoreHypotheses hC hreal a ha hnot hmarker
  let E := FreeGroup.reduceCyclically.conjugator C.toWord ++ d₂.toWord ++ M
  let F := d₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator C.toWord)
  let D := FreeGroup.mk (d₃.toWord ++ M)
  have hpower (N : ℕ) : (rankCanonicalForm n r (C ^ (N + 1))).toWord =
      E ++ (List.replicate N (d₃.toWord ++ M)).flatten ++ F := by
    simpa only [E, F, List.append_assoc] using hpowers N
  have hdouble : (d₃.toWord ++ M) ++ (d₃.toWord ++ M) <:+:
      (rankCanonicalForm n r (C ^ (2 + 1))).toWord := by
    refine ⟨E, F, ?_⟩
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using (hpower 2).symm
  have hrawcyc := cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord hdouble
  have hD : D.toWord = d₃.toWord ++ M := by
    rw [FreeGroup.toWord_mk, hrawcyc.isReduced.reduce_eq]
  have hcyc : FreeGroup.IsCyclicallyReduced D.toWord := by rw [hD]; exact hrawcyc
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
  have hMlen := hM.length_le
  simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
    nsmul_eq_mul, Nat.cast_id] at hMlen
  have hne : D ≠ 1 := by
    intro hzero
    have hlen := congrArg List.length hD
    rw [hzero, FreeGroup.toWord_one, List.length_nil, List.length_append] at hlen
    omega
  have hEF : FreeGroup.IsReduced (E ++ F) := by
    have hw := hpower 0
    simp only [List.replicate_zero, List.flatten_nil, List.append_nil] at hw
    rw [← hw]
    exact FreeGroup.isReduced_toWord
  let W := FreeGroup.mk E
  let Z := FreeGroup.mk F
  have hW : W.toWord = E := by rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq
      hEF.left_of_append]
  have hZ : Z.toWord = F := by rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq
      hEF.right_of_append]
  have hshape : ∀ N, 1 ≤ N → (rankCanonicalForm n r (C ^ N)).toWord =
      W.toWord ++ (List.replicate (N - 1) D.toWord).flatten ++ Z.toWord := by
    intro N hN
    rw [hW, hZ, hD]
    simpa only [Nat.sub_add_cancel hN] using hpower (N - 1)
  have hconjOld := rank_periodic_description_isConj m n hm hn hbound r
    (hprev r le_rfl).toRankCoreHypotheses C D ⟨1, 1, W, Z, hshape⟩
  have hconj := quotient_isConj_mono (rankNormalClosure_mono (Nat.le_succ r)) C D hconjOld
  have hnonD : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun h => hnon (pow_mem_of_quotient_isConj _ C D n hconj h)
  have hnonDOld : D ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
    fun h => hnonD (rankNormalClosure_mono (Nat.le_succ r) h)
  have hcyclic := cyclically_canonical_of_eventual_rank_power_shape m n r triangles
    (hprev r le_rfl).toRankCoreHypotheses C D ⟨1, 1, W, Z, hshape⟩ hnonDOld
  rcases rank_marked_square_period_bound_or_relator_power m n hm hn hbound r hr triangles
      hprev hcore C p q X d₁ d₂ d₃ D M hC hreal hcut hD hcyc hne 169 (Nat.le_add_left 15 154)
          hbounded with hgood | hbad
  · exact ⟨D, hcyclic, hconj, hgood⟩
  · obtain ⟨b, hb, hbn, k, hk, hDb⟩ := hbad
    apply False.elim
    apply hnonD
    have hmem : b ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
      Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨r + 1, Set.mem_iUnion.mpr ⟨le_rfl, hbn⟩⟩)
    apply pow_mem_of_quotient_isConj _ D (b ^ k) n
      ((QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))).map_isConj hDb)
    rw [← pow_mul, Nat.mul_comm k n, pow_mul]
    exact Subgroup.pow_mem _ hmem k

end BurnsideX.Proof
