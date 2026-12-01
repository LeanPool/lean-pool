/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

module

public import LeanPool.BurnsideX.Proof.Stabilization
public import LeanPool.BurnsideX.Proof.RelatorCoverage

/-!
# Powers: Persistence

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The completion-argument specialization of the first half of no-accumulation.
The repeated-squaring/minimal-bad-cyclic-core argument must prove this uniform
165-th-power exclusion. Its merging/Fine--Wilf contradiction uses normal-closure
membership, as approved. This substantial source proof is not a Basic law. -/
theorem periodic_core_power_free (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r) (hfree : ¬HasLargeRankPower n (r + 1) 44 A)
    (hnon : A ^ n ∉ Subgroup.normalClosure (⋃ i, relators n i))
    (b : FreeGroup (Fin m)) (hb : b ≠ 1) (hcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (_hconj : IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, relators n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, relators n i)) b))
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  have hfinite : A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) := by
    intro hnext
    exact hnon ((mem_normalClosure_iUnion_iff (relators n) _).mpr ⟨r + 1, hnext⟩)
  have hcoreFree : ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically A.toWord := by
    intro c hc hrel hsub
    have hsubA := hsub.trans (cyclicCore_isInfix A.toWord)
    have htwo : c.toWord ++ c.toWord <+: (List.replicate 45 c.toWord).flatten := by
      simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] using
        (flatten_replicate_prefix c.toWord (show 2 ≤ 45 by omega))
    have hcycc : FreeGroup.IsCyclicallyReduced c.toWord :=
      cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord (htwo.isInfix.trans hsubA)
    have hpos : (0 : ℚ) < (c.toWord.length : ℚ) := Nat.cast_pos.mpr
      (List.length_pos_iff.mpr (fun hw => hc.ne_one (FreeGroup.toWord_eq_nil_iff.mp hw)))
    apply hfree
    apply (hasLargeRankPower_iff n (r + 1) 44 A).mpr
    refine ⟨c, hc, hcycc, hrel, 45, (List.replicate 45 c.toWord).flatten,
      List.infix_refl _, hsubA, ?_⟩
    simpa only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] using
        mul_lt_mul_of_pos_right (by norm_num : (44 : ℚ) < 45) hpos
  exact periodic_core_power_free_of_core m n hm hn hbound r
    (fun j _ => rankCoreHypotheses m n hm hn hbound j) A hA hcoreFree hfinite b hb hcyc hshape

/-- The no-accumulation step, specialized to the canonical
word used in the completion argument. The strict bound 44 excludes all rank
`r+1` occurrences of measure at least 45 in its cyclic core. The period in the
power description stays unchanged; only its outer contexts and onset may change.
The source proof is `no_accumulation_of_powers_cor`, with normal-closure
membership in its contradiction case as approved by the user. -/
theorem periodic_core_persists_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r) (hfree : ¬HasLargeRankPower n (r + 1) 44 A)
    (hnon : A ^ n ∉ Subgroup.normalClosure (⋃ i, relators n i))
    (b : FreeGroup (Fin m))
    (hconj : IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, relators n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, relators n i)) b))
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n (r + 1) (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  have hnonb : b ^ n ∉ Subgroup.normalClosure (⋃ i, relators n i) :=
    fun hb => hnon (pow_mem_of_quotient_isConj _ A b n hconj hb)
  have hb : b ≠ 1 := by
    intro hb
    apply hnonb
    rw [hb, one_pow]
    exact Subgroup.one_mem _
  have hcycb : FreeGroup.IsCyclicallyReduced b.toWord := by
    obtain ⟨M, hM⟩ := exists_power_infix_of_periodic_description A b hshape 2
    apply cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord
    simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
      List.flatten_nil, List.append_nil] using hM
  have hfreeb := periodic_core_power_free m n hm hn hbound r A hA hfree hnon b hb hcycb hconj hshape
  obtain ⟨a, k, ha, hk, hroot⟩ := exists_primitive_root b hb
  have hcyca : FreeGroup.IsCyclicallyReduced a.toWord :=
    cyclicallyReduced_of_pow a k hk (hroot ▸ hcycb)
  have hprefix (N : ℕ) : (List.replicate N a.toWord).flatten <+:
      (List.replicate N b.toWord).flatten := by
    rw [hroot, flatten_replicate_word_pow a hcyca k N]
    apply flatten_replicate_prefix
    simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ k by omega)
  have hnonroot : a ^ n ∉ Subgroup.normalClosure (⋃ i, relators n i) := by
    intro haH
    apply hnonb
    have hpow : b ^ n = (a ^ n) ^ k := by
      rw [hroot, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
    rw [hpow]
    exact Subgroup.pow_mem _ haH k
  have hnot (s : ℕ) : a ^ n ∉ (⋃ i ≤ s, relators n i) := by
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨_, hai⟩ := Set.mem_iUnion.mp hi
    exact hnonroot (Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i, hai⟩))
  have hocc : ∃ B ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: B.toWord := by
    obtain ⟨M, hM⟩ := exists_power_infix_of_periodic_description A b hshape 15
    exact ⟨rankCanonicalForm n r (A ^ M),
      rankCanonicalForm_mem (rankCoreHypotheses m n hm hn hbound r) _,
      (hprefix 15).isInfix.trans hM⟩
  have hfreea : ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 c.toWord).flatten <:+: (List.replicate N a.toWord).flatten := by
    intro c hc hrel N hsub
    exact hfreeb c hc hrel N (hsub.trans (hprefix N).isInfix)
  obtain ⟨Mfix, hMfix, hfixed⟩ := canonical_power_eventually_fixed_next m n hm hn hbound r
    (fun j _ => rankCoreHypotheses m n hm hn hbound j) a ha hcyca (hnot r) hocc hfreea
  obtain ⟨Y, X, hrootshape⟩ := canonical_power_shape m n hm hn hbound r
    (fun j _ => rankCoreHypotheses m n hm hn hbound j) a ha hcyca (hnot r) hocc
  have hnextshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n (r + 1) (a ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) a.toWord).flatten ++ Z.toWord := by
    refine ⟨30, Mfix, Y, X, ?_⟩
    intro M hM
    rw [hfixed M hM]
    exact hrootshape M (hMfix.trans hM)
  have hoccNext : ∃ B ∈ canonicalWords n (r + 1),
      (List.replicate 15 a.toWord).flatten <:+: B.toWord := by
    obtain ⟨M, hM⟩ := exists_power_infix_of_periodic_description a a hnextshape 15
    exact ⟨rankCanonicalForm n (r + 1) (a ^ M),
      rankCanonicalForm_mem (rankCoreHypotheses m n hm hn hbound (r + 1)) _, hM⟩
  obtain ⟨Kold, Mbase, L, R, hshapeOld⟩ := hshape
  apply periodic_shape_of_power_root m n hm hn hbound (r + 1)
    (fun j _ => rankCoreHypotheses m n hm hn hbound j) a b A L R ha hcyca k hk hroot
    (hnot (r + 1)) hoccNext Kold Mbase
  intro M hM
  have hgroup : rankCanonicalForm n r (A ^ M) = L * b ^ (M - Kold) * R := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (hshapeOld M hM)
  have heq := (rankCanonicalForm_preserves_coset
    (rankCoreHypotheses m n hm hn hbound r) (A ^ M)).symm.trans
      (congrArg (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))) hgroup)
  exact QuotientGroup.eq_iff_div_mem.mpr
    (rankNormalClosure_mono (Nat.le_succ r) (QuotientGroup.eq_iff_div_mem.mp heq))

/-- Higher obligation: the persistent periodic core in `can_of_nth_powers`.
Its proof must combine finite high-rank support with IH 13 and the supplied
no-accumulation argument; this is not a Basic property of any deferred object. -/
theorem exists_persistent_period (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (x : FreeGroup (Fin m))
    (hx : x ^ n ∉ Subgroup.normalClosure (⋃ r, relators n r)) :
    ∃ b : FreeGroup (Fin m), b ≠ 1 ∧ FreeGroup.IsCyclicallyReduced b.toWord ∧
      (∀ i, ∃ A ∈ canonicalWords n i,
        (List.replicate 15 b.toWord).flatten <:+: A.toWord) ∧
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) x)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) b) := by
  let A := canonicalForm n x
  have hA : ∀ i, A ∈ canonicalWords n i :=
    canonicalForm_mem_canonicalWords m n hm hn hbound x
  have hcoset : QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) A =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) x :=
    canonicalForm_preserves_coset m n hm hn hbound x
  have hnon : A ^ n ∉ Subgroup.normalClosure (⋃ i, relators n i) := by
    intro hAn
    apply hx
    apply (QuotientGroup.eq_one_iff _).mp
    change QuotientGroup.mk' (Subgroup.normalClosure (⋃ r, relators n r)) (x ^ n) = 1
    rw [map_pow, ← hcoset, ← map_pow]
    exact (QuotientGroup.eq_one_iff _).mpr hAn
  have h44 : (1 : ℚ) ≤ 44 :=
    (Nat.cast_le (α := ℚ) (m := 1) (n := 44)).mpr (Nat.le_add_right 1 43)
  obtain ⟨R, hR⟩ := exists_high_rank_power_bound m n hm hn hbound A 44 h44
  have hnonR : A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ R, relators n i) := by
    intro hRmem
    exact hnon ((mem_normalClosure_iUnion_iff (relators n) _).mpr ⟨R, hRmem⟩)
  obtain ⟨K, M₀, W, Z, b, hshape, hconjR⟩ :=
    (rankHypotheses m n hm hn hbound R).powers A hnonR
  have hconj : IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, relators n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i, relators n i)) b) := by
    apply quotient_isConj_mono (N := Subgroup.normalClosure (⋃ i ≤ R, relators n i))
      ?_ A b hconjR
    intro y hy
    exact (mem_normalClosure_iUnion_iff (relators n) y).mpr ⟨R, hy⟩
  have hall : ∀ j, R ≤ j → ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n j (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨K, M₀, W, Z, hshape⟩
    | succ j hj ih =>
      exact periodic_core_persists_succ m n hm hn hbound j A (hA j)
        (hR (j + 1) (hj.trans (Nat.le_succ j))) hnon b hconj ih
  have hb : b ≠ 1 := by
    intro hb
    apply hnon
    apply pow_mem_of_quotient_isConj _ A b n hconj
    rw [hb, one_pow]
    exact Subgroup.one_mem _
  have hcyc : FreeGroup.IsCyclicallyReduced b.toWord := by
    obtain ⟨M, hM⟩ := exists_power_infix_of_periodic_description A b (hall R le_rfl) 2
    have hdouble : b.toWord ++ b.toWord <:+:
        (rankCanonicalForm n R (A ^ M)).toWord := by
      simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] using hM
    exact cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord hdouble
  refine ⟨b, hb, hcyc, ?_, ?_⟩
  · intro i
    obtain ⟨M, hM⟩ := exists_power_infix_of_periodic_description A b
      (hall (max i R) (le_max_right _ _)) 15
    refine ⟨rankCanonicalForm n (max i R) (A ^ M), ?_, hM⟩
    exact canonicalWords_antitone (rankCoreHypotheses m n hm hn hbound) i (max i R)
      (le_max_left _ _) (rankCanonicalForm_mem (rankCoreHypotheses m n hm hn hbound _) _)
  · rw [← hcoset]
    exact hconj

end BurnsideX.Proof
