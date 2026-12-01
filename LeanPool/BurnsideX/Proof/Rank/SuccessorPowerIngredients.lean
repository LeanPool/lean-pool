/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.NoAccumulation
public import LeanPool.BurnsideX.Proof.Powers.NextRank
public import LeanPool.BurnsideX.Proof.Rank.SuccessorPowerDescent
public import LeanPool.BurnsideX.Proof.Rank.SuccessorPowerPreparation
public import LeanPool.BurnsideX.Proof.Rank.GeometryPeriodicLocality

/-! # Immediate ingredients of the successor-power proof

These four ingredients are assembled together over their named local
children. Existing bounded context theorems prove the two endpoint bridges;
greedy descent and uniformly bounded normalization expose the next Higher
layer. The period of an IH 13 description is never assumed primitive.
All vanishing assertions concern the finite-rank normal closure.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble `lem:greedy powers` by strong induction on the actual cyclic
cost. Cyclically reducing and turning periodic
long occurrences gives a conjugate with either a 45-free cyclic core or
uniformly (mu-15)-bounded powers, where mu=n-123. The conjugacy is in the
finite next-rank quotient, including in the nonprimitive-period case. -/
theorem exists_rank_greedy_power_conjugate (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (B : FreeGroup (Fin m)) (hB : IsCyclicallyCanonical n r B)
    (hnon : B ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) :
    ∃ C : FreeGroup (Fin m),
      IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) B)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
      ((C ∈ canonicalWords n r ∧
          ∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∈ relators n (r + 1) →
            ¬(List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
        (IsCyclicallyCanonical n r C ∧ ∀ M : ℕ, 1 ≤ M →
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (C ^ M))) := by
  classical
  let cost : FreeGroup (Fin m) → ℕ := fun X =>
    ⌊rankCyclicOccurrenceCost n (r + 1) X⌋₊
  suffices h : ∀ j, ∀ X : FreeGroup (Fin m), cost X = j →
      IsCyclicallyCanonical n r X →
      X ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) →
      ∃ C : FreeGroup (Fin m),
        IsConj (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) X)
          (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C) ∧
        ((C ∈ canonicalWords n r ∧
            ∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∈ relators n (r + 1) →
              ¬(List.replicate 45 a.toWord).flatten <:+: FreeGroup.reduceCyclically C.toWord) ∨
          (IsCyclicallyCanonical n r C ∧ ∀ M : ℕ, 1 ≤ M →
            ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (C ^ M))) by
    exact h (cost B) B rfl hB hnon
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro X hcostX hX hnonX
    obtain ⟨Y, hconjXY, hterminal | ⟨hY, hdrop⟩⟩ := exists_rank_power_greedy_step
      m n hm hn hbound r hr triangles hprev hcore X hX hnonX
    · exact ⟨Y, hconjXY, hterminal⟩
    · change cost Y < cost X at hdrop
      have hnonY : Y ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
        fun h => hnonX (pow_mem_of_quotient_isConj _ X Y n hconjXY h)
      obtain ⟨C, hconjYC, hterminal⟩ := ih (cost Y) (by omega) Y rfl hY hnonY
      exact ⟨C, hconjXY.trans hconjYC, hterminal⟩

/-- The endpoint part of no-accumulation follows from the existing bounded
next-rank and fixed-context theorems: once all powers of the
chosen old period are 165-free at the next rank, preceding-rank prefix
triangles and periodic locality normalize only its fixed endpoint contexts.
The chosen, possibly nonprimitive period stays exactly the same. -/
theorem exists_rank_power_shape_of_free_period (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (C b : FreeGroup (Fin m)) (_hC : C ∈ canonicalWords n r)
    (_hnon : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hb : IsCyclicallyCanonical n r b)
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (C ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord)
    (hfree : ∀ a : FreeGroup (Fin m), IsPrimitive a → a ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 a.toWord).flatten <:+: (List.replicate N b.toWord).flatten) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n (r + 1) (C ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  have hcores : ∀ i, i ≤ r + 1 → RankCoreHypotheses m n i triangles := by
    intro i hi
    by_cases hir : i ≤ r
    · exact (hprev i hir).toRankCoreHypotheses
    · have heq : i = r + 1 := by omega
      subst i
      exact hcore
  obtain ⟨a, k, ha, hacyc, hk, hroot, hnot, hocc⟩ :=
    primitive_context_data_of_cyclically_canonical n r (by omega) b hb
  have hfreeA : ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 c.toWord).flatten <:+: (List.replicate N a.toWord).flatten := by
    intro c hc hrel N hsub
    have hNK : N ≤ k * N := by
      simpa only [one_mul] using Nat.mul_le_mul_right N (show 1 ≤ k by omega)
    have hp := flatten_replicate_prefix a.toWord hNK
    have hrep := flatten_replicate_word_pow a hacyc k N
    rw [← hroot] at hrep
    rw [← hrep] at hp
    exact hfree c hc hrel N (hsub.trans hp.isInfix)
  have hnotNext : a ^ n ∉ (⋃ i ≤ r + 1, relators n i) := by
    intro hearly
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hearly
    obtain ⟨hiNext, hrel⟩ := Set.mem_iUnion.mp hi
    by_cases hiOld : i ≤ r
    · exact hnot (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiOld, hrel⟩⟩)
    · have heq : i = r + 1 := by omega
      subst i
      exact hfreeA a ha hrel 165 (List.infix_refl _)
  obtain ⟨Y, X, _, _, _, _, hboundary⟩ := canonical_power_shape_with_boundaries
    m n hm hn hbound r (fun i hi => hcores i (hi.trans (Nat.le_succ r))) a ha hacyc hnot hocc
  obtain ⟨Mfix, hMfix, hfixed⟩ :=
    canonical_power_eventually_fixed_next m n hm hn hbound r hcores a ha hacyc hnot hocc hfreeA
  have hoccNext : ∃ D ∈ canonicalWords n (r + 1),
      (List.replicate 15 a.toWord).flatten <:+: D.toWord := by
    refine ⟨rankCanonicalForm n (r + 1) (a ^ Mfix), rankCanonicalForm_mem hcore _, ?_⟩
    rw [hfixed Mfix le_rfl, hboundary Mfix hMfix]
    have hcopies : 15 ≤ Mfix - 30 :=
      Nat.le_sub_of_add_le ((show 45 ≤ 60 from Nat.le_add_right 45 15).trans hMfix)
    exact (flatten_replicate_prefix a.toWord hcopies).isInfix.trans ⟨Y.toWord, X.toWord, rfl⟩
  obtain ⟨K, M₀, W, Z, hshape⟩ := hshape
  have hquot := quotient_power_eq_of_rank_power_shape (hprev r le_rfl).toRankCoreHypotheses
    C b W Z K M₀ hshape
  apply periodic_shape_of_power_root m n hm hn hbound (r + 1) hcores a b C W Z
    ha hacyc k hk hroot hnotNext hoccNext K M₀
  intro M hM
  exact QuotientGroup.eq_iff_div_mem.mpr (rankNormalClosure_mono (Nat.le_succ r)
    (QuotientGroup.eq_iff_div_mem.mp (hquot M hM)))

/-- Assemble `periodic_can_subword` in the bounded branch of `prop:IH 18`:
the uniform bound on every positive power leaves a common periodic interior
whose next-rank normalization has fixed endpoint contexts and one fixed
period. No primitive-root or raw-relator membership conclusion is asserted. -/
theorem exists_rank_power_shape_of_bounded_powers (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (C : FreeGroup (Fin m)) (hC : IsCyclicallyCanonical n r C)
    (hnon : C ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hbounded : ∀ M : ℕ, 1 ≤ M →
      ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 138) (C ^ M)) :
    ∃ b : FreeGroup (Fin m), ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n (r + 1) (C ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  obtain ⟨a, k, ha, hacyc, hk, hroot, _, _⟩ :=
    primitive_context_data_of_cyclically_canonical n r (by omega) C hC
  have hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i) := by
    intro hearly
    apply hnon
    have han : a ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
      Subgroup.subset_normalClosure hearly
    have heq : C ^ n = (a ^ n) ^ k := by
      rw [hroot, ← pow_mul, ← pow_mul, Nat.mul_comm k n]
    rw [heq]
    exact Subgroup.pow_mem _ han k
  obtain ⟨L, R, δ, Nbase, Mbase, hbase, hscan, hquot⟩ := exists_rank_semicanonical_power_contexts
    m n hm hn hbound r hr triangles hprev C a ha hacyc k hk hroot hnot hC hbounded
  have hnormal : RankNormalizationHypotheses m n (r + 1) := {
    image := hcore.image
    nested := hcore.nested
    immediate := hcore.immediate
    fixed := hcore.fixed
    inv := hcore.inv
    classify := hcore.classify
    subword_ne_one := hcore.subword_ne_one }
  obtain ⟨b, γ, N₀, W, Z, _, hnormalShape⟩ := exists_rank_periodic_normalization_succ
    m n hm hn hbound r hr triangles hprev hnormal a L R ha hnot Nbase hbase hscan
  obtain ⟨K, M₀, W', Z', hshape⟩ := rank_power_shape_of_sampled_periodic_contexts
    hcore C a b L R W Z k δ γ N₀ Mbase hk hquot hnormalShape
  exact ⟨b ^ k, K, M₀, W', Z', hshape⟩

/-- The final conjugating-context step of `prop:IH 18`: normalizing
the fixed conjugating contexts changes only the fixed caps and onset of an
already constructed periodic description. It retains its exact period. -/
theorem exists_rank_power_shape_of_conjugating_contexts (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (_hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hcore : RankCoreHypotheses m n (r + 1) triangles)
    (A C b : FreeGroup (Fin m)) (hb : IsCyclicallyCanonical n (r + 1) b)
    (hconj : IsConj
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) A)
      (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) C))
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n (r + 1) (C ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n (r + 1) (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord := by
  have hcores : ∀ i, i ≤ r + 1 → RankCoreHypotheses m n i triangles := by
    intro i hi
    by_cases hir : i ≤ r
    · exact (hprev i hir).toRankCoreHypotheses
    · have heq : i = r + 1 := by omega
      subst i
      exact hcore
  obtain ⟨a, k, ha, hacyc, hk, hroot, hnot, hocc⟩ :=
    primitive_context_data_of_cyclically_canonical n (r + 1) (by omega) b hb
  let H := Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i)
  let q := QuotientGroup.mk' H
  obtain ⟨y, hy⟩ := isConj_iff.mp hconj.symm
  obtain ⟨Y, hY⟩ := QuotientGroup.mk'_surjective H y
  have hconjugate : q A = q (Y * C * Y⁻¹) := by
    simpa only [q, map_mul, map_inv, hY] using hy.symm
  obtain ⟨K, M₀, W, Z, hshape⟩ := hshape
  have hquotC := quotient_power_eq_of_rank_power_shape hcore C b W Z K M₀ hshape
  apply periodic_shape_of_power_root m n hm hn hbound (r + 1) hcores
    a b A (Y * W) (Z * Y⁻¹) ha hacyc k hk hroot hnot hocc K M₀
  intro M hM
  have hpower : q (A ^ M) = q (Y * C ^ M * Y⁻¹) := by
    have h := congrArg (fun z => z ^ M) hconjugate
    simpa only [map_pow, map_mul, map_inv, conj_pow] using h
  have hshapeQ : q (C ^ M) = q (W * b ^ (M - K) * Z) := hquotC M hM
  change q (A ^ M) = q ((Y * W) * b ^ (M - K) * (Z * Y⁻¹))
  rw [hpower]
  simpa only [map_mul, map_inv, mul_assoc] using
    congrArg (fun z => q Y * z * (q Y)⁻¹) hshapeQ

end BurnsideX.Proof
