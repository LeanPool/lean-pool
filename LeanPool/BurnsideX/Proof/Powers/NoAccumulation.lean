/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.Description
public import LeanPool.BurnsideX.Proof.Powers.Quotients
public import LeanPool.BurnsideX.ART.Word.CyclicContexts
public import LeanPool.BurnsideX.Proof.Word.FourPiecePowerMerging

/-!
# Powers: NoAccumulation

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The first branch of no-accumulation: if every repeated-squaring cyclic core
excludes next-rank 45-th powers, then all powers of the eventual period exclude
165-th powers. Only the core laws at the current rank are used. -/
theorem periodic_core_power_free_of_square_cores (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    (hcore : RankCoreHypotheses m n r triangles)
    (A b : FreeGroup (Fin m)) (hb : b ≠ 1)
    (hcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hnon : A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord)
    (hcores : ∀ s : ℕ, ∀ c : FreeGroup (Fin m), IsPrimitive c →
      c ^ n ∈ relators n (r + 1) → ¬(List.replicate 45 c.toWord).flatten <:+:
        FreeGroup.reduceCyclically (rankCanonicalForm n r (A ^ (2 ^ s))).toWord) :
    ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  have hconj := rank_periodic_description_isConj m n hm hn hbound r hcore A b hshape
  have hconjnext := quotient_isConj_mono (rankNormalClosure_mono (Nat.le_succ r)) A b hconj
  have hnonb : b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    fun hbn => hnon (pow_mem_of_quotient_isConj _ A b n hconjnext hbn)
  obtain ⟨K, M₀, W, Z, hshape⟩ := hshape
  let D := 2 * (max W.toWord.length Z.toWord.length + b.toWord.length) + 4 * b.toWord.length
  let s := M₀ + K + D
  have hs : s < (2 : ℕ) ^ s := Nat.lt_two_pow_self
  have hslarge : M₀ + K + D < 2 ^ s := hs
  have hM₀ : M₀ ≤ 2 ^ s := by omega
  have hD : D ≤ 2 ^ s - K := by omega
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr
    (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h))
  have hmul : 2 ^ s - K ≤ (2 ^ s - K) * b.toWord.length := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2 ^ s - K) (show 1 ≤ b.toWord.length by
        omega)
  have hsurvive := replicate_three_infix_cyclicCore_of_context b hb W.toWord Z.toWord
    (2 ^ s - K) (hD.trans hmul)
  rw [← hshape (2 ^ s) hM₀] at hsurvive
  intro c hc hrel N hpower
  have hfree : ¬(List.replicate 45 c.toWord).flatten <:+: (List.replicate 3 b.toWord).flatten :=
    fun h => hcores s c hc hrel (h.trans hsurvive)
  have htwo : c.toWord ++ c.toWord <+: (List.replicate 165 c.toWord).flatten := by
    have heq : (List.replicate 2 c.toWord).flatten = c.toWord ++ c.toWord := by
      simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil]
    rw [← heq]
    exact flatten_replicate_prefix c.toWord (show 2 ≤ 165 from Nat.le_add_right 2 163)
  have hccyc := cyclicallyReduced_of_repeated_infix _ _ (hcyc.flatten_replicate N).isReduced
    (htwo.isInfix.trans hpower)
  have hcn : c ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr
      ⟨r + 1, Set.mem_iUnion.mpr ⟨le_rfl, hrel⟩⟩)
  exact not_long_power_infix_of_three_power_free _ n b c hcyc hccyc hc hcn hnonb hfree N hpower

/-- Higher obligation: the finite-stage first half of no-accumulation. Its input
contains only IH 1--12 through the next rank and an existing power description.
It must be proved without calling the global rank-realization theorem, so it can
later be used to establish IH 13 in the simultaneous induction. -/
theorem periodic_core_power_free_of_core (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ)
    (hcore : ∀ j, j ≤ r + 1 → RankCoreHypotheses m n j triangles)
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (hfree : ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ¬(List.replicate 45 c.toWord).flatten <:+: FreeGroup.reduceCyclically A.toWord)
    (hnon : A ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i))
    (b : FreeGroup (Fin m)) (hb : b ≠ 1) (hcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hshape : ∃ K M₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      ∀ M, M₀ ≤ M → (rankCanonicalForm n r (A ^ M)).toWord =
        W.toWord ++ (List.replicate (M - K) b.toWord).flatten ++ Z.toWord) :
    ∀ c : FreeGroup (Fin m), IsPrimitive c → c ^ n ∈ relators n (r + 1) →
      ∀ N, ¬(List.replicate 165 c.toWord).flatten <:+: (List.replicate N b.toWord).flatten := by
  classical
  by_cases hcores : ∀ s : ℕ, ∀ c : FreeGroup (Fin m), IsPrimitive c →
      c ^ n ∈ relators n (r + 1) → ¬(List.replicate 45 c.toWord).flatten <:+:
        FreeGroup.reduceCyclically (rankCanonicalForm n r (A ^ (2 ^ s))).toWord
  · exact periodic_core_power_free_of_square_cores m n hm hn hbound r
      (hcore r (Nat.le_succ r)) A b hb hcyc hnon hshape hcores
  · have hex : ∃ t : ℕ, ∃ c : FreeGroup (Fin m), IsPrimitive c ∧
        c ^ n ∈ relators n (r + 1) ∧ (List.replicate 45 c.toWord).flatten <:+:
          FreeGroup.reduceCyclically (rankCanonicalForm n r (A ^ (2 ^ t))).toWord := by
      simpa only [not_forall, not_imp, not_not, exists_prop] using hcores
    let t := Nat.find hex
    obtain ⟨c, hc, hrel, hbad⟩ := Nat.find_spec hex
    have htpos : 0 < t := by
      by_contra ht
      have htzero : Nat.find hex = 0 := by change t = 0; omega
      rw [htzero, pow_zero, pow_one, (hcore r (Nat.le_succ r)).fixed A hA] at hbad
      exact hfree c hc hrel hbad
    have hprev : ∀ d : FreeGroup (Fin m), IsPrimitive d → d ^ n ∈ relators n (r + 1) →
        ¬(List.replicate 45 d.toWord).flatten <:+:
          FreeGroup.reduceCyclically (rankCanonicalForm n r (A ^ (2 ^ (t - 1)))).toWord := by
      intro d hd hdrel hdsub
      exact Nat.find_min hex (show t - 1 < Nat.find hex by change t - 1 < t; omega)
        ⟨d, hd, hdrel, hdsub⟩
    let Aprev := rankCanonicalForm n r (A ^ (2 ^ (t - 1)))
    have hAprev : Aprev ∈ canonicalWords n r := rankCanonicalForm_mem (hcore r (Nat.le_succ r)) _
    have hnext : rankCanonicalForm n r (Aprev * Aprev) = rankCanonicalForm n r (A ^ (2 ^ t)) := by
      dsimp only [Aprev]
      rw [rankCanonicalForm_mul_left (hcore r (Nat.le_succ r)),
        rankCanonicalForm_mul_right (hcore r (Nat.le_succ r)), ← pow_add]
      have hexp : 2 ^ (t - 1) + 2 ^ (t - 1) = 2 ^ t := by
        calc
          _ = 2 ^ (t - 1) * 2 := (Nat.mul_two _).symm
          _ = 2 ^ (t - 1 + 1) := (pow_succ 2 (t - 1)).symm
          _ = _ := by rw [Nat.sub_add_cancel htpos]
      rw [hexp]
    have hprevmarker : (List.replicate 15 c.toWord).flatten <:+:
        FreeGroup.reduceCyclically Aprev.toWord := by
      by_contra hno
      have hbound := cyclicCore_square_power_free
        (fun j hj => hcore j (hj.trans (Nat.le_succ r))) Aprev hAprev c hc
        ((hcore (r + 1) le_rfl).rel_not_mem_earlier _ hrel) hno
      rw [hnext] at hbound
      exact hbound hbad
    have hnot : c ^ n ∉ (⋃ i ≤ r, relators n i) :=
      (hcore (r + 1) le_rfl).rel_not_mem_earlier _ hrel
    have hreal₀ := ((hcore r (Nat.le_succ r)).triangle Aprev hAprev Aprev hAprev).1
    generalize htuple₀ : triangles r Aprev Aprev = tuple₀ at hreal₀
    obtain ⟨p₀, q₀, X₀, e₁, e₂, e₃⟩ := tuple₀
    obtain ⟨htri₀, _, _, _, hcan₀⟩ :=
      (triangleRealizes_iff n r Aprev Aprev p₀ q₀ X₀ e₁ e₂ e₃).mp hreal₀
    obtain ⟨hleft₀, hright₀⟩ := hreal₀.square_body_decompositions
    let P₀ := FreeGroup.reduceCyclically.conjugator Aprev.toWord
    obtain ⟨U, V, hp₀, hq₀, hU, hV⟩ := smoothing_ends_of_marker
      (List.replicate 15 c.toWord).flatten P₀ (FreeGroup.reduceCyclically Aprev.toWord)
      (FreeGroup.invRev P₀) p₀.toWord q₀.toWord e₁.toWord e₂.toWord hleft₀ hright₀
      ((isPowerFreeModulo_iff n r 15 e₁).mp htri₀.free.1 c hc hnot)
      ((isPowerFreeModulo_iff n r 15 e₂).mp htri₀.free.2.1 c hc hnot) hprevmarker
    let At := rankCanonicalForm n r (A ^ (2 ^ t))
    have hAt : At ∈ canonicalWords n r := rankCanonicalForm_mem (hcore r (Nat.le_succ r)) _
    have hAtword : At.toWord = P₀ ++ (U ++ e₃.toWord ++ V) ++ FreeGroup.invRev P₀ := by
      rw [hp₀, hq₀, hnext] at hcan₀
      simpa only [List.append_assoc] using hcan₀
    have hAtcore : FreeGroup.reduceCyclically At.toWord <:+: U ++ e₃.toWord ++ V := by
      rw [hAtword, reduceCyclically_conjugate]
      exact cyclicCore_isInfix _
    have hreal₁ := ((hcore r (Nat.le_succ r)).triangle At hAt At hAt).1
    generalize htuple₁ : triangles r At At = tuple₁ at hreal₁
    obtain ⟨p₁, q₁, X₁, d₁, d₂, d₃⟩ := tuple₁
    have htri₁ := ((triangleRealizes_iff n r At At p₁ q₁ X₁ d₁ d₂ d₃).mp hreal₁).1
    obtain ⟨M, hAtdecomp, hM, hpowers⟩ :=
      TriangleRealizes.canonical_powers_of_marked_core (hcore r (Nat.le_succ r))
        hAt hreal₁ c hc hnot hbad
    have hMparts : M <:+: U ++ e₃.toWord ++ V :=
      (show M <:+: FreeGroup.reduceCyclically At.toWord from ⟨d₂.toWord, d₁.toWord,
          hAtdecomp.symm⟩).trans hAtcore
    obtain ⟨U₁, E₁, V₁, hMword, hU₁, hE₁, hV₁⟩ :=
      exists_infix_three_parts M U e₃.toWord V hMparts
    let E := FreeGroup.reduceCyclically.conjugator At.toWord ++ d₂.toWord ++ M
    let F := d₁.toWord ++ FreeGroup.invRev (FreeGroup.reduceCyclically.conjugator At.toWord)
    let v : FreeGroup (Fin m) := FreeGroup.mk (d₃.toWord ++ M)
    have hpowers' (N : ℕ) : (rankCanonicalForm n r (At ^ (N + 1))).toWord =
        E ++ (List.replicate N (d₃.toWord ++ M)).flatten ++ F := by
      simpa only [E, F, List.append_assoc] using hpowers N
    have hvdouble : (d₃.toWord ++ M) ++ (d₃.toWord ++ M) <:+:
        (rankCanonicalForm n r (At ^ (2 + 1))).toWord := by
      refine ⟨E, F, ?_⟩
      simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
        List.flatten_nil, List.append_nil] using (hpowers' 2).symm
    have hvrawcyc := cyclicallyReduced_of_repeated_infix _ _ FreeGroup.isReduced_toWord hvdouble
    have hvword : v.toWord = d₃.toWord ++ M := by rw [FreeGroup.toWord_mk,
        hvrawcyc.isReduced.reduce_eq]
    have hvcyc : FreeGroup.IsCyclicallyReduced v.toWord := by rw [hvword]; exact hvrawcyc
    have hcpos : 0 < c.toWord.length := List.length_pos_iff.mpr
      (fun h => hc.ne_one (FreeGroup.toWord_eq_nil_iff.mp h))
    have hMlen := hM.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id] at hMlen
    have hvnon : v ≠ 1 := by
      intro hv
      have hlen := congrArg List.length hvword
      rw [hv, FreeGroup.toWord_one, List.length_nil, List.length_append] at hlen
      omega
    have hconj := rank_periodic_description_isConj m n hm hn hbound r
      (hcore r (Nat.le_succ r)) A b hshape
    have hconjnext := quotient_isConj_mono (rankNormalClosure_mono (Nat.le_succ r)) A b hconj
    have hnonb : b ^ n ∉ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
      fun hbn => hnon (pow_mem_of_quotient_isConj _ A b n hconjnext hbn)
    have heqrank (N : ℕ) : rankCanonicalForm n r (At ^ (N + 1)) =
        rankCanonicalForm n r (A ^ (2 ^ t * (N + 1))) := by
      apply ((hcore r (Nat.le_succ r)).classify _ _).mpr
      rw [pow_mul, map_pow, map_pow]
      exact congrArg (fun x => x ^ (N + 1))
        (rankCanonicalForm_preserves_coset (hcore r (Nat.le_succ r)) (A ^ (2 ^ t)))
    obtain ⟨K, M₀, W, Z, hshape⟩ := hshape
    have hdescriptions : ∀ B : ℕ, ∃ K' N : ℕ, B ≤ K' ∧
        W.toWord ++ (List.replicate K' b.toWord).flatten ++ Z.toWord =
          E ++ (List.replicate N v.toWord).flatten ++ F := by
      intro B
      let N := M₀ + K + B
      let J := 2 ^ t * (N + 1)
      have hN : N = M₀ + K + B := rfl
      have hpos : 1 ≤ (2 : ℕ) ^ t := Nat.pow_pos (by omega)
      have hJ : N + 1 ≤ J := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (N + 1) hpos
      have hJ₀ : M₀ ≤ J := by omega
      have hB : B ≤ J - K := by omega
      refine ⟨J - K, N, hB, ?_⟩
      calc
        _ = (rankCanonicalForm n r (A ^ J)).toWord := (hshape J hJ₀).symm
        _ = (rankCanonicalForm n r (At ^ (N + 1))).toWord := congrArg FreeGroup.toWord
            (heqrank N).symm
        _ = _ := by rw [hpowers', hvword]
    have htransfer := exists_power_infix_of_unbounded_periodic_words b.toWord v.toWord
      W.toWord Z.toWord E F (fun h => hb (FreeGroup.toWord_eq_nil_iff.mp h)) hdescriptions
    intro d hd hdrel N hpower
    obtain ⟨J, hJ⟩ := htransfer N
    have hdpower : (List.replicate 165 d.toWord).flatten <:+: (List.replicate J v.toWord).flatten
        := hpower.trans hJ
    have hd₂ : d.toWord ++ d.toWord <+: (List.replicate 165 d.toWord).flatten := by
      have heq : (List.replicate 2 d.toWord).flatten = d.toWord ++ d.toWord := by
        simp only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
          List.flatten_nil, List.append_nil]
      rw [← heq]
      exact flatten_replicate_prefix _ (show 2 ≤ 165 from Nat.le_add_right 2 163)
    have hdcyc := cyclicallyReduced_of_repeated_infix _ _ (hvcyc.flatten_replicate J).isReduced
      (hd₂.isInfix.trans hdpower)
    have hd₃free := htri₁.free.2.2.not_next_rank_power_of_core (hcore (r + 1) le_rfl) d hd hdrel
    have he₃free := htri₀.free.2.2.not_next_rank_power_of_core (hcore (r + 1) le_rfl) d hd hdrel
    have hUfree : ¬(List.replicate 45 d.toWord).flatten <:+: U₁ :=
      fun h => hprev d hd hdrel (h.trans (hU₁.trans hU.isInfix))
    have hVfree : ¬(List.replicate 45 d.toWord).flatten <:+: V₁ :=
      fun h => hprev d hd hdrel (h.trans (hV₁.trans hV.isInfix))
    have hEfree : ¬(List.replicate 15 d.toWord).flatten <:+: E₁ := fun h => he₃free (h.trans hE₁)
    have hvparts : v.toWord = d₃.toWord ++ U₁ ++ E₁ ++ V₁ := by
      rw [hvword, hMword]; simp only [List.append_assoc]
    obtain ⟨s, hvs⟩ := isConj_pow_of_four_piece_power_infix_165 v d hvcyc hdcyc hd
      d₃.toWord U₁ E₁ V₁ hvparts hd₃free hUfree hEfree hVfree J hdpower
    have hs : s ≠ 0 := by
      intro hs
      rw [hs, pow_zero] at hvs
      exact hvnon (isConj_one_left.mp hvs)
    have hdn : d ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i) :=
      Subgroup.subset_normalClosure (Set.mem_iUnion.mpr
        ⟨r + 1, Set.mem_iUnion.mpr ⟨le_rfl, hdrel⟩⟩)
    exact hnonb (pow_mem_of_periodic_factor_transfer _ n b v d hb hcyc hvcyc hd hdn s hs hvs
        htransfer)

end BurnsideX.Proof
