/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.PeriodicSampledWinnerWord
public import LeanPool.BurnsideX.Proof.Rank.GeometryAssembly

/-! # Periodic normalization through two actual winner computations

The first literal winner family is lambda-bounded. A second actual winner
computation on that family therefore lies in the current canonical image.
Primitive-root sampling retains the original exponent and its full step.
No assertion that the first winner output replays is used.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem exists_periodic_normalization_of_two_actual_winner_passes (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (a L R : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hnot : a ^ n ∉ (⋃ i ≤ r + 1, relators n i))
    (Nbase : ℕ) (hbase : 15 ≤ Nbase)
    (hscan : ∀ N, Nbase ≤ N →
      FreeGroup.IsReduced (L.toWord ++ (List.replicate N a.toWord).flatten ++ R.toWord) ∧
        L * a ^ N * R ∈ canonicalWords n r ∧
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) - 123) (L * a ^ N * R)) :
    ∃ b : FreeGroup (Fin m), ∃ γ N₀ : ℕ, ∃ W Z : FreeGroup (Fin m),
      IsConj
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) a)
        (QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators n i)) b) ∧
      ∀ N, N₀ ≤ N → (rankCanonicalForm n (r + 1) (L * a ^ N * R)).toWord =
        W.toWord ++ (List.replicate (N - γ) b.toWord).flatten ++ Z.toWord := by
  classical
  have hlaws := rank_winner_output_laws_of_runs m n hm hn hbound (r + 1) (by omega)
    triangles (fun i hi => hprev i (by omega))
  have hcore := (hprev r le_rfl).toRankCoreHypotheses
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hLambdaMu : (n : ℚ) / 2 + 46 ≤ (n : ℚ) - 123 := by linarith only [hnQ]
  obtain ⟨W, b, Z, seed, hSeedBase, hFirst⟩ :
      ∃ W b Z : FreeGroup (Fin m), ∃ seed : ℕ, Nbase ≤ seed ∧
        ∀ N, seed ≤ N → ∃ B : FreeGroup (Fin m),
          IsRankWinnerOutput n (r + 1) (L * a ^ N * R) B ∧
          B.toWord = W.toWord ++ (List.replicate (N - seed) b.toWord).flatten ++ Z.toWord := by
    simpa only [Nat.one_mul] using exists_sampled_rank_periodic_winner_word
      m n hm hn hbound r hr triangles hprev a L R ha hnot 1 (by omega) Nbase hbase
        (by simpa only [Nat.one_mul] using hscan)
  have hPattern : ∃ period : FreeGroup (Fin m), ∃ onset : ℕ, ∃ P Q : FreeGroup (Fin m),
      ∀ N, onset ≤ N → (rankCanonicalForm n (r + 1) (L * a ^ N * R)).toWord =
        P.toWord ++ (List.replicate (N - onset) period.toWord).flatten ++ Q.toWord := by
    by_cases hbOne : b = 1
    · refine ⟨1, seed, rankCanonicalForm n (r + 1) (W * Z), 1, ?_⟩
      intro N hN
      obtain ⟨B, hOutput, hWord⟩ := hFirst N hN
      have hB : B = W * Z := by
        simpa only [hbOne, FreeGroup.toWord_one, List.flatten_replicate_nil,
          List.append_nil, ← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
              hWord
      have hInput := hscan N (hSeedBase.trans hN)
      have hClass := (hlaws.output_properties _ B
        (by simpa only [Nat.add_sub_cancel] using hInput.2.1) hInput.2.2 hOutput).2.2
      rw [hB] at hClass
      have hFixed := (hnormal.classify (L * a ^ N * R) (W * Z)).mpr hClass.symm
      rw [hFixed]
      simp only [FreeGroup.toWord_one, List.flatten_replicate_nil, List.append_nil]
    · obtain ⟨c, step, hc, hStep, hRoot⟩ := exists_primitive_root b hbOne
      have hStepMul (k : ℕ) : k ≤ step * k := by
        have h := Nat.mul_le_mul_right k (show 1 ≤ step by omega)
        simpa only [Nat.one_mul] using h
      have hbCyc : FreeGroup.IsCyclicallyReduced b.toWord := by
        obtain ⟨B, _hOutput, hWord⟩ := hFirst (seed + 2) (by omega)
        have hTwo : b.toWord ++ b.toWord <:+: B.toWord := by
          refine ⟨W.toWord, Z.toWord, ?_⟩
          simpa only [show seed + 2 - seed = 2 by omega, List.replicate_succ,
            List.replicate_zero, List.flatten_cons, List.flatten_nil, List.append_nil] using
                hWord.symm
        exact cyclicallyReduced_of_repeated_infix b.toWord B.toWord FreeGroup.isReduced_toWord hTwo
      have hcCyc : FreeGroup.IsCyclicallyReduced c.toWord :=
        cyclicallyReduced_of_pow c step hStep (hRoot ▸ hbCyc)
      have hLambdaInputs (M : ℕ) (_hM : 15 ≤ M) :
          FreeGroup.IsReduced (W.toWord ++ (List.replicate (step * M) c.toWord).flatten ++
              Z.toWord) ∧
          W * c ^ (step * M) * Z ∈ canonicalWords n r ∧
          ¬HasLargeRankPower n (r + 1) ((n : ℚ) / 2 + 46) (W * c ^ (step * M) * Z) := by
        obtain ⟨B, hOutput, hWord⟩ := hFirst (seed + M) (by omega)
        have hWord' : B.toWord = W.toWord ++ (List.replicate (step * M) c.toWord).flatten ++
            Z.toWord := by
          simpa only [Nat.add_sub_cancel_left, hRoot, flatten_replicate_word_pow c hcCyc step M]
              using hWord
        have hB : B = W * c ^ (step * M) * Z := by
          simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
            congrArg FreeGroup.mk hWord'
        have hInput := hscan (seed + M) (by omega)
        have hProps := hlaws.output_properties _ B
          (by simpa only [Nat.add_sub_cancel] using hInput.2.1) hInput.2.2 hOutput
        refine ⟨?_, by simpa only [Nat.add_sub_cancel, hB] using hProps.1, ?_⟩
        · rw [← hWord']
          exact FreeGroup.isReduced_toWord
        · simpa only [hB] using hProps.2.1
      have hcPos : 0 < c.toWord.length := List.length_pos_iff.mpr
        (fun hz => hc.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
      have hcNot : c ^ n ∉ (⋃ i ≤ r + 1, relators n i) := by
        intro hRel
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hRel
        obtain ⟨hir, hci⟩ := Set.mem_iUnion.mp hi
        obtain ⟨hRed, hOld, hSmall⟩ := hLambdaInputs (n + 15) (by omega)
        have hWord := toWord_mul_pow_mul_of_reduced W c Z (step * (n + 15)) hRed
        have hPowerInfix : (List.replicate (step * (n + 15)) c.toWord).flatten <:+:
            (W * c ^ (step * (n + 15)) * Z).toWord := ⟨W.toWord, Z.toWord, hWord.symm⟩
        by_cases hiOld : i ≤ r
        · have hNe : c ^ n ≠ 1 := by
            intro heq
            rcases pow_eq_one_iff.mp heq with h | h
            · exact hc.ne_one h
            · omega
          have hSub : (c ^ n).toWord <:+: (W * c ^ (step * (n + 15)) * Z).toWord := by
            rw [word_pow_of_cyclicallyReduced c hcCyc n]
            exact (flatten_replicate_prefix c.toWord (by
              have := hStepMul (n + 15)
              omega)).isInfix.trans hPowerInfix
          exact (hcore.subword_ne_one _ hOld (c ^ n) hNe hSub)
            (Subgroup.subset_normalClosure (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hiOld,
                hci⟩⟩))
        · have hi : i = r + 1 := by omega
          subst i
          apply hSmall
          apply (hasLargeRankPower_iff n (r + 1) ((n : ℚ) / 2 + 46) _).mpr
          refine ⟨c, hc, hcCyc, hci, step * (n + 15),
            (List.replicate (step * (n + 15)) c.toWord).flatten,
            ⟨[], [], by simp⟩, hPowerInfix, ?_⟩
          have hLowerQ : (n : ℚ) + 15 ≤ ((step * (n + 15) : ℕ) : ℚ) := by
            exact_mod_cast hStepMul (n + 15)
          have hCoefficient : (n : ℚ) / 2 + 46 < ((step * (n + 15) : ℕ) : ℚ) := by
            linarith only [hnQ, hLowerQ]
          rw [PowerRemainder.length_flatten_replicate, Nat.cast_mul]
          exact mul_lt_mul_of_pos_right hCoefficient (Nat.cast_pos.mpr hcPos)
      obtain ⟨P, H, Q, secondSeed, hSecondSeed, hSecond⟩ := exists_sampled_rank_periodic_winner_word
        m n hm hn hbound r hr triangles hprev c W Z hc hcNot step hStep 15 le_rfl
        (by
          intro M hM
          obtain ⟨hRed, hOld, hSmall⟩ := hLambdaInputs M hM
          exact ⟨hRed, hOld, fun h => hSmall (h.mono_threshold hLambdaMu)⟩)
      have hHCyc : FreeGroup.IsCyclicallyReduced H.toWord := by
        obtain ⟨C, _hOutput, hWord⟩ := hSecond (secondSeed + 2) (by omega)
        have hTwo : H.toWord ++ H.toWord <+:
            (List.replicate (step * 2) H.toWord).flatten := by
          simpa only [List.replicate_succ, List.replicate_zero, List.flatten_cons,
            List.flatten_nil, List.append_nil] using
              flatten_replicate_prefix H.toWord (show 2 ≤ step * 2 by have := hStepMul 2; omega)
        apply cyclicallyReduced_of_repeated_infix H.toWord C.toWord FreeGroup.isReduced_toWord
        apply hTwo.isInfix.trans
        refine ⟨P.toWord, Q.toWord, ?_⟩
        simpa only [show secondSeed + 2 - secondSeed = 2 by omega] using hWord.symm
      refine ⟨H ^ step, seed + secondSeed, P, Q, ?_⟩
      intro N hN
      let M := N - seed
      have hM : secondSeed ≤ M := by dsimp only [M]; omega
      obtain ⟨B, hFirstOutput, hFirstWord⟩ := hFirst N (by omega)
      have hB : B = W * c ^ (step * M) * Z := by
        have hGroup : B = W * b ^ (N - seed) * Z := by
          simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
            congrArg FreeGroup.mk hFirstWord
        simpa only [M, hRoot, ← pow_mul] using hGroup
      obtain ⟨C, hSecondOutput, hSecondWord⟩ := hSecond M hM
      obtain ⟨_hRed, hOld, hSmall⟩ := hLambdaInputs M (hSecondSeed.trans hM)
      have hC : C ∈ canonicalWords n (r + 1) :=
        (canonicalWords_succ_iff_winner_output n (r + 1) (by omega) C).mpr
          ⟨W * c ^ (step * M) * Z, by simpa only [Nat.add_sub_cancel] using hOld, hSmall,
              hSecondOutput⟩
      have hInput := hscan N (by omega)
      have hFirstProps := hlaws.output_properties _ B
        (by simpa only [Nat.add_sub_cancel] using hInput.2.1) hInput.2.2 hFirstOutput
      have hSecondProps := hlaws.output_properties _ C
        (by simpa only [Nat.add_sub_cancel] using hOld)
        (fun h => hSmall (h.mono_threshold hLambdaMu)) hSecondOutput
      have hClass := hSecondProps.2.2
      rw [← hB] at hClass
      have hFixed := ((hnormal.classify (L * a ^ N * R) C).mpr
        (hClass.trans hFirstProps.2.2).symm).trans (hnormal.fixed C hC)
      rw [hFixed, hSecondWord]
      have hIndex : M - secondSeed = N - (seed + secondSeed) := by dsimp only [M]; omega
      rw [hIndex, flatten_replicate_word_pow H hHCyc step (N - (seed + secondSeed))]
  obtain ⟨period, onset, P, Q, hPattern⟩ := hPattern
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
  have hConj : IsConj (f a) (f period) := by
    apply isConj_of_eventual_power_shape (f a) (f period) ((f L)⁻¹ * f P)
      (f Q * (f R)⁻¹) onset onset
    intro N hN
    have hGroup : rankCanonicalForm n (r + 1) (L * a ^ N * R) = P * period ^ (N - onset) * Q := by
      simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
        congrArg FreeGroup.mk (hPattern N hN)
    have hCoset := hnormal.preserves_coset (L * a ^ N * R)
    rw [hGroup] at hCoset
    change f (P * period ^ (N - onset) * Q) = f (L * a ^ N * R) at hCoset
    have hc := congrArg (fun t => (f L)⁻¹ * t * (f R)⁻¹) hCoset
    simpa only [map_mul, map_pow, mul_assoc, inv_mul_cancel_left,
      mul_inv_cancel, mul_inv_cancel_left, mul_one] using hc.symm
  exact ⟨period, onset, onset, P, Q, hConj, hPattern⟩

end BurnsideX.Proof
