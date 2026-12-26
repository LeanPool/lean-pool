/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationTurnDiamond
public import LeanPool.BurnsideX.Proof.Semicanonical.HighChainMarkedTurnCompletion
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationTermination
public import LeanPool.BurnsideX.ART.Relation.ForcedPrefix
import LeanPool.BurnsideX.Proof.Semicanonical.PreparationCommonBoundedFork

/-! # Complete linked preparation histories by matching their actual steps -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A preparation state with free outer portions and a possibly periodic middle. -/
private abbrev LinkedPreparationState {m : ℕ} (n r : ℕ)
    (F P M S p q : FreeGroup (Fin m)) : Prop :=
  F ∈ canonicalWords n (r - 1) ∧ F.toWord = P.toWord ++ M.toWord ++ S.toWord ∧
    P.toWord <+: p.toWord ∧ S.toWord <:+ q.toWord ∧
    ∃ (D E : FreeGroup (Fin m)) (z : List (Fin m × Bool)),
      M.toWord = D.toWord ++ z ++ E.toWord ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: D.toWord) ∧
      (∀ b : FreeGroup (Fin m), b ^ n ∈ relators n r →
        ¬(List.replicate 15 b.toWord).flatten <:+: E.toWord) ∧
      (z = [] ∨ ∃ b K, b ^ n ∈ relators n r ∧ z <+: (List.replicate K b.toWord).flatten)

namespace exists_small_common_completion_of_linked_product_preparations_of_endpoint_budget

variable {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 77)
    (ν : ℚ) (hEndpointBudget : (139 : ℚ) + ν + 61 ≤ n)
    {A B p q A' B' p' q' D E : FreeGroup (Fin m)}
    (hlink : IsRankTurnAtLeast n r 31
      (rankCanonicalForm n (r - 1) (A * B))
      (rankCanonicalForm n (r - 1) (A' * B')))
    (hD : D ∈ canonicalWords n (r - 1)) (hE : E ∈ canonicalWords n (r - 1))
    (hsmallD : ¬HasLargeRankPower n r ν D) (hsmallE : ¬HasLargeRankPower n r ν E)

include hm hn hbound hr hprev hmin hmax hEndpointBudget hlink hD hE hsmallD hsmallE in
private theorem completion_of_selected_histories
    (hnQ : 491 ≤ (↑n : ℚ)) :
    let μ : ℚ := (↑n : ℚ) - 122
    ∀ (_ : κ + 46 + 1 / 2 ≤ μ),
    ∀ (N : ℕ),
    ∀ (F P M S : ℕ → FreeGroup (Fin m)),
    ∀ (_ : F 0 = rankCanonicalForm n (r - 1) (A * B)),
    ∀ (_ : ∀ k ≤ N, LinkedPreparationState n r (F k) (P k) (M k) (S k) p q),
    ∀ (_ : ∀ k < N, ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n r → ¬(List.replicate 46
      b.toWord).flatten <:+: (M k).toWord),
    ∀ (_ : ∀ k < N,
      RankProductPreparationStepHypotheses m n r (if k + 1 < N then (↑n : ℚ) - 46 else κ + 46)
      (F k) (F (k + 1)) (P k) (M k)
        (S k) (P (k + 1)) (M (k + 1)) (S (k + 1))),
    ∀ (N' : ℕ),
    ∀ (G P' M' S' : ℕ → FreeGroup (Fin m)),
    ∀ (_ : G 0 = rankCanonicalForm n (r - 1) (A' * B')),
    ∀ (_ : ∀ k ≤ N', LinkedPreparationState n r (G k) (P' k) (M' k) (S' k) p' q'),
    ∀ (_ : ∀ k < N', ∀ (b : FreeGroup (Fin m)), b ^ n ∈ relators n r → ¬(List.replicate 46
      b.toWord).flatten <:+: (M' k).toWord),
    ∀ (_ : ∀ k < N',
      RankProductPreparationStepHypotheses m n r (if k + 1 < N' then (↑n : ℚ) - 46 else κ +
      46) (G k) (G (k + 1)) (P' k)
        (M' k) (S' k) (P' (k + 1)) (M' (k + 1)) (S' (k + 1))),
    ∀ (_ : ∀ i ≤ N, ¬HasLargeRankPower n r κ (P i)),
    ∀ (_ : ∀ i ≤ N, ¬HasLargeRankPower n r κ (S i)),
    ∀ (_ : ∀ j ≤ N', ¬HasLargeRankPower n r κ (P' j)),
    ∀ (_ : ∀ j ≤ N', ¬HasLargeRankPower n r κ (S' j)),
    ∀ (_ : ∀ (K i : ℕ), κ + 46 ≤ if i + 1 < K then (↑n : ℚ) - 46 else κ + 46),
    ∀ (_ : ∀ i ≤ N, Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (F i) D),
    ∀ (_ : ∀ j ≤ N', Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (G j) E),
    ∀ (_ : ∀ i ≤ N, HasLargeRankPower n r μ (F i) → i < N),
    ∀ (_ : ∀ j ≤ N', HasLargeRankPower n r μ (G j) → j < N'),
    ∃ H ∈ canonicalWords n (r - 1),
      ¬HasLargeRankPower n r ν H ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D H ∧ Relation.ReflTransGen
      (IsRankTurnAtLeast n r 139) E H := by
  classical
  intro μ hμ N F P M S hF₀ hstates hfree hsteps N' G P' M' S' hG₀ hstates' hfree' hsteps' hP
    hS hP' hS' hθ hFD hGE hFlt hGlt
  let Result : Prop := ∃ H ∈ canonicalWords n (r - 1),
    ¬HasLargeRankPower n r ν H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D H ∧ Relation.ReflTransGen
    (IsRankTurnAtLeast n r 139) E H
  have go : ∀ k i j : ℕ, i ≤ N → j ≤ N' → (N - i) + (N' - j) = k →
      (F i = G j ∨ IsRankTurnAtLeast n r 31 (F i) (G j) ∨
        IsRankTurnAtLeast n r ((n : ℚ) - 61) (G j) (F i)) → Result := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i j hi hj hsum hrel
      rcases hrel with heq | hlink | hreverse
      · by_cases hsmall : ¬HasLargeRankPower n r μ (F i)
        · have hDE := high_turn_chain_of_two_high_chains_to_endpoint_of_budget
            m n hm hn hbound r hr hprev (F i) D E (hstates i hi).1
              hsmall ν hEndpointBudget hsmallE
              (hFD i hi) (by simpa only [← heq] using hGE j hj)
          exact ⟨E, hE, hsmallE, hDE, Relation.ReflTransGen.refl⟩
        · have hlarge : HasLargeRankPower n r μ (F i) := Classical.not_not.mp hsmall
          have hlarge' : HasLargeRankPower n r μ (G j) := by simpa only [heq] using hlarge
          have hi' := hFlt i hi hlarge
          have hj' := hGlt j hj hlarge'
          have hother := (hsteps' j hj').measured
          rw [← heq] at hother
          have htarget := (hsteps i hi').target_eq_of_large_source_and_turn_above_seam_allowance
            hm hn hbound hr hprev κ μ _ _ (by linarith only [hmin]) hμ (hθ N i)
            (by have := hθ N' j; linarith only [this]) hother
            (hP i hi) (hS i hi) (hfree i hi') hlarge
          exact ih ((N - (i + 1)) + (N' - (j + 1))) (by omega)
            (i + 1) (j + 1) (by omega) (by omega) rfl (Or.inl htarget)
      · obtain ⟨hFi, Lo, u, Ro, a, K, hmaxOwn, ha, hu, hmeasure, hGj⟩ :=
          (isRankTurnAtLeast_iff n r 31 (F i) (G j)).mp hlink
        have h31 : 31 * a.toWord.length ≤ u.length := by exact_mod_cast hmeasure
        have hapos : (0 : ℚ) < a.toWord.length := Nat.cast_pos.mpr
          (List.length_pos_iff.mpr (fun hz =>
            (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
              (FreeGroup.toWord_eq_nil_iff.mp hz)))
        by_cases hsmall : ¬HasLargeRankPower n r μ (F i)
        · by_cases h78 : 78 * a.toWord.length ≤ u.length
          · have hcounted : IsRankTurnAtLeast n r 78 (F i) (G j) :=
              (isRankTurnAtLeast_iff n r 78 _ _).mpr
                ⟨hFi, Lo, u, Ro, a, K, hmaxOwn, ha, hu, by exact_mod_cast h78, hGj⟩
            have hDE := high_turn_chains_join_after_counted_rank_turn_to_endpoint_of_budget
              m n hm hn hbound r hr hprev (F i) (G j) D E hcounted
                hsmall ν hEndpointBudget hsmallE
                (hFD i hi) (hGE j hj)
            exact ⟨E, hE, hsmallE, hDE, Relation.ReflTransGen.refl⟩
          · obtain ⟨Z, M₀, v, T₀, b, J, hZ, _hForward, _hBackward, hmaxV, hb, hv,
                hDenom, hInverse, hBudget, _hUpper⟩ :=
              exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev
                (F i) hFi Lo u Ro hmaxOwn a ha K hu (by omega)
                (by have h78lt : u.length < 78 * a.toWord.length := by omega
                    exact h78lt.le.trans (Nat.mul_le_mul_right _ (by omega : 78 ≤ n - 46)))
            have hZG : Z = G j := hZ.trans hGj.symm
            rw [hZG] at hmaxV
            have hSplit : (n - 30) * a.toWord.length =
                (n - 108) * a.toWord.length + 78 * a.toWord.length := by
              rw [← Nat.add_mul]
              congr 1
              omega
            have hvLong : (n - 108) * b.toWord.length ≤ v.length := by
              rw [hDenom]
              rw [hSplit] at hBudget
              omega
            have hback : IsRankTurnAtLeast n r ((n : ℚ) - 108) (G j) (F i) := by
              apply (isRankTurnAtLeast_iff n r ((n : ℚ) - 108) _ _).mpr
              refine ⟨(hstates' j hj).1, M₀, v, T₀, b, J, hmaxV, hb, hv, ?_, hInverse⟩
              have hcast : ((n - 108 : ℕ) : ℚ) = (n : ℚ) - 108 := by
                rw [Nat.cast_sub (by omega : 108 ≤ n), Nat.cast_ofNat]
              rw [← hcast]
              exact_mod_cast hvLong
            have hlarge : HasLargeRankPower n r μ (G j) := by
              by_contra hnot
              exact not_isRankTurnAtLeast_of_source_bound n r (by omega) μ
                ((n : ℚ) - 108) (by dsimp only [μ]; linarith) _ _ hnot hback
            have hj' := hGlt j hj hlarge
            have htarget :=
              (hsteps' j hj').target_eq_of_large_source_and_turn_above_seam_allowance
              hm hn hbound hr hprev κ μ _ ((n : ℚ) - 108)
              (by linarith only [hmin]) hμ (hθ N' j) (by linarith only [hnQ, hmax])
              hback (hP' j hj) (hS' j hj) (hfree' j hj') hlarge
            exact ih ((N - i) + (N' - (j + 1))) (by omega)
              i (j + 1) hi (by omega) rfl (Or.inl htarget.symm)
        · have hlarge : HasLargeRankPower n r μ (F i) := Classical.not_not.mp hsmall
          have hi' := hFlt i hi hlarge
          by_cases hsmall' : ¬HasLargeRankPower n r μ (G j)
          · by_cases hbounded : (u.length : ℚ) ≤ (κ + 15) * a.toWord.length
            · have hhi : u.length ≤ (n - 46) * a.toWord.length := by
                have hκ : κ + 15 ≤ ((n - 46 : ℕ) : ℚ) := by
                  rw [Nat.cast_sub (by omega : 46 ≤ n), Nat.cast_ofNat]
                  linarith only [hnQ, hmax]
                exact_mod_cast hbounded.trans
                  (mul_le_mul_of_nonneg_right hκ (Nat.cast_nonneg a.toWord.length))
              obtain ⟨Z, M₀, v, T₀, b, J, hZ, _hForward, _hBackward, hmaxV, hb, hv,
                  hDenom, hInverse, hBudget, _hUpper⟩ :=
                exists_reversible_rank_turn_of_bounded_occurrence m n hm hn hbound r hr hprev
                  (F i) hFi Lo u Ro hmaxOwn a ha K hu (by omega) hhi
              have hZG : Z = G j := hZ.trans hGj.symm
              rw [hZG] at hmaxV
              have hBudgetQ : ((n : ℚ) - 30) * a.toWord.length < (u.length : ℚ) + v.length := by
                have hcast : ((n - 30 : ℕ) : ℚ) = (n : ℚ) - 30 := by
                  rw [Nat.cast_sub (by omega : 30 ≤ n), Nat.cast_ofNat]
                have hq : ((n - 30 : ℕ) : ℚ) * a.toWord.length < (u.length : ℚ) + v.length := by
                  exact_mod_cast hBudget
                simpa only [hcast] using hq
              have hback : IsRankTurnAtLeast n r 78 (G j) (F i) := by
                apply (isRankTurnAtLeast_iff n r 78 _ _).mpr
                refine ⟨(hstates' j hj).1, M₀, v, T₀, b, J, hmaxV, hb, hv, ?_, hInverse⟩
                rw [hDenom]
                have hnum : (78 : ℚ) ≤ (n : ℚ) - 30 - (κ + 15) := by linarith only [hnQ, hmax]
                have hmul := mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg a.toWord.length)
                nlinarith only [hBudgetQ, hbounded, hmul]
              have hED := high_turn_chains_join_after_counted_rank_turn_to_endpoint_of_budget
                m n hm hn hbound r hr hprev (G j) (F i) E D hback
                  hsmall' ν hEndpointBudget hsmallD
                  (hGE j hj) (hFD i hi)
              exact ⟨D, hD, hsmallD, Relation.ReflTransGen.refl, hED⟩
            · let θ : ℚ := (u.length : ℚ) / a.toWord.length
              have hθown : κ + 15 ≤ θ := ((lt_div_iff₀ hapos).mpr (by linarith only
                  [hbounded])).le
              have hOwn : IsRankTurnAtLeast n r θ (F i) (G j) := by
                apply (isRankTurnAtLeast_iff n r θ _ _).mpr
                refine ⟨hFi, Lo, u, Ro, a, K, hmaxOwn, ha, hu, ?_, hGj⟩
                dsimp only [θ]
                rw [div_mul_cancel₀ _ hapos.ne']
              have htarget :=
                (hsteps i hi').target_eq_of_large_source_and_turn_above_seam_allowance
                hm hn hbound hr hprev κ μ _ θ (by linarith only [hmin]) hμ (hθ N i)
                hθown hOwn (hP i hi) (hS i hi) (hfree i hi') hlarge
              exact ih ((N - (i + 1)) + (N' - j)) (by omega)
                (i + 1) j (by omega) hj rfl (Or.inl htarget)
          · have hlarge' : HasLargeRankPower n r μ (G j) := Classical.not_not.mp hsmall'
            have hj' := hGlt j hj hlarge'
            have hdiamond := rank_preparation_turn_diamond_of_unbounded_link
              hm hn hbound hr hprev κ μ _ _ hmin hmax hμ (hθ N i) (hθ N' j)
              (hsteps i hi') (hsteps' j hj') (hP i hi) (hS i hi) (hfree i hi')
              (hP' j hj) (hS' j hj) (hfree' j hj') hlarge hlarge' hlink
            rcases hdiamond with hsame | hsame | hforward | hback
            · exact ih ((N - (i + 1)) + (N' - j)) (by omega)
                (i + 1) j (by omega) hj rfl (Or.inl hsame)
            · exact ih ((N - i) + (N' - (j + 1))) (by omega)
                i (j + 1) hi (by omega) rfl (Or.inl hsame.symm)
            · exact ih ((N - (i + 1)) + (N' - (j + 1))) (by omega)
                (i + 1) (j + 1) (by omega) (by omega) rfl (Or.inr (Or.inl hforward))
            · exact ih ((N - (i + 1)) + (N' - (j + 1))) (by omega)
                (i + 1) (j + 1) (by omega) (by omega) rfl (Or.inr (Or.inr hback))
      · have hlarge : HasLargeRankPower n r μ (G j) := by
          by_contra hsmall
          exact not_isRankTurnAtLeast_of_source_bound n r (by omega) μ
            ((n : ℚ) - 61) (by dsimp only [μ]; linarith) _ _ hsmall hreverse
        have hj' := hGlt j hj hlarge
        have htarget := (hsteps' j hj').target_eq_of_large_source_and_turn_above_seam_allowance
          hm hn hbound hr hprev κ μ _ ((n : ℚ) - 61)
          (by linarith only [hmin]) hμ (hθ N' j) (by linarith only [hnQ, hmax])
          hreverse (hP' j hj) (hS' j hj) (hfree' j hj') hlarge
        exact ih ((N - i) + (N' - (j + 1))) (by omega)
          i (j + 1) hi (by omega) rfl (Or.inl htarget.symm)
  apply go ((N - 0) + (N' - 0)) 0 0 (by omega) (by omega) rfl
  exact Or.inr (Or.inl (by simpa only [hF₀, hG₀] using hlink))

end exists_small_common_completion_of_linked_product_preparations_of_endpoint_budget

open exists_small_common_completion_of_linked_product_preparations_of_endpoint_budget

/-- Paired finite-history induction. Outside the mu band the actual seam
step is forced; a different input turn passes through its genuine fourth
corner. Inside the band the already constructed finite family completes
the two prescribed high histories. No common bound on the unbounded initial
products or their intervening histories is assumed. -/
theorem exists_small_common_completion_of_linked_product_preparations_of_endpoint_budget
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 77)
    (ν : ℚ) (hEndpointBudget : (139 : ℚ) + ν + 61 ≤ n)
    {A B p q X C L Q R U V A' B' p' q' X' C' L' Q' R' U' V' D E : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n r κ A) (hB : ¬HasLargeRankPower n r κ B)
    (hA' : ¬HasLargeRankPower n r κ A') (hB' : ¬HasLargeRankPower n r κ B')
    (h : RankPreparedProductHypotheses m n r κ A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n r κ A' B' p' q' X' C' L' Q' R' U' V')
    (hlink : IsRankTurnAtLeast n r 31
      (rankCanonicalForm n (r - 1) (A * B))
      (rankCanonicalForm n (r - 1) (A' * B')))
    (hD : D ∈ canonicalWords n (r - 1)) (hE : E ∈ canonicalWords n (r - 1))
    (hsmallD : ¬HasLargeRankPower n r ν D)
    (hsmallE : ¬HasLargeRankPower n r ν E)
    (hCD : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) C D)
    (hC'E : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) C' E) :
    ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r ν H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n r 139) E H := by
  classical
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  let μ : ℚ := (n : ℚ) - 122
  have hμ : κ + 46 + 1 / 2 ≤ μ :=
    preparation_wide_band_add_le hbound hmax
  obtain ⟨N, F, P, M, S, hF₀, _hP₀, _hS₀, hFN, _hPN, _hMN, _hSN,
    hstates, hfree, hsteps⟩ := h.selected_run
  obtain ⟨N', G, P', M', S', hG₀, _hP'₀, _hS'₀, hGN, _hP'N, _hM'N, _hS'N,
    hstates', hfree', hsteps'⟩ := h'.selected_run
  obtain ⟨e₁, e₂, e₃, hreal⟩ := h.old_triangle
  obtain ⟨_htri, hleft, hright, _hred, _hout⟩ :=
    (triangleRealizes_iff n (r - 1) A B p q X e₁ e₂ e₃).mp hreal
  obtain ⟨e₁', e₂', e₃', hreal'⟩ := h'.old_triangle
  obtain ⟨_htri', hleft', hright', _hred', _hout'⟩ :=
    (triangleRealizes_iff n (r - 1) A' B' p' q' X' e₁' e₂' e₃').mp hreal'
  have hpA : p.toWord <+: A.toWord :=
    ⟨e₁.toWord ++ X.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
  have hqB : q.toWord <:+ B.toWord := ⟨X⁻¹.toWord ++ e₂.toWord, hright.symm⟩
  have hpA' : p'.toWord <+: A'.toWord :=
    ⟨e₁'.toWord ++ X'.toWord, by simpa only [List.append_assoc] using hleft'.symm⟩
  have hqB' : q'.toWord <:+ B'.toWord := ⟨X'⁻¹.toWord ++ e₂'.toWord, hright'.symm⟩
  have hP (i : ℕ) (hi : i ≤ N) : ¬HasLargeRankPower n r κ (P i) :=
    not_hasLargeRankPower_of_infix hA ((hstates i hi).2.2.1.trans hpA).isInfix
  have hS (i : ℕ) (hi : i ≤ N) : ¬HasLargeRankPower n r κ (S i) :=
    not_hasLargeRankPower_of_infix hB ((hstates i hi).2.2.2.1.trans hqB).isInfix
  have hP' (j : ℕ) (hj : j ≤ N') : ¬HasLargeRankPower n r κ (P' j) :=
    not_hasLargeRankPower_of_infix hA' ((hstates' j hj).2.2.1.trans hpA').isInfix
  have hS' (j : ℕ) (hj : j ≤ N') : ¬HasLargeRankPower n r κ (S' j) :=
    not_hasLargeRankPower_of_infix hB' ((hstates' j hj).2.2.2.1.trans hqB').isInfix
  have hθ (K i : ℕ) : κ + 46 ≤ (if i + 1 < K then (n : ℚ) - 46 else κ + 46) := by
    split_ifs <;> linarith only [hnQ, hmax]
  have hFD (i : ℕ) (hi : i ≤ N) :
      Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (F i) D := by
    have hpath : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (F i) (F N) :=
      reflTransGen_of_finite_history F N (fun k hk =>
      (hsteps k hk).measured.mono_threshold
        (by have := hθ N k; linarith only [this, hmin])) i hi
    rw [hFN] at hpath
    exact hpath.trans hCD
  have hGE (j : ℕ) (hj : j ≤ N') :
      Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (G j) E := by
    have hpath : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) (G j) (G N') :=
      reflTransGen_of_finite_history G N' (fun k hk =>
      (hsteps' k hk).measured.mono_threshold
        (by have := hθ N' k; linarith only [this, hmin])) j hj
    rw [hGN] at hpath
    exact hpath.trans hC'E
  have hFsmall : ¬HasLargeRankPower n r μ (F N) := by
    rw [hFN]
    exact fun hlarge => h.bounded (hlarge.mono_threshold (by linarith only [hμ]))
  have hGsmall : ¬HasLargeRankPower n r μ (G N') := by
    rw [hGN]
    exact fun hlarge => h'.bounded (hlarge.mono_threshold (by linarith only [hμ]))
  have hFlt (i : ℕ) (hi : i ≤ N) (hlarge : HasLargeRankPower n r μ (F i)) : i < N := by
    by_contra hnot
    have heq : i = N := by omega
    rw [heq] at hlarge
    exact hFsmall hlarge
  have hGlt (j : ℕ) (hj : j ≤ N') (hlarge : HasLargeRankPower n r μ (G j)) : j < N' := by
    by_contra hnot
    have heq : j = N' := by omega
    rw [heq] at hlarge
    exact hGsmall hlarge
  let Result : Prop := ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
    ¬HasLargeRankPower n r ν H ∧
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D H ∧
    Relation.ReflTransGen (IsRankTurnAtLeast n r 139) E H
  exact completion_of_selected_histories
    hm hn hbound hr hprev κ hmin hmax ν hEndpointBudget hlink hD hE hsmallD hsmallE hnQ hμ
    N F P M S hF₀ hstates hfree hsteps N' G P' M'
    S' hG₀ hstates' hfree' hsteps' hP hS hP' hS' hθ hFD hGE hFlt hGlt


/-- Compatibility for endpoints in the rational short-side carrier. -/
theorem exists_small_common_completion_of_linked_product_preparations
    {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hstrong : 493 ≤ n) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : 94 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 77)
    {A B p q X C L Q R U V A' B' p' q' X' C' L' Q' R' U' V' D E : FreeGroup (Fin m)}
    (hA : ¬HasLargeRankPower n r κ A) (hB : ¬HasLargeRankPower n r κ B)
    (hA' : ¬HasLargeRankPower n r κ A') (hB' : ¬HasLargeRankPower n r κ B')
    (h : RankPreparedProductHypotheses m n r κ A B p q X C L Q R U V)
    (h' : RankPreparedProductHypotheses m n r κ A' B' p' q' X' C' L' Q' R' U' V')
    (hlink : IsRankTurnAtLeast n r 31
      (rankCanonicalForm n (r - 1) (A * B))
      (rankCanonicalForm n (r - 1) (A' * B')))
    (hD : D ∈ canonicalWords n (r - 1)) (hE : E ∈ canonicalWords n (r - 1))
    (hsmallD : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) D)
    (hsmallE : ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) E)
    (hCD : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) C D)
    (hC'E : Relation.ReflTransGen (IsRankTurnAtLeast n r 139) C' E) :
    ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r ((n : ℚ) / 2 + 46) H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n r 139) D H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n r 139) E H := by
  have hbound : 491 ≤ n := (Nat.le_add_right 491 2).trans hstrong
  exact exists_small_common_completion_of_linked_product_preparations_of_endpoint_budget
    hm hn hbound hr hprev κ hmin hmax ((n : ℚ) / 2 + 46)
    (rational_half_directed_endpoint_budget ((Nat.le_succ 492).trans hstrong))
    hA hB hA' hB' h h' hlink hD hE hsmallD hsmallE hCD hC'E

end BurnsideX.Proof
