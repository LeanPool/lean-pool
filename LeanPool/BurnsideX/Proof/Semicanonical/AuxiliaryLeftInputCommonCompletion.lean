/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryEndpointInterface
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationHighLinkedFork
public import LeanPool.BurnsideX.Proof.Semicanonical.PreparationLinkedCompletion
public import LeanPool.BurnsideX.Proof.Semicanonical.ChosenWinnerEndpoint
import LeanPool.BurnsideX.Proof.Semicanonical.AuxiliaryBandArithmetic

/-! # One bounded comparison point for a left-input seam change -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Higher: complete the same two actual left-input seam histories
to one small endpoint by directed high turns. Equality and an input turn
retain their supplied histories; no inverse path is asserted as a field. -/
theorem exists_rank_auxiliary_left_input_small_common_completion (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (A A' B D E : FreeGroup (Fin m))
    (hsource : A = A' ∨ IsRankTurnAtLeast n s 61 A A')
    (hD : RankAuxiliaryPreparedEndpointHypotheses m n s A B D)
    (hE : RankAuxiliaryPreparedEndpointHypotheses m n s A' B E) :
    ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) D H ∧
      Relation.ReflTransGen (IsRankTurnAtLeast n s 139) E H := by
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  obtain ⟨Dbar, hDbar, hSmallDbar, _hWinnerD, hDbarPath⟩ :=
    exists_rank_chosen_natural_half_endpoint m n hm hn hbound s hs triangles hprev
      D hD.canonical hD.bounded
  obtain ⟨Ebar, hEbar, hSmallEbar, _hWinnerE, hEbarPath⟩ :=
    exists_rank_chosen_natural_half_endpoint m n hm hn hbound s hs triangles hprev
      E hE.canonical hE.bounded
  have hEndpointBudget : (139 : ℚ) + (((n / 2 : ℕ) : ℚ) + 46) + 61 ≤ n :=
    natural_half_directed_endpoint_budget ((Nat.le_add_right 491 0).trans hbound)
  have hWideMin : (94 : ℚ) ≤ (n : ℚ) / 2 + 77 := auxiliary_nat_le_half_add (a := 94)
      ((Nat.le_add_right 188 303).trans hbound) 77
  have hHigh : (139 : ℚ) ≤ (n : ℚ) / 2 + 15 := auxiliary_nat_le_half_add (a := 139)
      ((Nat.le_add_right 278 213).trans hbound) 15
  have finish (C C' : FreeGroup (Fin m))
      (hCD : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C D)
      (hCE : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15)) C' E)
      (hfork : ∃ Z : FreeGroup (Fin m), Z ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) - 122) Z ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 139) Z C') :
      ∃ H : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s (((n / 2 : ℕ) : ℚ) + 46) H ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 139) D H ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s 139) E H := by
    obtain ⟨Z, hZ, hsmallZ, hZC, hZC'⟩ := hfork
    have hCD' : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) C D :=
      Relation.ReflTransGen.mono (fun _ _ ht =>
        ht.mono_threshold hHigh) _ _ hCD
    have hCE' : Relation.ReflTransGen (IsRankTurnAtLeast n s 139) C' E :=
      Relation.ReflTransGen.mono (fun _ _ ht =>
        ht.mono_threshold hHigh) _ _ hCE
    have hDE := high_turn_chain_of_two_high_chains_to_integral_small_endpoint
      m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hcores Z D Ebar hZ
        hsmallZ hSmallEbar (hZC.trans hCD') ((hZC'.trans hCE').trans hEbarPath)
    exact ⟨Ebar, hEbar, hSmallEbar, hDE, hEbarPath⟩
  rcases hsource with heq | hturn
  · subst A'
    obtain ⟨p, q, X, C, L, Q, R, U, V, hprepared, hCD⟩ := hD.history
    obtain ⟨p', q', X', C', L', Q', R', U', V', hprepared', hCE⟩ := hE.history
    apply finish C C' hCD hCE
    exact
      exists_common_bounded_fork_of_product_preparations hm hn hbound ((Nat.succ_pos 1).trans_le
          hs) hcores
        ((n : ℚ) / 2 + 77) hWideMin le_rfl
        hD.left_bounded hD.right_bounded hprepared hprepared'
  · obtain ⟨_hcan, L₀, u, R₀, a, K, hmax, ha, hu, hmeasure, hA'⟩ :=
      (isRankTurnAtLeast_iff n s 61 A A').mp hturn
    obtain ⟨p, q, X, C, L, Q, R, U, V, hprepared, hCD⟩ := hD.history
    obtain ⟨p', q', X', C', L', Q', R', U', V', hprepared', hCE⟩ := hE.history
    obtain ⟨d₁, d₂, d₃, hreal⟩ := hprepared.old_triangle
    by_cases hshort : (u.take (p.toWord.length - L₀.length)).length < 31 * a.toWord.length
    · apply finish C C' hCD hCE
      have hlong : 61 * a.toWord.length ≤ u.length := Nat.cast_le.mp (show
          ((61 * a.toWord.length : ℕ) : ℚ) ≤ (u.length : ℚ) from by
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using hmeasure)
      have hlink := isRankTurnAtLeast_product_of_short_retained_prefix m n hm hn hbound s
        ((Nat.succ_pos 1).trans_le hs) hcores A A' B p q X d₁ d₂ d₃ a hD.left hD.right hreal ha
          L₀ u R₀ K hmax hu hlong hshort hA'
      obtain ⟨Z, hZ, hsmallZ, hZC', hZC⟩ :=
        exists_common_bounded_fork_of_high_linked_preparations hm hn hbound ((Nat.succ_pos
            1).trans_le hs) hcores
          ((n : ℚ) / 2 + 77) hWideMin le_rfl
          hE.left_bounded hE.right_bounded hprepared' hprepared hlink
      exact ⟨Z, hZ, hsmallZ, hZC, hZC'⟩
    · have hlink := isRankTurnAtLeast_product_of_retained_prefix
        m n hm hn hbound s ((Nat.succ_pos 1).trans_le hs) hcores A A' B p q X d₁ d₂ d₃ a
        hreal ha L₀ u R₀ K hmax hu (Nat.le_of_not_gt hshort) hA'
      obtain ⟨H, hH, hSmallH, hDbarH, hEbarH⟩ :=
        exists_small_common_completion_of_linked_product_preparations_of_endpoint_budget
        hm hn hbound ((Nat.succ_pos 1).trans_le hs) hcores ((n : ℚ) / 2 + 77) hWideMin le_rfl
        (((n / 2 : ℕ) : ℚ) + 46) hEndpointBudget
        hD.left_bounded hD.right_bounded hE.left_bounded hE.right_bounded
        hprepared hprepared' hlink hDbar hEbar hSmallDbar hSmallEbar
        ((Relation.ReflTransGen.mono
          (fun _ _ ht => ht.mono_threshold hHigh) _ _ hCD).trans hDbarPath)
        ((Relation.ReflTransGen.mono
          (fun _ _ ht => ht.mono_threshold hHigh) _ _ hCE).trans hEbarPath)
      exact ⟨H, hH, hSmallH, hDbarPath.trans hDbarH, hEbarPath.trans hEbarH⟩

end BurnsideX.Proof
