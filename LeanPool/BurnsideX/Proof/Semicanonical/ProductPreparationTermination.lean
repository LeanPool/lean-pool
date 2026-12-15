/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationState

/-! # Finite histories from strict shrinking of a product seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The designated occurrence of an actual preparation step witnesses its
measured turn; no unrelated large occurrence is substituted. -/
theorem RankProductPreparationStepHypotheses.measured {m n s : ℕ} {θ : ℚ}
    {H C P Q R P' Q' R' : FreeGroup (Fin m)}
    (h : RankProductPreparationStepHypotheses m n s θ H C P Q R P' Q' R') :
    IsRankTurnAtLeast n s θ H C := by
  obtain ⟨L, u, S, _, _, a, K, hmax, ha, hu, hlarge, hC, _⟩ := h.witness
  exact (isRankTurnAtLeast_iff n s θ H C).mpr
    ⟨h.canonical, L, u, S, a, K, hmax, ha, hu, hlarge.le, hC⟩

/-- A local shrinking step gives a finite selected history, retaining every
intermediate invariant, nonterminal middle bound and the stronger threshold
at every turn except the last. Only the left-prefix length is needed to
prove termination; strict shrinking of the right side is retained as data. -/
theorem exists_terminal_rank_product_preparation {m n s : ℕ} (κ : ℚ)
    (A B p₀ q₀ X : FreeGroup (Fin m))
    (advance : ∀ C L Q R U V : FreeGroup (Fin m),
      RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C L Q R U V →
      HasLargeRankPower n s (κ + 46) C →
      ∃ C' L' Q' R' U' V' : FreeGroup (Fin m),
        RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C' L' Q' R' U' V' ∧
        RankProductPreparationStepHypotheses m n s
          (open scoped Classical in
            if HasLargeRankPower n s (κ + 46) C' then (n : ℚ) - 46 else κ + 46)
          C C' L Q R L' Q' R')
    (C L Q R U V : FreeGroup (Fin m))
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C L Q R U V) :
    ∃ C' L' Q' R' U' V' : FreeGroup (Fin m),
      RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C' L' Q' R' U' V' ∧
      ¬HasLargeRankPower n s (κ + 46) C' ∧
      ∃ N : ℕ, ∃ H P M S : ℕ → FreeGroup (Fin m),
        H 0 = C ∧ P 0 = L ∧ M 0 = Q ∧ S 0 = R ∧
        H N = C' ∧ P N = L' ∧ M N = Q' ∧ S N = R' ∧
        (∀ k, k ≤ N → ∃ Uₖ Vₖ : FreeGroup (Fin m),
          RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X
            (H k) (P k) (M k) (S k) Uₖ Vₖ) ∧
        (∀ k, k < N → HasLargeRankPower n s (κ + 46) (H k)) ∧
        (∀ k, k < N → RankProductPreparationStepHypotheses m n s
          (if k + 1 < N then (n : ℚ) - 46 else κ + 46)
          (H k) (H (k + 1)) (P k) (M k) (S k) (P (k + 1)) (M (k + 1)) (S (k + 1))) := by
  classical
  have complete : ∀ d : ℕ, ∀ C L Q R U V : FreeGroup (Fin m), L.toWord.length = d →
      RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C L Q R U V →
      ∃ C' L' Q' R' U' V' : FreeGroup (Fin m),
        RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C' L' Q' R' U' V' ∧
        ¬HasLargeRankPower n s (κ + 46) C' ∧
        ∃ N : ℕ, ∃ H P M S : ℕ → FreeGroup (Fin m),
          H 0 = C ∧ P 0 = L ∧ M 0 = Q ∧ S 0 = R ∧
          H N = C' ∧ P N = L' ∧ M N = Q' ∧ S N = R' ∧
          (∀ k, k ≤ N → ∃ Uₖ Vₖ : FreeGroup (Fin m),
            RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X
              (H k) (P k) (M k) (S k) Uₖ Vₖ) ∧
          (∀ k, k < N → HasLargeRankPower n s (κ + 46) (H k)) ∧
          (∀ k, k < N → RankProductPreparationStepHypotheses m n s
            (if k + 1 < N then (n : ℚ) - 46 else κ + 46)
            (H k) (H (k + 1)) (P k) (M k) (S k) (P (k + 1)) (M (k + 1)) (S (k + 1))) := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro C L Q R U V hd hstate
      by_cases hlarge : HasLargeRankPower n s (κ + 46) C
      · obtain ⟨D, L₁, Q₁, R₁, U₁, V₁, hnext, hstep⟩ := advance C L Q R U V hstate hlarge
        have hsmaller : L₁.toWord.length < d := by rw [← hd]; exact hstep.prefix_strict
        obtain ⟨C', L', Q', R', U', V', hfinal, hsmall,
          N, H, P, M, S, hH₀, hP₀, hM₀, hS₀, hH, hP, hM, hS, hstates, hlargeTail, hsteps⟩ :=
          ih L₁.toWord.length hsmaller D L₁ Q₁ R₁ U₁ V₁ rfl hnext
        have hcontinues : HasLargeRankPower n s (κ + 46) D ↔ 0 < N := by
          constructor
          · intro hD
            by_contra hnot
            have hN : N = 0 := by omega
            have hDC : D = C' := hH₀.symm.trans (by simpa only [hN] using hH)
            exact hsmall (hDC ▸ hD)
          · intro hN
            simpa only [hH₀] using hlargeTail 0 hN
        let H' : ℕ → FreeGroup (Fin m) := fun k => Nat.casesOn k C H
        let P' : ℕ → FreeGroup (Fin m) := fun k => Nat.casesOn k L P
        let M' : ℕ → FreeGroup (Fin m) := fun k => Nat.casesOn k Q M
        let S' : ℕ → FreeGroup (Fin m) := fun k => Nat.casesOn k R S
        refine ⟨C', L', Q', R', U', V', hfinal, hsmall,
          N + 1, H', P', M', S', rfl, rfl, rfl, rfl, hH, hP, hM, hS, ?_, ?_, ?_⟩
        · intro k hk
          cases k with
          | zero => exact ⟨U, V, hstate⟩
          | succ k => exact hstates k (by omega)
        · intro k hk
          cases k with
          | zero => exact hlarge
          | succ k => exact hlargeTail k (by omega)
        · intro k hk
          cases k with
          | zero =>
            change RankProductPreparationStepHypotheses m n s
              (if 0 + 1 < N + 1 then (n : ℚ) - 46 else κ + 46)
              C (H 0) L Q R (P 0) (M 0) (S 0)
            rw [hH₀, hP₀, hM₀, hS₀]
            by_cases hN : 0 < N
            · have hD := hcontinues.mpr hN
              simpa only [ite_eq_left hD, ite_eq_left (show 0 + 1 < N + 1 by omega)] using hstep
            · have hD : ¬HasLargeRankPower n s (κ + 46) D := fun hD => hN (hcontinues.mp hD)
              simpa only [ite_eq_right hD, ite_eq_right (show ¬(0 + 1 < N + 1) by omega)] using
                  hstep
          | succ k =>
            change RankProductPreparationStepHypotheses m n s
              (if k + 1 + 1 < N + 1 then (n : ℚ) - 46 else κ + 46)
              (H k) (H (k + 1)) (P k) (M k) (S k) (P (k + 1)) (M (k + 1)) (S (k + 1))
            simpa only [Nat.add_lt_add_iff_right] using hsteps k (by omega)
      · refine ⟨C, L, Q, R, U, V, hstate, hlarge, 0,
          (fun _ => C), (fun _ => L), (fun _ => Q), (fun _ => R),
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          (fun _ _ => ⟨U, V, hstate⟩), ?_, ?_⟩
        · intro k hk; omega
        · intro k hk; omega
  exact complete L.toWord.length C L Q R U V rfl hstate

end BurnsideX.Proof
