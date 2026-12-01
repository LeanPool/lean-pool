/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementStart
public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementTermination

/-! # Sharper semicanonical forms by a finite left-to-right scan -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The paper's sharper existence lemma, with μ₂=θ+31 and μ₁=κ.
Every intermediate word is (κ+31)-bounded, every chosen turn has measure
at least θ, and the terminal word is (θ+31)-bounded. -/
theorem exists_semicanonical_refinement_chain (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ κ : ℚ) (hθ : (n : ℚ) / 2 + 15 ≤ θ) (hband : θ + 31 ≤ κ)
    (hκmax : κ ≤ (n : ℚ) - 108) (A : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (hbounded : ¬HasLargeRankPower n r κ A) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r (θ + 31) B ∧
      Relation.ReflTransGen (fun C D => ¬HasLargeRankPower n r (κ + 31) C ∧
        ¬HasLargeRankPower n r (κ + 31) D ∧ IsRankTurnAtLeast n r θ C D) A B := by
  by_cases hsmall : ¬HasLargeRankPower n r (θ + 31) A
  · exact ⟨A, hA, hsmall, Relation.ReflTransGen.refl⟩
  · have hlarge : HasLargeRankPower n r θ A := (not_not.mp hsmall).mono_threshold (by linarith)
    have hκhi : κ + 31 ≤ ((n - 46 : ℕ) : ℚ) := by
      rw [Nat.cast_sub (show 46 ≤ n by omega), Nat.cast_ofNat]
      linarith only [hκmax]
    have hθκ : θ ≤ κ := by linarith only [hband]
    have hκhi' : κ ≤ ((n - 46 : ℕ) : ℚ) := by linarith only [hκhi]
    obtain ⟨C, P, X, v, Y, S, M, z, T, a, b, hinit, hturn⟩ :=
      exists_initial_semicanonical_refinement_state m n hm hn hbound r hr hprev κ θ hθ hθκ hκhi'
          hκmax
        A hA hbounded hlarge
    obtain ⟨B, hB, hterminal, hchain⟩ := exists_terminal_semicanonical_refinement m n hm hn hbound
        r hr hprev
      θ κ hθ hband hκmax hκhi C P X v Y S M z T a b hinit
    have hstartBound : ¬HasLargeRankPower n r (κ + 31) A := fun hx =>
      hbounded (hx.mono_threshold (by linarith))
    exact ⟨B, hB, hterminal, hchain.head ⟨hstartBound, hinit.bounded, hturn⟩⟩

end BurnsideX.Proof
