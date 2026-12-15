/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RefinementStep
public import LeanPool.BurnsideX.ART.Semicanonical.Termination

/-! # The left-to-right refinement scan terminates -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The proved invariant and strict tail shortening give a finite scan.
Every intermediate word stays in the κ+31 band, and every designated turn
has measure at least θ. The terminal word is (θ+31)-bounded. -/
theorem exists_terminal_semicanonical_refinement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (θ κ : ℚ) (hθ : (n : ℚ) / 2 + 15 ≤ θ) (hband : θ + 31 ≤ κ)
    (hκmax : κ ≤ (n : ℚ) - 108) (hκhi : κ + 31 ≤ (n - 46 : ℕ))
    (A : FreeGroup (Fin m)) (P X v Y S M z T : List (Fin m × Bool))
    (a b : FreeGroup (Fin m))
    (h : SemicanonicalRefinementHypotheses m n r θ κ A P X v Y S M z T a b) :
    ∃ B : FreeGroup (Fin m), B ∈ canonicalWords n (r - 1) ∧
      ¬HasLargeRankPower n r (θ + 31) B ∧
      Relation.ReflTransGen (fun C D => ¬HasLargeRankPower n r (κ + 31) C ∧
        ¬HasLargeRankPower n r (κ + 31) D ∧ IsRankTurnAtLeast n r θ C D) A B := by
  let Data := FreeGroup (Fin m) ×
    (List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) ×
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)) ×
    FreeGroup (Fin m) × FreeGroup (Fin m)
  let word : Data → FreeGroup (Fin m) := fun x => x.1
  let valid : Data → Prop := fun (C, (P, X, v, Y, S, M, z, T), a, b) =>
    SemicanonicalRefinementHypotheses m n r θ κ C P X v Y S M z T a b
  let tailLength : Data → ℕ := fun (_, (_, _, _, _, S, _, _, _), _, _) => S.length
  let terminal : Data → Prop := fun x => ¬HasLargeRankPower n r (θ + 31) (word x)
  let step : Data → Data → Prop := fun x y => ¬HasLargeRankPower n r (κ + 31) (word x) ∧
    ¬HasLargeRankPower n r (κ + 31) (word y) ∧ IsRankTurnAtLeast n r θ (word x) (word y)
  have progress : ∀ x : Data, valid x → ¬terminal x →
      ∃ y : Data, valid y ∧ step x y ∧ tailLength y < tailLength x := by
    rintro ⟨C, ⟨P, X, v, Y, S, M, z, T⟩, a, b⟩ hx hnot
    obtain ⟨D, P', X', v', Y', S', M', z', T', a', b', hy, hturn, hshort⟩ :=
      exists_semicanonical_refinement_step m n hm hn hbound r hr hprev θ κ hθ hband hκmax hκhi
        C P X v Y S M z T a b hx (not_not.mp hnot)
    exact ⟨(D, (P', X', v', Y', S', M', z', T'), a', b'), hy, ⟨hx.bounded, hy.bounded, hturn⟩,
        hshort⟩
  obtain ⟨⟨B, ⟨P', X', v', Y', S', M', z', T'⟩, a', b'⟩, hfinal, hsmall, hchain⟩ :=
    exists_terminal_of_nat_descent step valid terminal tailLength progress
      (A, (P, X, v, Y, S, M, z, T), a, b) h
  refine ⟨B, hfinal.canonical, hsmall, ?_⟩
  exact Relation.ReflTransGen.lift (r := step)
    (p := fun C D => ¬HasLargeRankPower n r (κ + 31) C ∧
      ¬HasLargeRankPower n r (κ + 31) D ∧ IsRankTurnAtLeast n r θ C D)
    word (fun _ _ hs => hs) _ _ hchain

end BurnsideX.Proof
