/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerExtremalDiagrams

/-! # Persistent correcting boundaries of the actual extremal winner turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

variable (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
  (r : ℕ) (hr : 1 ≤ r)
  (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
  (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles)

include hm hn hbound hr hprev in
/-- Higher: for the already selected first and last true labels of ONE actual
run, select their singleton diagrams once, before varying a partial mask.
Prove persistence of those same cuts, disjoint retained ends and the aligned
no-change law. No assertion about arbitrary independently chosen diagrams is
used. The empty mask and finite selection of extrema are handled separately. -/
theorem exists_rank_product_winner_extremal_boundary_geometry
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (N : ℕ)
    (lengths : Fin N → ℕ)
    (cores : Fin N → List (Fin m × Bool)) (coreRoots : Fin N → FreeGroup (Fin m))
    (words : Finset (Fin N) → FreeGroup (Fin m))
    (familyOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (familyRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (familyLeft familyRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (sideRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedOcc : Finset (Fin N) → Fin N →
      List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (signedRoots : Finset (Fin N) → Fin N → FreeGroup (Fin m))
    (signedLeft signedRight : Finset (Fin N) → Fin N → List (Fin m × Bool))
    (sideCores : Fin N → Bool → List (Fin m × Bool))
    (sideCoreRoots : Fin N → Bool → FreeGroup (Fin m))
    (cost : Fin N → Bool → Bool → Bool → ℚ)
    (interacts : Fin N → Fin N → Prop)
    (allowedLeft allowedRight : Fin N → Bool → Prop)
    (minimum : Fin N → Bool → Bool × Bool)
    (corners : Fin N → Bool → Finset (Fin N)) (choice : ℕ → Bool)
    (hRun : RankWinnerRunHypotheses m n (r + 1) N C lengths cores coreRoots words familyOcc
        familyRoots
      familyLeft familyRight sideOcc sideRoots signedOcc signedRoots signedLeft signedRight
      sideCores sideCoreRoots cost interacts allowedLeft allowedRight minimum corners choice)
    (i j : Fin N)
    (hi : i ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true))
    (hj : j ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true))
    (hextreme : ∀ k ∈ Finset.univ.filter (fun k : Fin N => choice k.val = true),
      i ≤ k ∧ k ≤ j) :
    ∃ p q P Qᵢ Pⱼ Q' : FreeGroup (Fin m),
      RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {i})
        (familyOcc ∅ i).1 (familyOcc ∅ i).2.1 (familyOcc ∅ i).2.2
        (familyRoots ∅ i) P Qᵢ ∧
      RankChosenTurnBoundaryHypotheses (triangles := triangles) m n (r + 1) (words {j})
        (familyOcc ∅ j).1 (familyOcc ∅ j).2.1 (familyOcc ∅ j).2.2
        (familyRoots ∅ j) Pⱼ Q' ∧
      (∀ T, T ⊆ Finset.univ.filter (fun k : Fin N => choice k.val = true) →
        i ∈ T → P.toWord <+: (words T).toWord) ∧
      (∀ T, T ⊆ Finset.univ.filter (fun k : Fin N => choice k.val = true) →
        j ∈ T → Q'.toWord <:+ (words T).toWord) ∧
      p.toWord <+: L.toWord ∧ p.toWord <+: P.toWord ∧ (p = L ∨ p = P) ∧
      q.toWord <:+ R.toWord ∧ q.toWord <:+ Q'.toWord ∧ (q = R ∨ q = Q') ∧
      p.toWord.length + q.toWord.length ≤
        (words (Finset.univ.filter (fun k : Fin N => choice k.val = true))).toWord.length ∧
      (p = p₀ → q = q₀ →
        words (Finset.univ.filter (fun k : Fin N => choice k.val = true)) =
          rankCanonicalForm n r (A * B)) := by
  obtain ⟨p, q, P, Qᵢ, Pⱼ, Q', hdi, hdj, hP, hQ, hpL, hpP, hp, hqR, hqQ, hq,
    hlength, haligned⟩ := exists_rank_product_winner_extremal_singleton_diagrams
      m n hm hn hbound r hr triangles hprev hnormal hgluing
      A B p₀ q₀ X C L Q R U V hA hB hprepared
      N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight
      sideOcc sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots
      cost interacts allowedLeft allowedRight minimum corners choice hRun i j hi hj hextreme
  refine ⟨p, q, P, Qᵢ, Pⱼ, Q', hdi, hdj, ?_, ?_, hpL, hpP, hp, hqR, hqQ, hq,
    hlength, haligned⟩
  · intro T hT hiT
    exact hRun.signed.prefix_of_first_processed_cut i T hiT
      (fun k hk => (hextreme k (hT hk)).1) P.toWord hP
  · intro T hT hjT
    exact hRun.signed.suffix_of_last_processed_cut j T hjT
      (fun k hk => (hextreme k (hT hk)).2) Q'.toWord hQ

end BurnsideX.Proof
