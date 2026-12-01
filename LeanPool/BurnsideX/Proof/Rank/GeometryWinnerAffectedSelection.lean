/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.CanonicalSetInterface
public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerExtremalBoundaries

/-! # Selected first/last-turn boundaries of the product winner

Frame selection and its nonperiodicity are separate ingredients. The latter
uses the actual preparation history and certification contexts at these
same cuts, never arbitrary word factorizations.
-/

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
/-- Higher: select the actual first/last turned boundaries, prove their
persistence along the designated winner mask and retain disjoint outside
ends. When both original old boundaries remain aligned, prove that no
winner change has altered the old canonical product. -/
theorem exists_rank_product_winner_affected_ends
    (hnormal : RankNormalizationHypotheses m n (r + 1))
    (hgluing : RankPeriodicGluingHypotheses m n (r + 1))
    (A B p₀ q₀ X C L Q R U V W : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r + 1)) (hB : B ∈ canonicalWords n (r + 1))
    (hprepared : RankPreparedProductHypotheses m n (r + 1) ((n : ℚ) / 2 + 46)
      A B p₀ q₀ X C L Q R U V)
    (hwinner : IsRankWinnerOutput n (r + 1) C W) :
    ∃ p q : FreeGroup (Fin m),
      RankWinnerAffectedRegionHypotheses (triangles := triangles) m n (r + 1) C W L R p q ∧
      p.toWord.length + q.toWord.length ≤ W.toWord.length ∧
      (p = p₀ → q = q₀ → W = rankCanonicalForm n r (A * B)) := by
  classical
  obtain ⟨_, _, N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
    familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
    signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
    allowedLeft, allowedRight, minimum, corners, choice, hRun, hW⟩ :=
    (isRankWinnerOutput_iff n (r + 1) C W).mp hwinner
  let mask := Finset.univ.filter (fun k : Fin N => choice k.val = true)
  by_cases hempty : mask = ∅
  · have hWC : W = C := hW.trans ((congrArg words hempty).trans hRun.family.source)
    refine ⟨L, R, ⟨?_⟩, ?_, ?_⟩
    · exact ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
        familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
        signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
        allowedLeft, allowedRight, minimum, corners, choice, hRun, hW,
        Or.inl ⟨hempty, rfl, rfl⟩⟩
    · rw [hWC, hprepared.word]
      simp only [List.length_append]
      omega
    · intro hL hR
      exact hWC.trans (hprepared.aligned hL hR)
  · have hnonempty : mask.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
    let i := mask.min' hnonempty
    let j := mask.max' hnonempty
    have hi : i ∈ mask := Finset.min'_mem mask hnonempty
    have hj : j ∈ mask := Finset.max'_mem mask hnonempty
    have hextreme : ∀ k ∈ mask, i ≤ k ∧ k ≤ j := by
      intro k hk
      exact ⟨Finset.min'_le mask k hk, Finset.le_max' mask k hk⟩
    obtain ⟨p, q, P, Qᵢ, Pⱼ, Q', hdi, hdj, hP, hQ, hpL, hpP, hp, hqR, hqQ, hq,
      hlength, haligned⟩ := exists_rank_product_winner_extremal_boundary_geometry
        m n hm hn hbound r hr triangles hprev hnormal hgluing
        A B p₀ q₀ X C L Q R U V hA hB hprepared
        N lengths cores coreRoots words familyOcc familyRoots familyLeft familyRight sideOcc
            sideRoots signedOcc signedRoots signedLeft signedRight sideCores sideCoreRoots cost
            interacts allowedLeft allowedRight minimum corners choice hRun i j hi hj hextreme
    refine ⟨p, q, ⟨?_⟩, ?_, ?_⟩
    · exact ⟨N, lengths, cores, coreRoots, words, familyOcc, familyRoots,
        familyLeft, familyRight, sideOcc, sideRoots, signedOcc, signedRoots,
        signedLeft, signedRight, sideCores, sideCoreRoots, cost, interacts,
        allowedLeft, allowedRight, minimum, corners, choice, hRun, hW,
        Or.inr ⟨i, j, P, Qᵢ, Pⱼ, Q', hi, hj, hextreme, hdi, hdj, hP, hQ,
          hpL, hpP, hp, hqR, hqQ, hq⟩⟩
    · simpa only [hW] using hlength
    · intro hp₀ hq₀
      exact hW.trans (haligned hp₀ hq₀)

end BurnsideX.Proof
