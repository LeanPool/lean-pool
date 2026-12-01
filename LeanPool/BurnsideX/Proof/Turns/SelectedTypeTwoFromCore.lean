/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SelectedTypeTwo
public import LeanPool.BurnsideX.Proof.Rank.Basis
public import LeanPool.BurnsideX.Proof.Rank.RankOneConstruction

/-! # Actual rank-two correcting shapes from the completed lower-rank construction -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The long Type-2 output retains two-run correcting sides at rank two.
Use the independently proved rank-zero and rank-one construction for that
case. At other ranks use the supplied old cores. This does not assume a
shape for arbitrary triangles or invoke the successor under construction. -/
theorem exists_type_two_rank_turn_with_rank_two_shapes (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A v : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hA : A ∈ canonicalWords n (r - 1)) (L u R b : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (k : ℕ) (hb : b <+: a.toWord) (hbshort : b.length < a.toWord.length)
    (hu : u = (List.replicate k a.toWord).flatten ++ b)
    (hlo : 15 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 30) * a.toWord.length)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u) :
    ∃ B L' R' d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m),
      ∃ v' : List (Fin m × Bool), IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1) (FreeGroup.mk L * v * FreeGroup.mk R) ∧
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      IsCanonicalTriangle n (r - 1) e₁ e₂ e₃ ∧
      (r = 2 → RankOneCorrectionShapeHypotheses m d₁ d₂ d₃ ∧
        RankOneCorrectionShapeHypotheses m e₁ e₂ e₃) ∧ v' ≠ [] ∧
      L = L'.toWord ++ d₁.toWord ∧ R = e₂.toWord ++ R'.toWord ∧
      v.toWord = d₂.toWord ++ v' ++ e₁.toWord ∧
      B.toWord = L'.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ R'.toWord ∧
      v.toWord.length < v'.length + 30 * a.toWord.length := by
  by_cases hrank : r = 2
  · subst r
    obtain ⟨base, hbase⟩ := exists_rankHypotheses_zero m n
    obtain ⟨next, _hzero, hnext, hshape⟩ :=
      exists_rankHypotheses_one_extend m n hm hn hbound base hbase
    have hconstruction : ∀ i, i ≤ 1 → RankConstructionHypotheses m n i next := by
      intro i hi
      refine { toRankHypotheses := hnext i hi, rankOne_sides := ?_ }
      intro _
      exact hshape
    obtain ⟨B, L', R', d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hB,
      hD, hE, hshapes, hv', hL, hR, hV, hword, hlength, _, _⟩ :=
      exists_selected_type_two_rank_turn m n hm hn hbound 2 hr hconstruction
        a A v ha hA L u R b hmax k hb hbshort hu hlo hhi hv
    exact ⟨B, L', R', d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hB,
      hD, hE, hshapes, hv', hL, hR, hV, hword, hlength⟩
  · obtain ⟨B, L', R', d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hB,
      hD, hE, hv', hL, hR, hV, hword, hlength⟩ :=
      exists_type_two_rank_turn m n hm hn hbound r hr hprev
        a A v ha hA L u R b hmax k hb hbshort hu hlo hhi hv
    exact ⟨B, L', R', d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hB,
      hD, hE, fun h => False.elim (hrank h), hv', hL, hR, hV, hword, hlength⟩

end BurnsideX.Proof
