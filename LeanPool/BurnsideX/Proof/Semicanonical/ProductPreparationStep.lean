/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationMark
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationTurn
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationTermination

/-! # The local shrinking step of product preparation -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Select the actual crossing mark, then assemble the new state and measured
step from one selected turn packet. If another turn is needed, that packet
proves the chosen turn exceeded n−46. Finite-history termination is separate;
the packet's geometric construction remains an explicit Higher ingredient. -/
theorem exists_rank_product_preparation_step (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C L Q R U V)
    (hlarge : HasLargeRankPower n s (κ + 46) C) :
    ∃ C' L' Q' R' U' V' : FreeGroup (Fin m),
      RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C' L' Q' R' U' V' ∧
      RankProductPreparationStepHypotheses m n s
        (open scoped Classical in
          if HasLargeRankPower n s (κ + 46) C' then (n : ℚ) - 46 else κ + 46)
        C C' L Q R L' Q' R' := by
  classical
  have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
  have hthreshold : 16 ≤ κ + 46 := by linarith only [hnQ, hmin]
  obtain ⟨L₀, u, R₀, x, y, a, K, hmark, ha, hu, hmeasure, hL, hR, hsplit, hx, hy⟩ :=
    exists_rank_product_preparation_crossing_mark m n hm hn hbound s (by omega) hprev
      κ hthreshold A B p₀ q₀ X C L Q R U V hsmallA hsmallB hstate hlarge
  obtain ⟨C', L', Q', R', U', V', hturn⟩ := exists_rank_product_preparation_turn_geometry
    m n hm hn hbound s hs hprev κ hmin hmax A B p₀ q₀ X C L Q R U V
      hA hB hsmallA hsmallB hstate L₀ u R₀ x y a K hmark ha hu hmeasure hL hR hsplit hx hy
  have hprefix : L'.toWord <+: L.toWord := hturn.prefix_cut.trans ⟨x, hL.symm⟩
  have hsuffixStrict : R'.toWord <:+ R.toWord ∧ R'.toWord.length < R.toWord.length := by
    have outside (hcut : R'.toWord <:+ R₀) :
        R'.toWord <:+ R.toWord ∧ R'.toWord.length < R.toWord.length := by
      have hle := hcut.length_le
      have hlen := congrArg List.length hR
      have hpos := List.length_pos_iff.mpr hy
      simp only [List.length_append] at hlen
      exact ⟨hcut.trans ⟨y, hR.symm⟩, by omega⟩
    rcases hturn.geometry with hpositive | hshort | htwo
    · exact outside (by rw [hpositive.2.2.1])
    · exact rank_preparation_short_right_frontier_strict m n hm hn hbound s (by omega)
        hprev κ hmax A B p₀ q₀ X C L Q R U V hsmallA hstate L₀ u R₀ x y R'.toWord a K
        hmark ha hu hmeasure hL hR hsplit hshort.1 hturn.suffix_cut hturn.suffix_length
    · obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, _hD, _hE, _hne,
        _hL, hright, _hraw, _hout⟩ := htwo
      exact outside ⟨e₂.toWord, hright.symm⟩
  have hsuffix := hsuffixStrict.1
  have hleftStrict : L'.toWord.length < L.toWord.length := by
    have h := hturn.prefix_cut.length_le
    have hlen := congrArg List.length hL
    have hpos := List.length_pos_iff.mpr hx
    simp only [List.length_append] at hlen
    omega
  have hrightStrict : R'.toWord.length < R.toWord.length := hsuffixStrict.2
  have hchosen : (if HasLargeRankPower n s (κ + 46) C' then (n : ℚ) - 46 else κ + 46) *
      a.toWord.length < (u.length : ℚ) := by
    split
    · rename_i hnext
      exact (hturn.continuing hnext).1
    · exact hmeasure
  have hstep : RankProductPreparationStepHypotheses m n s
      (if HasLargeRankPower n s (κ + 46) C' then (n : ℚ) - 46 else κ + 46)
      C C' L Q R L' Q' R' := {
    canonical := hstate.canonical
    source := hstate.word
    output := hturn.word
    retained_prefix := hprefix
    suffix := hsuffix
    prefix_strict := hleftStrict
    suffix_strict := hrightStrict
    rank_two_middle := hturn.rank_two_middle
    witness := ⟨L₀, u, R₀, x, y, a, K, hmark, ha, hu, hchosen, hturn.target,
      hL, hR, hsplit, hx, hy, hturn.geometry⟩ }
  have hactual := hstep.measured.isRankTurn
  refine ⟨C', L', Q', R', U', V', ?_, hstep⟩
  exact {
    old_triangle := hstate.old_triangle
    canonical := hactual.mem_canonicalWords (hprev (s - 1) le_rfl)
    coset := (hactual.preserves_coset (hprev (s - 1) le_rfl)).trans hstate.coset
    word := hturn.word
    left := hturn.left
    right := hturn.right
    reduced := hturn.reduced
    retained_prefix := hprefix.trans hstate.retained_prefix
    suffix := hsuffix.trans hstate.suffix
    middle := hturn.middle
    aligned := by
      intro hleft _hright
      have hboundPrefix := hstate.retained_prefix.length_le
      rw [hleft] at hleftStrict
      omega
    nonterminal_middle := fun hnext => (hturn.continuing hnext).2 }

end BurnsideX.Proof
