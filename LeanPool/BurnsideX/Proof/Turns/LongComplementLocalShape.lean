/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.LocalShapeInterface
public import LeanPool.BurnsideX.Proof.Turns.SelectedTypeTwoFromCore
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # The full local output shape when a long inverse complement survives -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Both actual correcting triangles, the retained fractional middle and
the rank-two two-run witnesses come from one long Type-2 construction. -/
theorem exists_long_complement_rank_turn_local_shape (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (C a : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n (s - 1))
    (L u R : List (Fin m × Bool))
    (hmark : IsMaximalRankOccurrence n s C L u R)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (hlo : 15 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 30) * a.toWord.length) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  let v := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨C', P', S', d₁, d₂, d₃, e₁, e₂, e₃, middle, _hturn, htarget,
    hD, hE, hshapes, hne, hL, hR, hV, hword, _hlength⟩ :=
    exists_type_two_rank_turn_with_rank_two_shapes m n hm hn hbound s hs hprev
      a C v ha hC L u R b hmark k hb hbshort hdecomp hlo hhi rfl
  have hroot := root_properties_of_pow_mem_relators n s (by omega) hs a ha
  have hulen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 30))
  have hvpre := (complement_prefix_and_length a hroot.2 n u K hu hulen v rfl).1
  have hainv : a⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) hs hprev (a ^ n) ha
  have hmiddleV : middle <:+: v.toWord := ⟨d₂.toWord, e₁.toWord, hV.symm⟩
  obtain ⟨c, J, hc, _hclen, hperiod⟩ := exists_aligned_rank_period
    m n hm hn hbound s hs hprev a⁻¹ hainv middle n (hmiddleV.trans hvpre.isInfix)
  let Q' := FreeGroup.mk (d₃.toWord ++ middle ++ e₃.toWord)
  have hQword : Q'.toWord = d₃.toWord ++ middle ++ e₃.toWord := by
    have hsub : d₃.toWord ++ middle ++ e₃.toWord <:+: C'.toWord :=
      ⟨P'.toWord, S'.toWord, by simpa only [List.append_assoc] using hword.symm⟩
    change (FreeGroup.mk (d₃.toWord ++ middle ++ e₃.toWord)).toWord = _
    rw [FreeGroup.toWord_mk, (FreeGroup.isReduced_toWord.infix hsub).reduce_eq]
  have hfreeD := not_rank_power_fifteen_in_free_fragment n s (by omega) hs
    d₃ hD.free.2.2 d₃.toWord (List.infix_refl _)
  have hfreeE := not_rank_power_fifteen_in_free_fragment n s (by omega) hs
    e₃ hE.free.2.2 e₃.toWord (List.infix_refl _)
  refine ⟨C', P', Q', S', {
    target := ?_
    prefix_cut := ⟨d₁.toWord, hL.symm⟩
    suffix_cut := (show S'.toWord <:+ R from ⟨e₂.toWord, hR.symm⟩).trans
      (List.suffix_append _ _)
    suffix_length := by
      have hle := (show S'.toWord <:+ R from ⟨e₂.toWord, hR.symm⟩).length_le
      have hpos := List.length_pos_iff.mpr (fun hz =>
        hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
      omega
    word := ?_
    rank_two_middle := ?_
    middle := ⟨d₃, e₃, middle, hQword, hfreeD, hfreeE, Or.inr ⟨c, J, hc, hperiod⟩⟩
    geometry := Or.inr (Or.inr ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle,
      hD, hE, hne, hL, hR, hV, hQword⟩) }⟩
  · simpa only [v, mul_assoc] using htarget
  · rw [hQword]
    simpa only [List.append_assoc] using hword
  · intro htwo
    obtain ⟨hleft, hright⟩ := hshapes htwo
    refine ⟨d₃.toWord, middle, e₃.toWord, ?_⟩
    exact ⟨hQword, hleft.output, hright.output, Or.inr ⟨c, J, by rw [← htwo]; exact hc, hperiod⟩⟩

end BurnsideX.Proof
