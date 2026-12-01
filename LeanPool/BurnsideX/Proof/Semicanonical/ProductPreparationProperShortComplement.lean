/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationState
public import LeanPool.BurnsideX.Proof.Turns.RankTwoShortFractionLocalShape
public import LeanPool.BurnsideX.Proof.Turns.PositiveComplementWords
public import LeanPool.BurnsideX.Proof.Turns.NearComplementLocalShape
public import Mathlib.Tactic.Linarith

/-! # The actual short or empty complement in a continuing product seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A nonempty short complement retains its actual fractional middle when
one survives. Only genuinely absorbed outputs have the two separate free
caps. At rank two preserve the two-run pieces from the selected corrections;
at higher ranks use the actual near-negative and near-nonnegative outputs. -/
theorem exists_proper_short_complement_rank_preparation_local_shape (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (hmin : (n : ℚ) / 2 + 15 ≤ κ) (_hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (_hP : P.toWord = L ++ x) (_hS : S.toWord = y ++ R)
    (_hsplit : u = x ++ Q.toWord ++ y) (_hx : x ≠ []) (_hy : y ≠ [])
    (k : ℕ) (b : List (Fin m × Bool)) (hb : b <+: a.toWord)
    (_hbshort : b.length < a.toWord.length)
    (hdecomp : u = (List.replicate k a.toWord).flatten ++ b)
    (_hshort : k < n + 15)
    (hcomplement : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length)
    (hne : (a ^ n)⁻¹ * FreeGroup.mk u ≠ 1) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  by_cases htwo : s = 2
  · subst s
    let V' := (a ^ n)⁻¹ * FreeGroup.mk u
    have hred := hmark.isReduced_complement m n hm hn hbound 2 hprev
      C L u R a ha k b hb hdecomp V' rfl hne
    have hroot := root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha
    have hword := ((isMaximalRankOccurrence_iff n 2 C L u R).mp hmark).2.1
    have hfamily : ∃ c : FreeGroup (Fin m), ∃ J : ℕ,
        c ^ n ∈ relators n 2 ∧ V'.toWord <+: (List.replicate J c.toWord).flatten := by
      by_cases hlen : u.length ≤ n * a.toWord.length
      · have hainv : a⁻¹ ^ n ∈ relators n 2 := by
          rw [inv_pow]
          exact relators_inv_of_core n 2 (by omega) (by omega) hprev (a ^ n) ha
        exact ⟨a⁻¹, n, hainv,
          (complement_prefix_and_length a hroot.2 n u K hu hlen V' rfl).1⟩
      · obtain ⟨J, hpre, _, _⟩ := positive_complement_word_prefix_and_deletion
          a hroot.2 (fun hz => hroot.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp hz))
          n K u hu (by omega) V' rfl
        exact ⟨a, J, ha, hpre⟩
    obtain ⟨c, J, hc, hpre⟩ := hfamily
    exact exists_rank_two_short_fraction_local_shape m n hm hn hbound C a V' c
      hstate.canonical L u R hword hc J hpre rfl hred hcomplement
  · have hnQ : (491 : ℚ) ≤ n := Nat.cast_le.mpr hbound
    have hlo : 15 * a.toWord.length ≤ u.length := by
      have hnum : (15 : ℚ) ≤ κ + 46 := by linarith only [hnQ, hmin]
      have h := (mul_le_mul_of_nonneg_right hnum (Nat.cast_nonneg a.toWord.length)).trans
          hmeasure.le
      exact_mod_cast h
    have hk : 15 ≤ k := by
      have hlen := congrArg List.length hdecomp
      simp only [List.length_append, PowerRemainder.length_flatten_replicate] at hlen
      by_contra hbad
      have hmul := Nat.mul_le_mul_right a.toWord.length (show k ≤ 14 by omega)
      omega
    exact exists_near_complement_rank_turn_local_shape m n hm hn hbound s (by omega) hprev
      C a hstate.canonical L u R hmark ha K hu k b hb _hbshort hk _hshort hdecomp hcomplement

end BurnsideX.Proof
