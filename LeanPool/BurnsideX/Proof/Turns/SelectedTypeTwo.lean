/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.TypeTwo
public import LeanPool.BurnsideX.Proof.Turns.SelectedTypeTwoOutput

/-! # The long designated turn with its actual selected rank-one corrections -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Retain the selected rank-one correcting shapes in the same long
Type-2 construction. The canonical padded factors and both maximal free
cancellation seams are the existing ones. -/
theorem exists_selected_type_two_rank_turn (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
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
      v.toWord.length < v'.length + 30 * a.toWord.length ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
        K ∈ canonicalWords n (r - 1) ∧
        triangles (r - 1) H K = (p, q, X, d₁, d₂, d₃)) ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
        K ∈ canonicalWords n (r - 1) ∧
        triangles (r - 1) H K = (p, q, X, e₁, e₂, e₃)) := by
  have hcore : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hane : a.toWord ≠ [] := fun h => haprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr hane
  have hlen : u.length = k * a.toWord.length + b.length := by
    rw [hu, List.length_append, PowerRemainder.length_flatten_replicate]
  have hk : 15 ≤ k := by
    by_contra hsmall
    have hmul := Nat.mul_le_mul_right a.toWord.length (show k ≤ 14 by omega)
    omega
  have hulen : u.length ≤ n * a.toWord.length :=
    hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 30))
  have hkn : k ≤ n := le_of_mul_le_mul_right (by omega :
    k * a.toWord.length ≤ n * a.toWord.length) hapos
  have hup : u <+: (List.replicate (k + 1) a.toWord).flatten := by
    rw [hu, List.replicate_succ', List.flatten_append, List.flatten_singleton]
    exact (List.prefix_append_right_inj _).mpr hb
  obtain ⟨hvprefix, _, hvlong, _, hvne⟩ := complement_bounds_of_type_two_range
    a haprop.2 hane n u (k + 1) hup hlo hhi v hv
  have hcomplement := hmax.isReduced_complement m n hm hn hbound r hcore
    A L u R a ha k b hb hu v hv hvne
  have hword : A.toWord = L ++ (List.replicate k a.toWord).flatten ++ b ++ R := by
    simpa only [hu, List.append_assoc] using
      (((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1)
  obtain ⟨Y, X, Z₁, Z₂, Z₃, hZ₁, hZ₂, hZ₃, hword₁, hword₂, hword₃, hnormalize⟩ :=
    exists_canonical_padded_turn_factors m n hm hn hbound r hr hcore
      a A v ha hA L b R hb k 30 hk (by omega) (by omega) hword (by simpa only [← hu] using hv)
  have hrem := complement_word_append_inverse_remainder a haprop.2 n k hkn b u hb hu hulen v hv
  have hsplit : (List.replicate (2 * 30 + n - k) (a⁻¹).toWord).flatten =
      (List.replicate 30 (a⁻¹).toWord).flatten ++ v.toWord ++ FreeGroup.invRev b ++
        (List.replicate 30 (a⁻¹).toWord).flatten := by
    rw [show 2 * 30 + n - k = 30 + (n - k) + 30 by omega,
      List.replicate_add, List.flatten_append, List.replicate_add, List.flatten_append,
      ← hrem]
    simp only [List.append_assoc]
  let W := (List.replicate 30 a.toWord).flatten ++ X.toWord
  let T := FreeGroup.invRev b ++ (List.replicate 30 (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord
  have hword₁' : Z₁.toWord = L ++ W := by
    simpa only [W, List.append_assoc] using hword₁
  have hword₂' : Z₂.toWord = FreeGroup.invRev W ++ v.toWord ++ T := by
    simpa only [W, T, hsplit, FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv, List.append_assoc] using hword₂
  have hword₃' : Z₃.toWord = FreeGroup.invRev T ++ R := by
    simpa only [T, FreeGroup.invRev_append, invRev_flatten_replicate,
      FreeGroup.toWord_inv, FreeGroup.invRev_invRev, List.append_assoc] using hword₃
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hcore (a ^ n) ha
  obtain ⟨L', R', d₁, d₂, d₃, e₁, e₂, e₃, v', hD, hE, hshapes, hv', hL, hR, hvword, houtput,
      hbound', hDselected, hEselected⟩ :=
    exists_selected_two_triangle_output_of_three_canonical_factors m n hm hn hbound r hr hprev
      a⁻¹ Z₁ Z₂ Z₃ hainv hZ₁ hZ₂ hZ₃ L R v.toWord W T hword₁' hword₂' hword₃'
        hcomplement n hvprefix.isInfix (by
          simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hvlong)
  let B := rankCanonicalForm n (r - 1) (FreeGroup.mk L * v * FreeGroup.mk R)
  have hturn : IsRankTurn n r A B := by
    apply (isRankTurn_iff n r A B).mpr
    refine ⟨hA, L, u, R, a, k + 1, hmax, ha, hup, ?_⟩
    simp only [B, hv, mul_assoc]
  refine ⟨B, L', R', d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, rfl,
    hD, hE, hshapes, hv', hL, hR, hvword, ?_, ?_, hDselected, hEselected⟩
  · simpa only [B, hnormalize] using houtput
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hbound'

/-- The same Type-2 conclusion from the occurrence itself, without supplying
its proper-remainder decomposition as an additional hypothesis. -/
theorem exists_selected_type_two_rank_turn_of_length_bounds (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankConstructionHypotheses m n i triangles)
    (a A v : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hA : A ∈ canonicalWords n (r - 1)) (L u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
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
      v.toWord.length < v'.length + 30 * a.toWord.length ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
        K ∈ canonicalWords n (r - 1) ∧
        triangles (r - 1) H K = (p, q, X, d₁, d₂, d₃)) ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (r - 1) ∧
        K ∈ canonicalWords n (r - 1) ∧
        triangles (r - 1) H K = (p, q, X, e₁, e₂, e₃)) := by
  have hane : a.toWord ≠ [] := fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h)
  obtain ⟨k, b, hb, hbshort, hdecomp⟩ :=
    PowerRemainder.exists_of_prefix_power a.toWord u hane K hu
  exact exists_selected_type_two_rank_turn m n hm hn hbound r hr hprev
    a A v ha hA L u R b hmax k hb hbshort hdecomp hlo hhi hv

end BurnsideX.Proof
