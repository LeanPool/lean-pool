/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationState
public import LeanPool.BurnsideX.Proof.Rank.RankOneTriangles
public import LeanPool.BurnsideX.Proof.Rank.RankOneTwoRunCorrections
public import LeanPool.BurnsideX.Proof.Turns.NearComplementLocalShape

/-! # The actual short or empty complement in a continuing product seam -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Exact whole-relator deletion uses the actual old normalization of LR.
The higher-rank case is the k=n, empty-remainder near-nonnegative construction;
the exceptional base retains its selected rank-one two-run corrections. -/
theorem exists_full_relator_rank_preparation_local_shape (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (s : ℕ) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (κ : ℚ) (_hmin : (n : ℚ) / 2 + 15 ≤ κ) (_hmax : κ ≤ (n : ℚ) / 2 + 89)
    (A B p₀ q₀ X C P Q S U V : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (s - 1)) (hB : B ∈ canonicalWords n (s - 1))
    (hsmallA : ¬HasLargeRankPower n s κ A) (hsmallB : ¬HasLargeRankPower n s κ B)
    (hstate : RankProductPreparationStateHypotheses m n s κ A B p₀ q₀ X C P Q S U V)
    (L u R x y : List (Fin m × Bool)) (a : FreeGroup (Fin m)) (K : ℕ)
    (hmark : IsMaximalRankOccurrence n s C L u R) (ha : a ^ n ∈ relators n s)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (_hmeasure : (κ + 46) * a.toWord.length < (u.length : ℚ))
    (_hP : P.toWord = L ++ x) (_hS : S.toWord = y ++ R)
    (_hsplit : u = x ++ Q.toWord ++ y) (_hx : x ≠ []) (_hy : y ≠ [])
    (hfull : u = (List.replicate n a.toWord).flatten) :
    ∃ C' P' Q' S' : FreeGroup (Fin m),
      RankMarkedTurnLocalShapeHypotheses m n s C' P' Q' S' L u R a := by
  by_cases htwo : s = 2
  · subst s
    have hC : C ∈ canonicalWords n 1 := hstate.canonical
    have hCword := ((isMaximalRankOccurrence_iff n 2 C L u R).mp hmark).2.1
    have hred : FreeGroup.IsReduced (L ++ u ++ R) := by
      rw [← hCword]
      exact FreeGroup.isReduced_toWord
    let H := FreeGroup.mk L
    let I := FreeGroup.mk R
    have hHword : H.toWord = L := by
      rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.left_of_append.left_of_append]
    have hIword : I.toWord = R := by
      rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.right_of_append]
    have hH : H ∈ canonicalWords n 1 :=
      canonicalWords_one_subword n hn C H hC (by
        rw [hHword]
        exact ⟨[], u ++ R, by simpa only [List.nil_append, List.append_assoc] using hCword.symm⟩)
    have hI : I ∈ canonicalWords n 1 :=
      canonicalWords_one_subword n hn C I hC (by
        rw [hIword]
        exact ⟨L ++ u, [], by simpa only [List.append_nil] using hCword.symm⟩)
    obtain ⟨p₁, q₁, X₁, hzero⟩ := exists_triangleRealizes_zero m n H I
    obtain ⟨p, q, d₁, d₂, d₃, hreal, _, _, _, hd₁, hd₂⟩ :=
      exists_rankOne_product_triangle n hn H I hH hI p₁ q₁ X₁ hzero
    have hshape := rankOne_triangle_outgoing_two_runs_of_incoming_shape
      (by omega : 0 < m) n hn H I p q X₁ d₁ d₂ d₃ hH hI hreal hd₁ hd₂
    obtain ⟨htri, hleft, hright, _, hout⟩ :=
      (triangleRealizes_iff n 1 H I p q X₁ d₁ d₂ d₃).mp hreal
    have hraw : (a ^ n)⁻¹ * FreeGroup.mk u = 1 := by
      rw [hfull, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, inv_mul_cancel]
    have hfree := not_rank_power_fifteen_in_free_fragment n 2 (by omega) (by omega)
      d₃ htri.free.2.2 d₃.toWord (List.infix_refl _)
    have honefree := isPowerFreeModulo_one (m := m) n 1 15 (by omega)
    have hfreeone := not_rank_power_fifteen_in_free_fragment n 2 (by omega) (by omega)
      (1 : FreeGroup (Fin m)) honefree (1 : FreeGroup (Fin m)).toWord (List.infix_refl _)
    refine ⟨rankCanonicalForm n 1 (H * I), p, d₃, q, {
      target := ?_
      prefix_cut := ?_
      suffix_cut := ?_
      suffix_length := ?_
      word := hout
      rank_two_middle := fun _ => exists_rankTwo_middle_shape_of_two_runs d₃ hshape
      middle := ⟨d₃, 1, [], ?_, hfree, hfreeone, Or.inl rfl⟩
      geometry := Or.inr (Or.inl ⟨?_, d₃, 1, ?_, htri.free.2.2, honefree, Or.inl hfree⟩) }⟩
    · have htarget : FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R = H * I := by
        simp only [H, I, mul_assoc, hraw, one_mul]
      rw [htarget]
    · rw [hHword] at hleft
      exact ⟨d₁.toWord ++ X₁.toWord, by simpa only [List.append_assoc] using hleft.symm⟩
    · rw [hIword] at hright
      exact (show q.toWord <:+ R from
        ⟨X₁⁻¹.toWord ++ d₂.toWord, by simpa only [List.append_assoc] using hright.symm⟩).trans
          (List.suffix_append _ _)
    · have hqR : q.toWord <:+ R := by
        rw [hIword] at hright
        exact ⟨X₁⁻¹.toWord ++ d₂.toWord, by simpa only [List.append_assoc] using hright.symm⟩
      have hle := hqR.length_le
      have hpos := List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz))
      omega
    · simp only [FreeGroup.toWord_one, List.append_nil]
    · rw [hraw, FreeGroup.toWord_one, List.length_nil]
      have hapos := List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n 2 (by omega) (by omega) a ha).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz))
      omega
    · simp only [FreeGroup.toWord_one, List.append_nil]
  · have hraw : (a ^ n)⁻¹ * FreeGroup.mk u = 1 := by
      rw [hfull, ← FreeGroup.pow_mk, FreeGroup.mk_toWord, inv_mul_cancel]
    have hshort : ((a ^ n)⁻¹ * FreeGroup.mk u).toWord.length < 30 * a.toWord.length := by
      rw [hraw, FreeGroup.toWord_one, List.length_nil]
      have hapos := List.length_pos_iff.mpr (fun hz =>
        (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).1.ne_one
          (FreeGroup.toWord_eq_nil_iff.mp hz))
      omega
    have hpos := List.length_pos_iff.mpr (fun hz =>
      (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).1.ne_one
        (FreeGroup.toWord_eq_nil_iff.mp hz))
    exact exists_near_complement_rank_turn_local_shape m n hm hn hbound s (by omega) hprev
      C a hstate.canonical L u R hmark ha K hu n [] (by simp) (by simpa using hpos)
      (by omega) (by omega) (by simpa only [List.append_nil] using hfull) hshort

end BurnsideX.Proof
