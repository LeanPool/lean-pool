/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.OutputCases
public import LeanPool.BurnsideX.Proof.Turns.PeriodicTriangleExtension

/-! # One first correcting triangle for two padded turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The shorter inverse middle selects a first triangle that also works for
the longer inverse middle. The two padded products have the same outer caps;
the longer middle is obtained by extending the actual canonical shorter
product, rather than selecting a second unrelated triangle. -/
theorem exists_shared_first_turn_triangle (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A Z₁ X Y : FreeGroup (Fin m)) (Z₂ : Bool → FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hZ₁ : Z₁ ∈ canonicalWords n (r - 1))
    (hZ₂ : ∀ t, Z₂ t ∈ canonicalWords n (r - 1))
    (N : ℕ) (k : Bool → ℕ) (hN : 30 ≤ N)
    (hk : k true ≤ n) (horder : k false ≤ k true)
    (hword₁ : Z₁.toWord = L ++ (List.replicate N a.toWord).flatten ++ X.toWord)
    (hword₂ : ∀ t, (Z₂ t).toWord = (X⁻¹).toWord ++
      (List.replicate (2 * N + n - k t) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord) :
    ∃ p d₁ d₂ d₃ : FreeGroup (Fin m), ∃ W : Bool → List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      L = p.toWord ++ d₁.toWord ∧
      W false = W true ++
        (List.replicate ((N + n - k false) - (N + n - k true)) (a⁻¹).toWord).flatten ∧
      ∀ t,
        (List.replicate (N + n - k t) (a⁻¹).toWord).flatten = d₂.toWord ++ W t ∧
        (rankCanonicalForm n (r - 1) (Z₁ * Z₂ t)).toWord =
          p.toWord ++ d₃.toWord ++ W t ++ (Y⁻¹).toWord ∧
        15 * a.toWord.length ≤ (W t).length := by
  have hkall (t : Bool) : k t ≤ n := by
    cases t with
    | false => exact horder.trans hk
    | true => exact hk
  let H := fun t => 2 * N + n - k t
  let M := fun t => N + n - k t
  have hH (t : Bool) : N + 15 ≤ H t := by
    dsimp only [H]
    have := hkall t
    omega
  have hHM (t : Bool) : H t - N = M t := by
    dsimp only [H, M]
    have := hkall t
    omega
  have hM (t : Bool) : 30 ≤ M t := by
    dsimp only [M]
    have := hkall t
    omega
  have hMorder : M true ≤ M false := by
    dsimp only [M]
    omega
  have hZ₁group : Z₁ = FreeGroup.mk L * a ^ N * X := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hword₁
  have hZ₂group (t : Bool) : Z₂ t = X⁻¹ * (a⁻¹) ^ (H t) * Y⁻¹ := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk (hword₂ t)
  have hpower (t : Bool) : a ^ N * (a⁻¹) ^ (H t) = (a⁻¹) ^ (M t) := by
    have hsum : H t = N + M t := by
      dsimp only [H, M]
      have := hkall t
      omega
    rw [hsum, pow_add, ← mul_assoc, inv_pow, mul_inv_cancel, one_mul]
  have hproduct (t : Bool) : Z₁ * Z₂ t = FreeGroup.mk L * (a⁻¹) ^ (M t) * Y⁻¹ := by
    rw [hZ₁group, hZ₂group]
    calc
      _ = FreeGroup.mk L * (a ^ N * (a⁻¹) ^ (H t)) * Y⁻¹ := by
        simp only [mul_assoc, mul_inv_cancel_left]
      _ = _ := by rw [hpower t]
  obtain ⟨p, q, d₁, d₂, d₃, V, hD, hL, hraw, _, houtput, hbudget, _⟩ :=
    exists_first_turn_triangle_from_outer_caps m n hm hn hbound r hr hprev
      a A Z₁ (Z₂ true) ha L u R X.toWord Y.toWord hmax K hu
      hZ₁ (hZ₂ true) N (H true) (hH true) hword₁
      (by simpa only [FreeGroup.toWord_inv] using hword₂ true)
  have hraw' : (List.replicate (M true) (a⁻¹).toWord).flatten = d₂.toWord ++ V := by
    simpa only [hHM true] using hraw
  have hlongRaw : 30 * a.toWord.length ≤
      (List.replicate (M true) (a⁻¹).toWord).flatten.length := by
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id, FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact Nat.mul_le_mul_right a.toWord.length (hM true)
  have hbudget' : (List.replicate (M true) (a⁻¹).toWord).flatten.length <
      V.length + 15 * a.toWord.length := by
    simpa only [hHM true] using hbudget
  have hVlong : 15 * a.toWord.length ≤ V.length := by omega
  have hLword : (FreeGroup.mk L).toWord = L := by
    have hAword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
    have hred : FreeGroup.IsReduced (L ++ u ++ R) := by
      rw [← hAword]
      exact FreeGroup.isReduced_toWord
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq hred.left_of_append.left_of_append]
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    rw [inv_pow]
    exact relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
  have hext := periodic_triangle_extension m n r (by omega) hr hprev
    a⁻¹ (FreeGroup.mk L) Y⁻¹ p d₁ d₂ d₃
    (rankCanonicalForm n (r - 1) (Z₁ * Z₂ true)) hainv hD
    (M true) (M false) hMorder V
    (by simpa only [hLword] using hL) hraw'
    (congrArg (rankCanonicalForm n (r - 1)) (hproduct true))
    (by simpa only [FreeGroup.toWord_inv] using houtput)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVlong)
  let W := fun t : Bool => if t then V else
    V ++ (List.replicate (M false - M true) (a⁻¹).toWord).flatten
  refine ⟨p, d₁, d₂, d₃, W, hD, hL, rfl, ?_⟩
  intro t
  cases t with
  | false =>
    refine ⟨?_, ?_, ?_⟩
    · simpa only [W, Bool.false_eq_true, ite_false, List.append_assoc] using hext.2
    · rw [hproduct false]
      simpa only [W, Bool.false_eq_true, ite_false] using hext.1
    · simpa only [W, Bool.false_eq_true, ite_false, List.length_append] using
        hVlong.trans (Nat.le_add_right V.length _)
  | true =>
    refine ⟨?_, ?_, ?_⟩
    · simpa only [W, ite_true] using hraw'
    · simpa only [W, ite_true, FreeGroup.toWord_inv] using houtput
    · simpa only [W, ite_true] using hVlong

end BurnsideX.Proof
