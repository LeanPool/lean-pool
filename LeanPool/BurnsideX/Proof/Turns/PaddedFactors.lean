/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.LeftCaps
public import LeanPool.BurnsideX.Proof.Turns.ExtensionContexts
public import LeanPool.BurnsideX.ART.Group.Padding

/-! # Actual canonical padded factors of a short-complement turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The three canonical factors in the source use one coherent pair of caps.
Their containing words are constructed from the original canonical occurrence.
No auxiliary periodic prefix is assumed canonical or maximal. -/
theorem exists_canonical_padded_turn_factors (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a A v : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (hA : A ∈ canonicalWords n (r - 1)) (L b R : List (Fin m × Bool))
    (hb : b <+: a.toWord) (k N : ℕ) (hk : 15 ≤ k) (hshort : k < n + 15) (hN : 30 ≤ N)
    (hword : A.toWord = L ++ (List.replicate k a.toWord).flatten ++ b ++ R)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk ((List.replicate k a.toWord).flatten ++ b)) :
    ∃ Y X Z₁ Z₂ Z₃ : FreeGroup (Fin m),
      Z₁ ∈ canonicalWords n (r - 1) ∧ Z₂ ∈ canonicalWords n (r - 1) ∧
      Z₃ ∈ canonicalWords n (r - 1) ∧
      Z₁.toWord = L ++ (List.replicate N a.toWord).flatten ++ X.toWord ∧
      Z₂.toWord = (X⁻¹).toWord ++ (List.replicate (2 * N + n - k) (a⁻¹).toWord).flatten ++
        (Y⁻¹).toWord ∧
      Z₃.toWord = Y.toWord ++ (List.replicate N a.toWord).flatten ++ b ++ R ∧
      rankCanonicalForm n (r - 1) (Z₁ * Z₂ * Z₃) =
        rankCanonicalForm n (r - 1) (FreeGroup.mk L * v * FreeGroup.mk R) := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hnot := relator_not_mem_earlier_of_definition n r (by omega) hr (a ^ n) ha
  have hred : FreeGroup.IsReduced (L ++ (List.replicate k a.toWord).flatten ++ b ++ R) := by
    rw [← hword]
    exact FreeGroup.isReduced_toWord
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq hred.left_of_append.left_of_append.left_of_append]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred.right_of_append]
  have hocc : ∃ A ∈ canonicalWords n (r - 1),
      (List.replicate 15 a.toWord).flatten <:+: A.toWord := by
    refine ⟨A, hA, (flatten_replicate_prefix a.toWord hk).isInfix.trans ?_⟩
    exact ⟨L, b ++ R, by simpa only [List.append_assoc] using hword.symm⟩
  obtain ⟨Y, X, _, _, _, _, _, hshapeInv, hcapX, hcapYInv⟩ :=
    exists_coherent_periodic_caps m n hm hn hbound (r - 1) hprev
      a haprop.1 haprop.2 hnot hocc
  obtain ⟨C, hC, _, hprefix, hsuffix⟩ :=
    (hprev (r - 1) le_rfl).exists_periodic_containing_word a haprop.1 hnot
      A hA L b R k hk hword (N + 15) (N + 15) (by omega)
  let U₁ := FreeGroup.mk L * a ^ (N + 15)
  let U₂ := (a⁻¹) ^ (2 * N + 30 + n - k)
  let U₃ := a ^ (N + 15) * FreeGroup.mk b * FreeGroup.mk R
  let Z₁ := rankCanonicalForm n (r - 1) U₁
  let Z₂ := rankCanonicalForm n (r - 1) U₂
  let Z₃ := rankCanonicalForm n (r - 1) U₃
  have hZ₁word : Z₁.toWord = L ++ (List.replicate N a.toWord).flatten ++ X.toWord := by
    have h := hcapX [] (by simp only [List.nil_suffix]) (FreeGroup.mk L) (N + 15)
      (by simpa only [List.length_nil, zero_add] using
        Nat.mul_le_mul_right a.toWord.length (show 30 ≤ N + 15 by omega))
      ⟨C, hC, by simpa only [hLword, List.append_nil] using hprefix⟩
    simpa only [Z₁, U₁, show FreeGroup.mk ([] : List (Fin m × Bool)) = 1 from rfl,
      mul_one, hLword, List.append_nil,
      show N + 15 - 15 = N by omega] using h
  have hZ₂word : Z₂.toWord = (X⁻¹).toWord ++
      (List.replicate (2 * N + n - k) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord := by
    simpa only [Z₂, U₂, show 2 * N + 30 + n - k - 30 = 2 * N + n - k by omega]
      using hshapeInv (2 * N + 30 + n - k) (by omega)
  have hZ₃word : Z₃.toWord = Y.toWord ++ (List.replicate N a.toWord).flatten ++ b ++ R := by
    have hlong : 30 * a.toWord.length ≤ b.length + (N + 15) * a.toWord.length :=
      (Nat.mul_le_mul_right a.toWord.length (show 30 ≤ N + 15 by omega)).trans
        (Nat.le_add_left _ _)
    have h := fractional_left_cap_of_inverse_right_cap (hprev (r - 1) le_rfl)
      a Y hcapYInv b hb (FreeGroup.mk R) (N + 15) hlong
        ⟨C, hC, by simpa only [hRword] using hsuffix⟩
    simpa only [Z₃, U₃, hRword, show N + 15 - 15 = N by omega] using h
  have hpad : FreeGroup.mk L * v * FreeGroup.mk R = U₁ * U₂ * U₃ := by
    rw [hv, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    exact padded_complement_product a (FreeGroup.mk L) (FreeGroup.mk b) (FreeGroup.mk R)
      n k N (by omega)
  refine ⟨Y, X, Z₁, Z₂, Z₃, rankCanonicalForm_mem (hprev (r - 1) le_rfl) U₁,
    rankCanonicalForm_mem (hprev (r - 1) le_rfl) U₂,
    rankCanonicalForm_mem (hprev (r - 1) le_rfl) U₃, hZ₁word, hZ₂word, hZ₃word, ?_⟩
  apply ((hprev (r - 1) le_rfl).classify _ _).mpr
  rw [hpad]
  simp only [Z₁, Z₂, Z₃, map_mul, rankCanonicalForm_preserves_coset (hprev (r - 1) le_rfl)]

end BurnsideX.Proof
