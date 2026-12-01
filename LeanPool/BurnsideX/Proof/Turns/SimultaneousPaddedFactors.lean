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

/-! # The same padded left factor for two periodic turns -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Two canonical words with the same left context and period admit padded
turn factorizations with one cap pair and an identical first factor. The
normalized inputs and pure-power exponents are retained explicitly for the
subsequent comparison of their first canonical triangles. -/
theorem exists_simultaneous_canonical_padded_turn_factors (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (A : Bool → FreeGroup (Fin m))
    (ha : a ^ n ∈ relators n r) (hA : ∀ t, A t ∈ canonicalWords n (r - 1))
    (L : List (Fin m × Bool)) (b R : Bool → List (Fin m × Bool))
    (hb : ∀ t, b t <+: a.toWord) (k : Bool → ℕ) (N : ℕ)
    (hk : ∀ t, 15 ≤ k t) (hshort : ∀ t, k t < n + 15) (hN : 30 ≤ N)
    (hword : ∀ t, (A t).toWord = L ++ (List.replicate (k t) a.toWord).flatten ++ b t ++ R t) :
    ∃ Y X Z₁ : FreeGroup (Fin m), ∃ Z₂ Z₃ : Bool → FreeGroup (Fin m),
      Z₁ ∈ canonicalWords n (r - 1) ∧
      Z₁ = rankCanonicalForm n (r - 1) (FreeGroup.mk L * a ^ (N + 15)) ∧
      Z₁.toWord = L ++ (List.replicate N a.toWord).flatten ++ X.toWord ∧
      ∀ t,
        Z₂ t ∈ canonicalWords n (r - 1) ∧ Z₃ t ∈ canonicalWords n (r - 1) ∧
        Z₂ t = rankCanonicalForm n (r - 1) ((a⁻¹) ^ (2 * N + 30 + n - k t)) ∧
        Z₃ t = rankCanonicalForm n (r - 1)
          (a ^ (N + 15) * FreeGroup.mk (b t) * FreeGroup.mk (R t)) ∧
        2 * N + 30 + n - k t - 30 = 2 * N + n - k t ∧
        (Z₂ t).toWord = (X⁻¹).toWord ++
          (List.replicate (2 * N + n - k t) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord ∧
        (Z₃ t).toWord = Y.toWord ++ (List.replicate N a.toWord).flatten ++ b t ++ R t ∧
        rankCanonicalForm n (r - 1) (Z₁ * Z₂ t * Z₃ t) =
          rankCanonicalForm n (r - 1)
            (FreeGroup.mk L * ((a ^ n)⁻¹ *
              FreeGroup.mk ((List.replicate (k t) a.toWord).flatten ++ b t)) * FreeGroup.mk
                  (R t)) := by
  have haprop := root_properties_of_pow_mem_relators n r (by omega) hr a ha
  have hnot := relator_not_mem_earlier_of_definition n r (by omega) hr (a ^ n) ha
  have hred (t : Bool) : FreeGroup.IsReduced
      (L ++ (List.replicate (k t) a.toWord).flatten ++ b t ++ R t) := by
    rw [← hword t]
    exact FreeGroup.isReduced_toWord
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq (hred false).left_of_append.left_of_append.left_of_append]
  have hRword (t : Bool) : (FreeGroup.mk (R t)).toWord = R t := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq (hred t).right_of_append]
  have hocc : ∃ B ∈ canonicalWords n (r - 1),
      (List.replicate 15 a.toWord).flatten <:+: B.toWord := by
    refine ⟨A false, hA false, (flatten_replicate_prefix a.toWord (hk false)).isInfix.trans ?_⟩
    exact ⟨L, b false ++ R false, by simpa only [List.append_assoc] using (hword false).symm⟩
  obtain ⟨Y, X, _, _, _, _, _, hshapeInv, hcapX, hcapYInv⟩ :=
    exists_coherent_periodic_caps m n hm hn hbound (r - 1) hprev
      a haprop.1 haprop.2 hnot hocc
  have hcont (t : Bool) : ∃ C ∈ canonicalWords n (r - 1),
      C.toWord = L ++ (List.replicate ((N + 15) + (N + 15)) a.toWord).flatten ++ b t ++ R t ∧
      L ++ (List.replicate (N + 15) a.toWord).flatten <+: C.toWord ∧
      (List.replicate (N + 15) a.toWord).flatten ++ b t ++ R t <:+ C.toWord := by
    exact (hprev (r - 1) le_rfl).exists_periodic_containing_word a haprop.1 hnot
      (A t) (hA t) L (b t) (R t) (k t) (hk t) (hword t) (N + 15) (N + 15) (by omega)
  choose C hC _ hprefix hsuffix using hcont
  let U₁ := FreeGroup.mk L * a ^ (N + 15)
  let U₂ := fun t => (a⁻¹) ^ (2 * N + 30 + n - k t)
  let U₃ := fun t => a ^ (N + 15) * FreeGroup.mk (b t) * FreeGroup.mk (R t)
  let Z₁ := rankCanonicalForm n (r - 1) U₁
  let Z₂ := fun t => rankCanonicalForm n (r - 1) (U₂ t)
  let Z₃ := fun t => rankCanonicalForm n (r - 1) (U₃ t)
  have hZ₁word : Z₁.toWord = L ++ (List.replicate N a.toWord).flatten ++ X.toWord := by
    have h := hcapX [] (by simp only [List.nil_suffix]) (FreeGroup.mk L) (N + 15)
      (by simpa only [List.length_nil, zero_add] using
        Nat.mul_le_mul_right a.toWord.length (show 30 ≤ N + 15 by omega))
      ⟨C false, hC false, by simpa only [hLword, List.append_nil] using hprefix false⟩
    simpa only [Z₁, U₁, show FreeGroup.mk ([] : List (Fin m × Bool)) = 1 from rfl,
      mul_one, hLword, List.append_nil, show N + 15 - 15 = N by omega] using h
  have hZ₂word (t : Bool) : (Z₂ t).toWord = (X⁻¹).toWord ++
      (List.replicate (2 * N + n - k t) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord := by
    simpa only [Z₂, U₂, show 2 * N + 30 + n - k t - 30 = 2 * N + n - k t by
      have := hshort t; omega]
      using hshapeInv (2 * N + 30 + n - k t) (by have := hshort t; omega)
  have hZ₃word (t : Bool) : (Z₃ t).toWord =
      Y.toWord ++ (List.replicate N a.toWord).flatten ++ b t ++ R t := by
    have hlong : 30 * a.toWord.length ≤ (b t).length + (N + 15) * a.toWord.length :=
      (Nat.mul_le_mul_right a.toWord.length (show 30 ≤ N + 15 by omega)).trans
        (Nat.le_add_left _ _)
    have h := fractional_left_cap_of_inverse_right_cap (hprev (r - 1) le_rfl)
      a Y hcapYInv (b t) (hb t) (FreeGroup.mk (R t)) (N + 15) hlong
        ⟨C t, hC t, by simpa only [hRword t] using hsuffix t⟩
    simpa only [Z₃, U₃, hRword t, show N + 15 - 15 = N by omega] using h
  have hpad (t : Bool) :
      FreeGroup.mk L * ((a ^ n)⁻¹ *
        FreeGroup.mk ((List.replicate (k t) a.toWord).flatten ++ b t)) * FreeGroup.mk (R t) =
          U₁ * U₂ t * U₃ t := by
    rw [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
    exact padded_complement_product a (FreeGroup.mk L) (FreeGroup.mk (b t)) (FreeGroup.mk (R t))
      n (k t) N (by have := hshort t; omega)
  refine ⟨Y, X, Z₁, Z₂, Z₃, rankCanonicalForm_mem (hprev (r - 1) le_rfl) U₁,
    rfl, hZ₁word, ?_⟩
  intro t
  refine ⟨rankCanonicalForm_mem (hprev (r - 1) le_rfl) (U₂ t),
    rankCanonicalForm_mem (hprev (r - 1) le_rfl) (U₃ t), rfl, rfl,
    by have := hshort t; omega, hZ₂word t, hZ₃word t, ?_⟩
  apply ((hprev (r - 1) le_rfl).classify _ _).mpr
  rw [hpad t]
  simp only [Z₁, Z₂, Z₃, map_mul, rankCanonicalForm_preserves_coset (hprev (r - 1) le_rfl)]

end BurnsideX.Proof
