/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.FractionalCaps

/-!
# One coherent pair of power and context caps

The pure-power caps are fixed first. Their forward and inverse universal laws
are derived from those same words, without making independent context choices.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A supplied pure-power family determines both fractional context laws and
the inverse pure-power family. The right caps are the given X and Y⁻¹. -/
theorem coherent_fractional_caps_of_power_shape {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ i → RankCoreHypotheses m n j triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j)) (Y X : FreeGroup (Fin m))
    (hY : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) Y =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a ^ 15))
    (hX : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) X =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a ^ 15))
    (hshape : ∀ M : ℕ, 60 ≤ M → (rankCanonicalForm n i (a ^ M)).toWord =
      Y.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ X.toWord) :
    (∀ M : ℕ, 60 ≤ M → (rankCanonicalForm n i (a⁻¹ ^ M)).toWord =
      (X⁻¹).toWord ++ (List.replicate (M - 30) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord) ∧
    (∀ (b : List (Fin m × Bool)), b <:+ a.toWord →
      ∀ (L : FreeGroup (Fin m)) (M : ℕ),
        30 * a.toWord.length ≤ b.length + M * a.toWord.length →
        (∃ A ∈ canonicalWords n i,
          L.toWord ++ b ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
        (rankCanonicalForm n i (L * FreeGroup.mk b * a ^ M)).toWord =
          L.toWord ++ b ++ (List.replicate (M - 15) a.toWord).flatten ++ X.toWord) ∧
    (∀ (b : List (Fin m × Bool)), b <:+ (a⁻¹).toWord →
      ∀ (L : FreeGroup (Fin m)) (M : ℕ),
        30 * (a⁻¹).toWord.length ≤ b.length + M * (a⁻¹).toWord.length →
        (∃ A ∈ canonicalWords n i,
          L.toWord ++ b ++ (List.replicate M (a⁻¹).toWord).flatten <+: A.toWord) →
        (rankCanonicalForm n i (L * FreeGroup.mk b * a⁻¹ ^ M)).toWord =
          L.toWord ++ b ++ (List.replicate (M - 15) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord) := by
  have hshapeInv (M : ℕ) (hM : 60 ≤ M) :
      (rankCanonicalForm n i (a⁻¹ ^ M)).toWord =
        (X⁻¹).toWord ++ (List.replicate (M - 30) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord := by
    rw [inv_pow, (hcore i le_rfl).inv, FreeGroup.toWord_inv, hshape M hM]
    simp only [FreeGroup.invRev_append, invRev_flatten_replicate,
      ← FreeGroup.toWord_inv, List.append_assoc]
  have hYInv : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) Y⁻¹ =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a⁻¹ ^ 15) := by
    rw [map_inv, hY, ← map_inv, inv_pow]
  have hcapX := (hcore i le_rfl).periodic_right_cap_of_sixty a ha hcyc hnot
    Y X hX (hshape 60 (by omega))
  have hcapYInv := (hcore i le_rfl).periodic_right_cap_of_sixty a⁻¹ ha.inv
    (cyclicallyReduced_inv a hcyc) (inv_pow_not_mem_rankRelators_upto hcore a hnot)
    X⁻¹ Y⁻¹ hYInv (hshapeInv 60 (by omega))
  exact ⟨hshapeInv,
    fractional_right_cap_of_periodic_cap n i a
      (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) X hcapX,
    fractional_right_cap_of_periodic_cap n i a⁻¹
      (fun h => ha.inv.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) Y⁻¹ hcapYInv⟩

/-- One pair supplies the two pure-power families and both universal fractional
context laws, retaining the original power-free boundary certificates. -/
theorem exists_coherent_periodic_caps (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (i : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : ∀ j, j ≤ i → RankCoreHypotheses m n j triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j))
    (hocc : ∃ A ∈ canonicalWords n i,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∃ Y X : FreeGroup (Fin m),
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) Y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a ^ 15) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) X =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a ^ 15) ∧
      (∃ D : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
        IsPowerFreeModulo n i 15 D ∧ v <:+ (List.replicate 15 a.toWord).flatten ∧
          Y.toWord = D.toWord ++ v) ∧
      (∃ D : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
        IsPowerFreeModulo n i 15 D ∧ v <+: (List.replicate 15 a.toWord).flatten ∧
          X.toWord = v ++ D.toWord) ∧
      (∀ M : ℕ, 60 ≤ M → (rankCanonicalForm n i (a ^ M)).toWord =
        Y.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ X.toWord) ∧
      (∀ M : ℕ, 60 ≤ M → (rankCanonicalForm n i (a⁻¹ ^ M)).toWord =
        (X⁻¹).toWord ++ (List.replicate (M - 30) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord) ∧
      (∀ (b : List (Fin m × Bool)), b <:+ a.toWord →
        ∀ (L : FreeGroup (Fin m)) (M : ℕ),
          30 * a.toWord.length ≤ b.length + M * a.toWord.length →
          (∃ A ∈ canonicalWords n i,
            L.toWord ++ b ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
          (rankCanonicalForm n i (L * FreeGroup.mk b * a ^ M)).toWord =
            L.toWord ++ b ++ (List.replicate (M - 15) a.toWord).flatten ++ X.toWord) ∧
      (∀ (b : List (Fin m × Bool)), b <:+ (a⁻¹).toWord →
        ∀ (L : FreeGroup (Fin m)) (M : ℕ),
          30 * (a⁻¹).toWord.length ≤ b.length + M * (a⁻¹).toWord.length →
          (∃ A ∈ canonicalWords n i,
            L.toWord ++ b ++ (List.replicate M (a⁻¹).toWord).flatten <+: A.toWord) →
          (rankCanonicalForm n i (L * FreeGroup.mk b * a⁻¹ ^ M)).toWord =
            L.toWord ++ b ++ (List.replicate (M - 15) (a⁻¹).toWord).flatten ++ (Y⁻¹).toWord) := by
  obtain ⟨Y, X, hY, hX, hYend, hXend, hshape⟩ := canonical_power_shape_with_boundaries
    m n hm hn hbound i hcore a ha hcyc hnot hocc
  obtain ⟨hshapeInv, hcapX, hcapYInv⟩ := coherent_fractional_caps_of_power_shape
    hcore a ha hcyc hnot Y X hY hX hshape
  exact ⟨Y, X, hY, hX, hYend, hXend, hshape, hshapeInv, hcapX, hcapYInv⟩

end BurnsideX.Proof
