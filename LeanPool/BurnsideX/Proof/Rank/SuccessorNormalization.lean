/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.SuccessorNormalizationIngredients
public import LeanPool.BurnsideX.Proof.Rank.SuccessorChoice
public import Mathlib.Data.Set.Image

/-! # Successor-rank normalization: an explicit frontier ingredient -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Assemble the successor representative and quotient laws from the
canonical set, its unique quotient representatives, and subword noncollapse. These
come from `rank_canonical_set_succ`, `exists_unique_rank_representative_succ` and
`canonical_subword_ne_one_succ`. -/
theorem rank_normalization_succ (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hr : 1 ≤ r)
    (triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m))
    (hprev : ∀ i, i ≤ r → RankConstructionHypotheses m n i triangles) :
    RankNormalizationHypotheses m n (r + 1) := by
  have hset := rank_canonical_set_succ m n hm hn hbound r hr triangles hprev
  have hex := exists_unique_rank_representative_succ m n hm hn hbound r hr triangles hprev hset
  have hspec := rankCanonicalForm_succ_spec n (r + 1) (by omega) hex
  let q := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r + 1, relators (m := m) n i))
  have hfixed (x : FreeGroup (Fin m)) (hx : x ∈ canonicalWords n (r + 1)) :
      rankCanonicalForm n (r + 1) x = x := by
    obtain ⟨y, _, huniq⟩ := hex x
    exact (huniq _ (hspec x)).trans (huniq x ⟨hx, rfl⟩).symm
  have hclassify (x y : FreeGroup (Fin m)) :
      rankCanonicalForm n (r + 1) x = rankCanonicalForm n (r + 1) y ↔ q x = q y := by
    constructor
    · intro heq
      exact (hspec x).2.symm.trans ((congrArg q heq).trans (hspec y).2)
    · intro heq
      obtain ⟨z, _, huniq⟩ := hex x
      exact (huniq _ (hspec x)).trans
        (huniq _ ⟨(hspec y).1, (hspec y).2.trans heq.symm⟩).symm
  refine {
    image := ?_
    nested := fun _ => hset.nested
    immediate := fun _ => hset.immediate
    fixed := hfixed
    inv := ?_
    classify := hclassify
    subword_ne_one := canonical_subword_ne_one_succ m n hm hn hbound r hr triangles hprev hset hex }
  · exact ((Set.range_eq_iff (rankCanonicalForm n (r + 1)) (canonicalWords n (r + 1))).mpr
      ⟨fun x => (hspec x).1, fun x hx => ⟨x, hfixed x hx⟩⟩).symm
  · intro x
    have hcaninv := hset.inv _ (hspec x).1
    have hcoset : q x⁻¹ = q (rankCanonicalForm n (r + 1) x)⁻¹ := by
      simpa only [map_inv] using congrArg Inv.inv
        (show q x = q (rankCanonicalForm n (r + 1) x) from (hspec x).2.symm)
    have heq := (hclassify x⁻¹ (rankCanonicalForm n (r + 1) x)⁻¹).mpr hcoset
    rwa [hfixed _ hcaninv] at heq

end BurnsideX.Proof
