/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneSides

/-!
# Explicit single-letter seam triangles

These are word and quotient facts for supplied sides. No canonical-product
correspondence or existence of a selected rank-one triangle family is asserted.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Complementing one same-letter seam gives the three supplied triangle
sides. The exponents may include zero; positivity is needed only in the later
word-reduction statement, not for the triangle equation. -/
theorem isCanonicalTriangle_complementary_powers_of_single_letter {m : ℕ} (n : ℕ)
    (a : FreeGroup (Fin m)) (ha : a.toWord.length = 1) (u v t : ℕ)
    (hsum : u + v + t = n) :
    IsCanonicalTriangle n 1 (a ^ u) (a ^ v) (a⁻¹ ^ t) := by
  have hfree (k : ℕ) : IsPowerFreeModulo n 1 15 (a ^ k) :=
    (zpow_single_letter_side_freeness n 1 le_rfl a (a ^ k) ha (k : ℤ)
      (zpow_natCast a k).symm).1
  have hainv : a⁻¹.toWord.length = 1 := by
    rw [FreeGroup.toWord_inv, FreeGroup.invRev_length]
    exact ha
  have hfreeinv : IsPowerFreeModulo n 1 15 (a⁻¹ ^ t) :=
    (zpow_single_letter_side_freeness n 1 le_rfl a⁻¹ (a⁻¹ ^ t) hainv (t : ℤ)
      (zpow_natCast a⁻¹ t).symm).1
  apply (isCanonicalTriangle_iff n 1 _ _ _).mpr
  refine ⟨hfree u, hfree v, hfreeinv, ?_⟩
  have hproduct : a ^ u * a ^ v * (a⁻¹ ^ t)⁻¹ = a ^ n := by
    rw [← inv_pow, inv_inv, ← pow_add, ← pow_add, hsum]
  rw [hproduct]
  apply Subgroup.subset_normalClosure
  exact Set.mem_iUnion.mpr ⟨1, Set.mem_iUnion.mpr ⟨le_rfl,
    (mem_relators_one_iff n (a ^ n)).mpr ⟨a, ha, rfl⟩⟩⟩

/-- The supplied complementary seam has the expected equality in the rank-one
quotient. This does not identify its canonical representative. -/
theorem rankOne_quotient_complementary_seam {m : ℕ} (n : ℕ)
    (a : FreeGroup (Fin m)) (ha : a.toWord.length = 1) (u v t : ℕ)
    (hsum : u + v + t = n) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) (a ^ u * a ^ v) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ 1, relators n i)) (a⁻¹ ^ t) := by
  apply QuotientGroup.eq_iff_div_mem.mpr
  have htri := isCanonicalTriangle_complementary_powers_of_single_letter n a ha u v t hsum
  have hmem := ((isCanonicalTriangle_iff n 1 _ _ _).mp htri).2.2.2
  simpa only [div_eq_mul_inv] using hmem

/-- A nonempty constant run preserves free reduction when its outer adjacent
letters have different generators. This is a word statement with explicit ends. -/
theorem isReduced_append_replicate_of_generator_ne {α : Type*}
    (L R : List (α × Bool)) (a : α × Bool) (K : ℕ) (hK : 0 < K)
    (hL : FreeGroup.IsReduced L) (hR : FreeGroup.IsReduced R)
    (hleft : ∀ x ∈ L.getLast?, x.1 ≠ a.1)
    (hright : ∀ x ∈ R.head?, a.1 ≠ x.1) :
    FreeGroup.IsReduced (L ++ List.replicate K a ++ R) := by
  have hleftred : FreeGroup.IsReduced (L ++ [a]) := by
    apply List.isChain_append.mpr
    refine ⟨hL, List.isChain_singleton a, ?_⟩
    intro x hx y hy hgen
    have hy' : y = a := by simpa only [List.head?_cons, Option.mem_def, Option.some.injEq] using
        hy.symm
    subst y
    exact False.elim (hleft x hx hgen)
  have hrightred : FreeGroup.IsReduced ([a] ++ R) := by
    apply List.isChain_append.mpr
    refine ⟨List.isChain_singleton a, hR, ?_⟩
    intro x hx y hy hgen
    have hx' : x = a := by simpa only [List.getLast?_singleton, Option.mem_def, Option.some.injEq]
        using hx.symm
    subst x
    exact False.elim (hright y hy hgen)
  have hbase := FreeGroup.IsReduced.append_overlap hleftred hrightred (List.cons_ne_nil a [])
  have hrepeat := FreeGroup.IsReduced.append_flatten_replicate_append
    FreeGroup.IsCyclicallyReduced.singleton hbase (by omega : K ≠ 0)
  simpa only [List.flatten_replicate_singleton] using hrepeat

/-- Replacing the meeting run by a nonempty run of the opposite sign creates
no free cancellation when the outer neighboring generators differ from it. -/
theorem isReduced_opposite_sign_seam {α : Type*}
    (L R : List (α × Bool)) (a : α × Bool) (t : ℕ) (ht : 0 < t)
    (hL : FreeGroup.IsReduced L) (hR : FreeGroup.IsReduced R)
    (hleft : ∀ x ∈ L.getLast?, x.1 ≠ a.1)
    (hright : ∀ x ∈ R.head?, a.1 ≠ x.1) :
    FreeGroup.IsReduced (L ++ List.replicate t (a.1, !a.2) ++ R) :=
  isReduced_append_replicate_of_generator_ne L R (a.1, !a.2) t ht hL hR hleft hright

end BurnsideX.Proof
