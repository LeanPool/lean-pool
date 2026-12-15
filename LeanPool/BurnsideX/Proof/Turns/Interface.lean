/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-!
# Literal occurrence and turn interfaces

The predicates use their literal word meanings. Ordinary lists retain the occurrence's
position; period witnesses remain explicit. Maximality excludes every strict
interval enlargement, including a one-sided extension. It is distinct from
being an interior occurrence. Empty fractional words are not excluded silently.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- a maximal rank-j fractional occurrence at the
literal position specified by the contexts L and R. Canonicality of the ambient
word is a separate hypothesis when a construction needs it. -/
@[reducible] def IsMaximalRankOccurrence {m : ℕ} (n j : ℕ) (A : FreeGroup (Fin m))
    (L u R : List (Fin m × Bool)) : Prop :=
    0 < j ∧
        A.toWord = L ++ u ++ R ∧
        (∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n j ∧
          u <+: (List.replicate K a.toWord).flatten) ∧
        ∀ L' u' R' : List (Fin m × Bool), A.toWord = L' ++ u' ++ R' →
          (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n j ∧
            u' <+: (List.replicate K b.toWord).flatten) →
          L'.length ≤ L.length →
          L.length + u.length ≤ L'.length + u'.length → u'.length ≤ u.length

/-- A maximal rank-`j` occurrence is aligned with a rank-`j` period, and no strictly
larger fractional interval contains it. The interval can touch either word boundary. -/
theorem isMaximalRankOccurrence_iff {m : ℕ} (n j : ℕ) (A : FreeGroup (Fin m))
    (L u R : List (Fin m × Bool)) :
    IsMaximalRankOccurrence n j A L u R ↔ 0 < j ∧
      A.toWord = L ++ u ++ R ∧
      (∃ a : FreeGroup (Fin m), ∃ K : ℕ, a ^ n ∈ relators n j ∧
        u <+: (List.replicate K a.toWord).flatten) ∧
      ∀ L' u' R' : List (Fin m × Bool), A.toWord = L' ++ u' ++ R' →
        (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n j ∧
          u' <+: (List.replicate K b.toWord).flatten) →
        L'.length ≤ L.length →
        L.length + u.length ≤ L'.length + u'.length → u'.length ≤ u.length := by
  rfl

/-- a turn at a maximal occurrence followed by the
previous-rank canonicalization. Specific geometric lemmas retain the chosen
period and literal occurrence data; this relation is for chains of turns. -/
@[reducible] def IsRankTurn {m : ℕ} (n r : ℕ) (A B : FreeGroup (Fin m)) : Prop :=
    A ∈ canonicalWords n (r - 1) ∧
        ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
          IsMaximalRankOccurrence n r A L u R ∧ a ^ n ∈ relators n r ∧
          u <+: (List.replicate K a.toWord).flatten ∧
          B = rankCanonicalForm n (r - 1)
            (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R)

/-- the exact group replacement and normalization defining
a turn. The occurrence may contain at least n periods; it is not restricted to
a proper prefix of the relator. -/
theorem isRankTurn_iff {m : ℕ} (n r : ℕ) (A B : FreeGroup (Fin m)) :
    IsRankTurn n r A B ↔ A ∈ canonicalWords n (r - 1) ∧
      ∃ L u R : List (Fin m × Bool), ∃ a : FreeGroup (Fin m), ∃ K : ℕ,
        IsMaximalRankOccurrence n r A L u R ∧ a ^ n ∈ relators n r ∧
        u <+: (List.replicate K a.toWord).flatten ∧
        B = rankCanonicalForm n (r - 1)
          (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) := by
  rfl

/-- A turn lands in the earlier canonical set, using only that earlier
rank's image law. No new-rank realization is assumed. -/
theorem IsRankTurn.mem_canonicalWords {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (r - 1) triangles)
    {A B : FreeGroup (Fin m)} (hturn : IsRankTurn n r A B) :
    B ∈ canonicalWords n (r - 1) := by
  obtain ⟨_, L, u, R, a, K, _, _, _, hB⟩ := (isRankTurn_iff n r A B).mp hturn
  rw [hB]
  exact rankCanonicalForm_mem hprev _

/-- A turn preserves the rank-r quotient class. Its normalization preserves
the earlier quotient class of the modified input, which then maps to rank r;
the inserted inverse relator vanishes only after passing to rank r. -/
theorem IsRankTurn.preserves_coset {m n r : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankCoreHypotheses m n (r - 1) triangles)
    {A B : FreeGroup (Fin m)} (hturn : IsRankTurn n r A B) :
    QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) B =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) A := by
  obtain ⟨_, L, u, R, a, K, hmax, hrel, _, hB⟩ := (isRankTurn_iff n r A B).mp hturn
  have hword := ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hA : A = FreeGroup.mk L * FreeGroup.mk u * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk hword
  let X := FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hBX : f B = f X := by
    rw [hB]
    apply QuotientGroup.eq_iff_div_mem.mpr
    apply rankNormalClosure_mono (Nat.sub_le r 1)
    exact QuotientGroup.eq_iff_div_mem.mp (rankCanonicalForm_preserves_coset hprev X)
  have hrelmem : a ^ n ∈ Subgroup.normalClosure (⋃ i ≤ r, relators n i) :=
    Subgroup.subset_normalClosure (Set.mem_iUnion.mpr
      ⟨r, Set.mem_iUnion.mpr ⟨le_rfl, hrel⟩⟩)
  have hrelzero : f (a ^ n) = 1 := (QuotientGroup.eq_one_iff _).mpr hrelmem
  apply hBX.trans
  simp only [X, hA, map_mul, map_inv, hrelzero, inv_one, mul_one]
  rfl

end BurnsideX.Proof
