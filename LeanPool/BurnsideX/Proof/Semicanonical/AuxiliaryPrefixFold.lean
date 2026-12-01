/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Semicanonical.RefinedProductEvaluation
public import Mathlib.Data.List.Induction

/-! # Prefix collection using the explicit product before associativity -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

theorem rank_auxiliary_prefix_fold_eq_class {m n s : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hcore : RankCoreHypotheses m n (s - 1) triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (hmul : RankAuxiliaryMulRealizationHypotheses m n s (rankAuxiliaryMul n s))
    (generators : Fin m → RankAuxiliaryClass m n s)
    (hletters : ∀ x : Fin m × Bool,
      FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x]))
    (hsigned : ∀ x : Fin m × Bool,
      cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)) =
        rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hletters x⟩)
    (w : List (Fin m × Bool))
    (hprefix : ∀ j, j ≤ w.length →
      rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j)) ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
          (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))))
    (hwhole : rankCanonicalForm n (s - 1) (FreeGroup.mk w) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) (FreeGroup.mk w))) :
    w.foldl (fun a x => rankAuxiliaryMul n s a
      (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) =
      rankAuxiliaryClassOf n s ⟨rankCanonicalForm n (s - 1) (FreeGroup.mk w), hwhole⟩ := by
  induction w using List.reverseRecOn with
  | nil =>
    simpa only [List.foldl_nil, ← FreeGroup.one_eq_mk, hcore.fixed 1 hOne.1] using
      rankAuxiliaryOne_eq_class n s hOne
  | append_singleton w x ih =>
    have hprefixW (j : ℕ) (hj : j ≤ w.length) :
        rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j)) ∈ canonicalWords n (s - 1) ∧
          ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46)
            (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))) := by
      have h := hprefix j (by simp only [List.length_append, List.length_singleton]; omega)
      simpa only [List.take_append_of_le_length hj] using h
    have hwholeW : rankCanonicalForm n (s - 1) (FreeGroup.mk w) ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (rankCanonicalForm n (s - 1) (FreeGroup.mk
            w)) := by
      simpa only [List.take_length] using hprefixW w.length le_rfl
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih hprefixW hwholeW, hsigned x]
    apply hmul.bounded_product
      ⟨rankCanonicalForm n (s - 1) (FreeGroup.mk w), hwholeW⟩
      ⟨FreeGroup.mk [x], hletters x⟩
      ⟨rankCanonicalForm n (s - 1) (FreeGroup.mk (w ++ [x])), hwhole⟩
    rw [rankCanonicalForm_mul_left hcore, FreeGroup.mul_mk]

/-- Collect a literal word through refinements of its old-normalized
prefixes. Each product is evaluated on the two raw inputs and its selected
narrow endpoint, so the induction only uses a 61 bound on the raw prefix. -/
theorem rank_auxiliary_prefix_fold_eq_refined_class {m n s : ℕ}
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankConstructionHypotheses m n i triangles)
    (hOne : (1 : FreeGroup (Fin m)) ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower (m := m) n s ((n : ℚ) / 2 + 46) 1)
    (hmul : RankAuxiliaryMulRealizationHypotheses m n s (rankAuxiliaryMul n s))
    (generators : Fin m → RankAuxiliaryClass m n s)
    (hletters : ∀ x : Fin m × Bool,
      FreeGroup.mk [x] ∈ canonicalWords n (s - 1) ∧
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) (FreeGroup.mk [x]))
    (hsigned : ∀ x : Fin m × Bool,
      cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1)) =
        rankAuxiliaryClassOf n s ⟨FreeGroup.mk [x], hletters x⟩)
    (w : List (Fin m × Bool))
    (hprefix : ∀ j, j ≤ w.length →
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
        (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))) ∧
      ∃ B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
          ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
        IsSemicanonicalTurnEquivalent n s (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j)))
            B.val ∧
        Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
          (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))) B.val)
    (D : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
      ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X})
    (hDequiv : IsSemicanonicalTurnEquivalent n s (rankCanonicalForm n (s - 1) (FreeGroup.mk w))
        D.val)
    (hDpath : Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
      (rankCanonicalForm n (s - 1) (FreeGroup.mk w)) D.val) :
    w.foldl (fun a x => rankAuxiliaryMul n s a
      (cond x.2 (generators x.1) (rankAuxiliaryInv n s (generators x.1))))
        (rankAuxiliaryOne n s hOne) = rankAuxiliaryClassOf n s D := by
  have hsPos : 0 < s := (Nat.succ_pos 1).trans_le hs
  have hcores : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles :=
    fun i hi => (hprev i hi).toRankCoreHypotheses
  have hcore := hcores (s - 1) le_rfl
  have h58 : (n : ℚ) / 2 + 46 ≤ (n : ℚ) / 2 + 77 :=
    add_le_add_right (Nat.cast_le.mpr (Nat.le_add_right 46 31)) _
  have h61 : (n : ℚ) / 2 + 61 ≤ (n : ℚ) / 2 + 77 :=
    add_le_add_right (Nat.cast_le.mpr (Nat.le_add_right 61 16)) _
  induction w using List.reverseRecOn generalizing D with
  | nil =>
    have hEq := equivalence_semicanonical_turns_on_subtype m n hm hn hbound s hsPos hcores _ h58
    have hD : IsSemicanonicalTurnEquivalent n s 1 D.val := by
      simpa only [← FreeGroup.one_eq_mk, hcore.fixed 1 hOne.1] using hDequiv
    exact (rankAuxiliaryOne_eq_class n s hOne).trans
      ((rankAuxiliaryClassOf_eq_iff n s hEq ⟨1, hOne⟩ D).mpr hD)
  | append_singleton w x ih =>
    have hTake (j : ℕ) (hj : j ≤ w.length) : (w ++ [x]).take j = w.take j :=
      List.take_append_of_le_length hj
    have hPrefixLength : w.length ≤ (w ++ [x]).length := (List.prefix_append w [x]).length_le
    -- Keep the same representative for the recursive call and the product.
    have hEarlier (j : ℕ) (hj : j ≤ w.length) :
        ¬HasLargeRankPower n s ((n : ℚ) / 2 + 61)
          (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))) ∧
        ∃ B : {X : FreeGroup (Fin m) // X ∈ canonicalWords n (s - 1) ∧
            ¬HasLargeRankPower n s ((n : ℚ) / 2 + 46) X},
          IsSemicanonicalTurnEquivalent n s (rankCanonicalForm n (s - 1) (FreeGroup.mk
              (w.take j))) B.val ∧
          Relation.ReflTransGen (IsRankTurnAtLeast n s ((n : ℚ) / 2 + 15))
            (rankCanonicalForm n (s - 1) (FreeGroup.mk (w.take j))) B.val := by
      simpa only [hTake j hj] using hprefix j (hj.trans hPrefixLength)
    obtain ⟨hRawPrev, E, hPrevEq, hPrevPath⟩ := hEarlier w.length le_rfl
    simp only [List.take_length] at hRawPrev hPrevEq hPrevPath
    have hRaw := (hprefix (w ++ [x]).length le_rfl).1
    simp only [List.take_length] at hRaw
    let U := rankCanonicalForm n (s - 1) (FreeGroup.mk w)
    let X := FreeGroup.mk [x]
    have hX : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) X :=
      fun h => (hletters x).2 (h.mono_threshold h58)
    have hU : ¬HasLargeRankPower n s ((n : ℚ) / 2 + 77) U :=
      fun h => hRawPrev (h.mono_threshold h61)
    have hProduct : rankCanonicalForm n (s - 1) (U * X) =
        rankCanonicalForm n (s - 1) (FreeGroup.mk (w ++ [x])) := by
      simp only [U, X, rankCanonicalForm_mul_left hcore, FreeGroup.mul_mk]
    have hEndpoint := auxiliary_endpoint_of_normalized_refinement hm hn hbound hs hprev
      (rankCanonicalForm_mem hcore _) (hletters x).1 hU hX D.property.1 D.property.2
      (hProduct.symm ▸ hRaw) (hProduct.symm ▸ hDpath)
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [ih hEarlier E hPrevEq hPrevPath, hsigned x]
    exact auxiliary_mul_eq_of_wide_representatives hm hn hbound hs hprev hmul
      E ⟨X, hletters x⟩ D U X (hPrevEq.symm m n hm hn hbound s hsPos hcores)
      (IsSemicanonicalTurnEquivalent.refl n s X (hletters x).1 hX) hEndpoint

end BurnsideX.Proof
