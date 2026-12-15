/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.UniversalCaps

/-!
# Universal caps for fractional periodic prefixes

The initial suffix may be empty, proper, or the full period. A full period is
absorbed before applying the integer-power cap, so the original fractional
length hypothesis is preserved even when only twenty-nine full powers follow.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Fractional lifting preserves any already supplied integer-period cap,
including the full-suffix case with only twenty-nine displayed powers. -/
theorem fractional_right_cap_of_periodic_cap {m : ℕ} (n i : ℕ)
    (a : FreeGroup (Fin m)) (han : a.toWord ≠ []) (Z : FreeGroup (Fin m))
    (hcap : ∀ (L : FreeGroup (Fin m)) (M : ℕ), 30 ≤ M →
      (∃ A ∈ canonicalWords n i,
        L.toWord ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
      (rankCanonicalForm n i (L * a ^ M)).toWord =
        L.toWord ++ (List.replicate (M - 15) a.toWord).flatten ++ Z.toWord) :
    ∀ (b : List (Fin m × Bool)), b <:+ a.toWord →
      ∀ (L : FreeGroup (Fin m)) (M : ℕ),
        30 * a.toWord.length ≤ b.length + M * a.toWord.length →
        (∃ A ∈ canonicalWords n i,
          L.toWord ++ b ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
        (rankCanonicalForm n i (L * FreeGroup.mk b * a ^ M)).toWord =
          L.toWord ++ b ++ (List.replicate (M - 15) a.toWord).flatten ++ Z.toWord := by
  intro b hb L M hlong hprefix
  obtain ⟨A, hA, hprefix⟩ := hprefix
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr han
  have hblen := hb.length_le
  have hM29 : 29 ≤ M := by
    by_contra hshort
    have hMle : M ≤ 28 := by omega
    have hmul := Nat.mul_le_mul_right a.toWord.length hMle
    omega
  by_cases hfull : b = a.toWord
  · subst b
    have hgroup : L * FreeGroup.mk a.toWord * a ^ M = L * a ^ (M + 1) := by
      rw [FreeGroup.mk_toWord, pow_succ', ← mul_assoc]
    have habsorbed : L.toWord ++ (List.replicate (M + 1) a.toWord).flatten <+: A.toWord := by
      simpa only [List.replicate_succ, List.flatten_cons, List.append_assoc] using hprefix
    have h := hcap L (M + 1) (by omega) ⟨A, hA, habsorbed⟩
    rw [hgroup, h, show M + 1 - 15 = (M - 15) + 1 by omega,
      List.replicate_succ, List.flatten_cons]
    simp only [List.append_assoc]
  · have hbshort : b.length < a.toWord.length := by
      by_contra hlen
      exact hfull (hb.eq_of_length (by omega))
    have hM30 : 30 ≤ M := by
      by_contra hshort
      have hMle : M ≤ 29 := by omega
      have hmul := Nat.mul_le_mul_right a.toWord.length hMle
      omega
    have hbred : FreeGroup.IsReduced b := FreeGroup.isReduced_toWord.infix hb.isInfix
    have hsmallPref : L.toWord ++ b <+: A.toWord :=
      (List.prefix_append _ _).trans hprefix
    have hLbred : FreeGroup.IsReduced (L.toWord ++ b) :=
      FreeGroup.isReduced_toWord.infix hsmallPref.isInfix
    have hLbword : (L * FreeGroup.mk b).toWord = L.toWord ++ b := by
      rw [FreeGroup.toWord_mul, FreeGroup.toWord_mk, hbred.reduce_eq, hLbred.reduce_eq]
    have hcapPref : (L * FreeGroup.mk b).toWord ++
        (List.replicate M a.toWord).flatten <+: A.toWord := by
      rw [hLbword]
      exact hprefix
    have h := hcap (L * FreeGroup.mk b) M hM30 ⟨A, hA, hcapPref⟩
    rw [hLbword] at h
    exact h

/-- The same cap works for all fractional periodic prefixes of total length
at least thirty periods. A supplied suffix is allowed to be the full period;
no extra lower bound on the displayed integer exponent is imposed. -/
theorem exists_universal_fractional_right_cap (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    ∃ Z : FreeGroup (Fin m),
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) Z =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a ^ 15) ∧
      ∀ (b : List (Fin m × Bool)), b <:+ a.toWord →
        ∀ (L : FreeGroup (Fin m)) (M : ℕ),
          30 * a.toWord.length ≤ b.length + M * a.toWord.length →
          (∃ A ∈ canonicalWords n i,
            L.toWord ++ b ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
          (rankCanonicalForm n i (L * FreeGroup.mk b * a ^ M)).toWord =
            L.toWord ++ b ++ (List.replicate (M - 15) a.toWord).flatten ++ Z.toWord := by
  obtain ⟨Z, hZ, hcap⟩ := exists_universal_periodic_right_cap
    m n hm hn hbound i hcore a ha hcyc hnot hocc
  exact ⟨Z, hZ, fractional_right_cap_of_periodic_cap n i a
    (fun h => ha.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)) Z hcap⟩

/-- The forward and inverse formulas use exactly the same universally chosen
cap. Inversion reverses the literal fractional prefix without making another
choice of a correcting witness. -/
theorem exists_universal_fractional_cap_and_inverse (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
    ∃ Z : FreeGroup (Fin m),
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) Z =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a ^ 15) ∧
      ∀ (b : List (Fin m × Bool)), b <:+ a.toWord →
        ∀ (L : FreeGroup (Fin m)) (M : ℕ),
          30 * a.toWord.length ≤ b.length + M * a.toWord.length →
          (∃ A ∈ canonicalWords n i,
            L.toWord ++ b ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
          (rankCanonicalForm n i (L * FreeGroup.mk b * a ^ M)).toWord =
              L.toWord ++ b ++ (List.replicate (M - 15) a.toWord).flatten ++ Z.toWord ∧
            (rankCanonicalForm n i (L * FreeGroup.mk b * a ^ M)⁻¹).toWord =
              (Z⁻¹).toWord ++ (List.replicate (M - 15) (a⁻¹).toWord).flatten ++
                FreeGroup.invRev b ++ (L⁻¹).toWord := by
  obtain ⟨Z, hZ, hcap⟩ := exists_universal_fractional_right_cap
    m n hm hn hbound i hcore a ha hcyc hnot hocc
  refine ⟨Z, hZ, ?_⟩
  intro b hb L M hlong hprefix
  have h := hcap b hb L M hlong hprefix
  refine ⟨h, ?_⟩
  rw [(hcore i le_rfl).inv, FreeGroup.toWord_inv, h]
  simp only [FreeGroup.invRev_append, invRev_flatten_replicate,
    ← FreeGroup.toWord_inv, List.append_assoc]

end BurnsideX.Proof
