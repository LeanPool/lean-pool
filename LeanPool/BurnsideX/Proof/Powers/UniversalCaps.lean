/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Powers.Contexts

/-!
# Universal correcting caps of a primitive periodic prefix

The right cap is chosen from a pure power, before any left context is supplied.
It therefore works simultaneously for different canonical containing prefixes.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A supplied pure-sixty shape determines a universal right cap. The cap is
not reselected, so this law can preserve a previously chosen coherent pair. -/
theorem RankCoreHypotheses.periodic_right_cap_of_sixty {m n i : ℕ}
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (h : RankCoreHypotheses m n i triangles)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ j ≤ i, relators n j))
    (Y Z : FreeGroup (Fin m))
    (hZ : QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) Z =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators n j)) (a ^ 15))
    (hsixty : (rankCanonicalForm n i (a ^ 60)).toWord =
      Y.toWord ++ (List.replicate 30 a.toWord).flatten ++ Z.toWord) :
    ∀ (L : FreeGroup (Fin m)) (M : ℕ), 30 ≤ M →
      (∃ A ∈ canonicalWords n i,
        L.toWord ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
      (rankCanonicalForm n i (L * a ^ M)).toWord =
        L.toWord ++ (List.replicate (M - 15) a.toWord).flatten ++ Z.toWord := by
  let B := rankCanonicalForm n i (a ^ 60)
  have hBword : B.toWord =
      Y.toWord ++ (List.replicate 15 a.toWord).flatten ++
        (List.replicate 15 a.toWord).flatten ++ Z.toWord := by
    have h := hsixty
    change B.toWord = Y.toWord ++ (List.replicate 30 a.toWord).flatten ++ Z.toWord at h
    rw [show 30 = 15 + 15 by rfl, List.replicate_add, List.flatten_append] at h
    simpa only [List.append_assoc] using h
  have hBred : FreeGroup.IsReduced
      (Y.toWord ++ (List.replicate 15 a.toWord).flatten ++
        (List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [← hBword]
    exact FreeGroup.isReduced_toWord
  let P := Y * a ^ 15
  have hPword : P.toWord = Y.toWord ++ (List.replicate 15 a.toWord).flatten := by
    rw [FreeGroup.toWord_mul, word_pow_of_cyclicallyReduced a hcyc 15,
      FreeGroup.IsReduced.reduce_eq hBred.left_of_append.left_of_append]
  have hBgroup : B = P * a ^ 15 * Z := by
    have h := congrArg FreeGroup.mk hBword
    simpa only [← FreeGroup.mul_mk, ← word_pow_of_cyclicallyReduced a hcyc 15,
      FreeGroup.mk_toWord, P] using h
  have hrightMem : P * a ^ 15 * Z ∈ canonicalWords n i := by
    rw [← hBgroup]
    exact rankCanonicalForm_mem h _
  have hrightRed : FreeGroup.IsReduced
      (P.toWord ++ (List.replicate 15 a.toWord).flatten ++ Z.toWord) := by
    rw [hPword]
    exact hBred
  intro L M hM hprefix
  obtain ⟨A, hA, hprefix⟩ := hprefix
  have hshortPref : L.toWord ++ (List.replicate 15 a.toWord).flatten <+: A.toWord := by
    obtain ⟨T, hT⟩ := flatten_replicate_prefix a.toWord (show 15 ≤ M by omega)
    have hp : L.toWord ++ (List.replicate 15 a.toWord).flatten <+:
        L.toWord ++ (List.replicate M a.toWord).flatten :=
      ⟨T, by rw [List.append_assoc, hT]⟩
    exact hp.trans hprefix
  obtain ⟨T, hT⟩ := hshortPref
  have hTred : FreeGroup.IsReduced T := by
    have hred := FreeGroup.isReduced_toWord (x := A)
    rw [← hT] at hred
    exact hred.right_of_append
  let R := FreeGroup.mk T
  have hRword : R.toWord = T := by rw [FreeGroup.toWord_mk, hTred.reduce_eq]
  have hleftRed : FreeGroup.IsReduced
      (L.toWord ++ (List.replicate 15 a.toWord).flatten ++ R.toWord) := by
    rw [hRword, hT]
    exact FreeGroup.isReduced_toWord
  have hAgroup : L * a ^ 15 * R = A := by
    have h := congrArg FreeGroup.mk hT
    simpa only [← FreeGroup.mul_mk, ← word_pow_of_cyclicallyReduced a hcyc 15,
      FreeGroup.mk_toWord, R] using h
  have hleftMem : L * a ^ 15 * R ∈ canonicalWords n i := by rw [hAgroup]; exact hA
  obtain ⟨hmem, hred⟩ := h.extend a ha hnot L R P Z
    hleftRed hrightRed hleftMem hrightMem (M - 15) (by omega)
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ j ≤ i, relators (m := m) n j))
  have hquot : f (L * a ^ (M - 15) * Z) = f (L * a ^ M) := by
    calc
      _ = f L * (f (a ^ (M - 15)) * f (a ^ 15)) := by
        rw [map_mul, map_mul, hZ, mul_assoc]
      _ = f L * f (a ^ M) := by
        rw [← map_mul, ← pow_add, Nat.sub_add_cancel (by omega : 15 ≤ M)]
      _ = _ := (map_mul f L (a ^ M)).symm
  have hcan := (h.classify (L * a ^ M) (L * a ^ (M - 15) * Z)).mpr hquot.symm
  rw [h.fixed _ hmem] at hcan
  rw [hcan, FreeGroup.toWord_mul, FreeGroup.toWord_mul,
    word_pow_of_cyclicallyReduced a hcyc (M - 15),
    FreeGroup.IsReduced.reduce_eq hred.left_of_append, hred.reduce_eq]

/-- One fixed cap corrects every sufficiently long canonical periodic prefix
of the supplied primitive period. The cap depends only on the rank and period,
not on the left context, exponent, or canonical containing word. -/
theorem exists_universal_periodic_right_cap (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n)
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
      ∀ (L : FreeGroup (Fin m)) (M : ℕ), 30 ≤ M →
        (∃ A ∈ canonicalWords n i,
          L.toWord ++ (List.replicate M a.toWord).flatten <+: A.toWord) →
        (rankCanonicalForm n i (L * a ^ M)).toWord =
          L.toWord ++ (List.replicate (M - 15) a.toWord).flatten ++ Z.toWord := by
  obtain ⟨Y, Z, _, hZ, _, _, hshape⟩ := canonical_power_shape_with_boundaries
    m n hm hn hbound i hcore a ha hcyc hnot hocc
  exact ⟨Z, hZ, (hcore i le_rfl).periodic_right_cap_of_sixty a ha hcyc hnot Y Z hZ
    (hshape 60 (by omega))⟩

end BurnsideX.Proof
