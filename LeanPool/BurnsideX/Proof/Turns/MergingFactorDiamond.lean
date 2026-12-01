/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.MergingFactors
public import LeanPool.BurnsideX.Proof.Turns.RetainedProductMeasuredTurn
public import LeanPool.BurnsideX.Proof.Turns.ArbitrarySuffixPhase

/-! # The fourth corner for an arbitrary right-hand turn -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Once the actual right-hand occurrence is retained after the left turn,
the fourth corner has either a retained31-period left turn or the very high
cancelled inverse. No upper bound is imposed on the right-hand occurrence.
The common suffix carries its endpoint phase in the old quotient. -/
theorem merging_factor_diamond_of_retained_right_occurrence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B₁ B₂ C a b c : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R M z T M' z' x : List (Fin m × Bool)) (K J I : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten)
    (hz' : z' <+: (List.replicate I c.toWord).flatten)
    (horder : L.length < M.length)
    (hulong : 94 * a.toWord.length ≤ u.length) (hzlong : 31 * b.toWord.length ≤ z.length)
    (hB₁ : B₁ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hB₂ : B₂ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk z * FreeGroup.mk T))
    (hmaxZ' : IsMaximalRankOccurrence n r B₁ M' z' T)
    (hx : x <:+ z) (hx' : x <:+ z') (hxlong : 16 * b.toWord.length ≤ x.length)
    (hC : C = rankCanonicalForm n (r - 1)
      (FreeGroup.mk M' * (c ^ n)⁻¹ * FreeGroup.mk z' * FreeGroup.mk T)) :
    IsRankTurnAtLeast n r 31 B₂ C ∨ IsRankTurnAtLeast n r ((n : ℚ) - 61) C B₂ := by
  let Z₁ := rankCanonicalForm n (r - 1) (FreeGroup.mk M)
  let Z₂ := rankCanonicalForm n (r - 1) (FreeGroup.mk (z ++ T))
  obtain ⟨W₁, W₂, v, S, N, hmaxV, hv, hloss, hW₁, _ht₁, ht₂,
      hproduct, hfactor₁, hfactor₂⟩ :=
    exists_canonical_merging_factor_turns m n hm hn hbound r hr hprev A B₁ B₂ a b hA
      L u R M z T K J hmaxU hmaxZ ha hb hu hz horder (by omega) hzlong hB₁ hB₂
  change A = rankCanonicalForm n (r - 1) (Z₁ * Z₂) at hproduct
  change B₁ = rankCanonicalForm n (r - 1) (W₁ * Z₂) at hfactor₁
  change B₂ = rankCanonicalForm n (r - 1) (Z₁ * W₂) at hfactor₂
  have hphase := conjugated_relator_eq_of_common_long_suffix_in_powers
    m n hm hn hbound r hr hprev b c hb hc z z' x J I hz hz' hx hx' hxlong
  have hphaseInv : (FreeGroup.mk z)⁻¹ * (b ^ n)⁻¹ * FreeGroup.mk z =
      (FreeGroup.mk z')⁻¹ * (c ^ n)⁻¹ * FreeGroup.mk z' := by
    simpa only [mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hphase
  let V := (FreeGroup.mk T)⁻¹ * (FreeGroup.mk z)⁻¹ *
    (b ^ n)⁻¹ * FreeGroup.mk z * FreeGroup.mk T
  have hAg : A = FreeGroup.mk M * FreeGroup.mk z * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r A M z T).mp hmaxZ).2.1
  have hB₁g : B₁ = FreeGroup.mk M' * FreeGroup.mk z' * FreeGroup.mk T := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk
      ((isMaximalRankOccurrence_iff n r B₁ M' z' T).mp hmaxZ').2.1
  have hV : V = (FreeGroup.mk T)⁻¹ * (FreeGroup.mk z')⁻¹ *
      (c ^ n)⁻¹ * FreeGroup.mk z' * FreeGroup.mk T := by
    simpa only [V, mul_assoc] using
      congrArg (fun g : FreeGroup (Fin m) => (FreeGroup.mk T)⁻¹ * g * FreeGroup.mk T) hphaseInv
  have hB₂V : B₂ = rankCanonicalForm n (r - 1) (A * V) := by
    rw [hB₂, hAg]
    congr 1
    simp only [V, mul_assoc, mul_inv_cancel_left]
  have hCV : C = rankCanonicalForm n (r - 1) (B₁ * V) := by
    rw [hC, hB₁g, hV]
    congr 1
    simp only [mul_assoc, mul_inv_cancel_left]
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have hAc : f A = f Z₁ * f Z₂ := by
    rw [hproduct]
    exact (rankCanonicalForm_preserves_coset (hprev (r - 1) le_rfl) _).trans (map_mul f _ _)
  have hB₁c : f B₁ = f W₁ * f Z₂ := by
    rw [hfactor₁]
    exact (rankCanonicalForm_preserves_coset (hprev (r - 1) le_rfl) _).trans (map_mul f _ _)
  have hB₂c : f B₂ = f Z₁ * f W₂ := by
    rw [hfactor₂]
    exact (rankCanonicalForm_preserves_coset (hprev (r - 1) le_rfl) _).trans (map_mul f _ _)
  have hW₂c : f W₂ = f Z₂ * f V := by
    apply mul_left_cancel (a := f Z₁)
    calc
      f Z₁ * f W₂ = f B₂ := hB₂c.symm
      _ = f (A * V) := by
        rw [hB₂V]
        exact rankCanonicalForm_preserves_coset (hprev (r - 1) le_rfl) _
      _ = f Z₁ * (f Z₂ * f V) := by rw [map_mul, hAc, mul_assoc]
  have hcorner : C = rankCanonicalForm n (r - 1) (W₁ * W₂) := by
    rw [hCV]
    apply ((hprev (r - 1) le_rfl).classify _ _).mpr
    change f (B₁ * V) = f (W₁ * W₂)
    simp only [map_mul, hB₁c, hW₂c, mul_assoc]
  have hZ₁ : Z₁ ∈ canonicalWords n (r - 1) := rankCanonicalForm_mem (hprev (r - 1) le_rfl) _
  have hW₂ : W₂ ∈ canonicalWords n (r - 1) := ht₂.mem_canonicalWords (hprev (r - 1) le_rfl)
  rcases hselected : triangles (r - 1) Z₁ W₂ with ⟨p, q, X, d₁, d₂, d₃⟩
  have hreal : TriangleRealizes n (r - 1) Z₁ W₂ p q X d₁ d₂ d₃ := by
    simpa only [hselected] using ((hprev (r - 1) le_rfl).triangle Z₁ hZ₁ W₂ hW₂).1
  by_cases hshort : (v.take (p.toWord.length - L.length)).length < 31 * a.toWord.length
  · right
    rw [hcorner, hfactor₂]
    exact isRankTurnAtLeast_product_of_short_retained_prefix m n hm hn hbound r hr hprev
      Z₁ W₁ W₂ p q X d₁ d₂ d₃ a hZ₁ hW₂ hreal ha L v S N hmaxV hv
      (by omega) hshort hW₁
  · left
    rw [hfactor₂, hcorner]
    exact isRankTurnAtLeast_product_of_retained_prefix m n hm hn hbound r hr hprev
      Z₁ W₁ W₂ p q X d₁ d₂ d₃ a hreal ha L v S N hmaxV hv (by omega) hW₁

/-- Reflection gives the same alternative when the retained arbitrary
occurrence lies to the left. Its actual starting context is retained. -/
theorem merging_factor_diamond_of_retained_left_occurrence (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B₁ B₂ C a b c : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (L u R M z T T' z' x : List (Fin m × Bool)) (K J I : ℕ)
    (hmaxU : IsMaximalRankOccurrence n r A L u R)
    (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten)
    (hz' : z' <+: (List.replicate I c.toWord).flatten)
    (horder : M.length < L.length)
    (hulong : 94 * a.toWord.length ≤ u.length) (hzlong : 31 * b.toWord.length ≤ z.length)
    (hB₁ : B₁ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hB₂ : B₂ = rankCanonicalForm n (r - 1)
      (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk z * FreeGroup.mk T))
    (hmaxZ' : IsMaximalRankOccurrence n r B₁ M z' T')
    (hx : x <+: z) (hx' : x <+: z') (hxlong : 16 * b.toWord.length ≤ x.length)
    (hC : C = rankCanonicalForm n (r - 1)
      (FreeGroup.mk M * (c ^ n)⁻¹ * FreeGroup.mk z' * FreeGroup.mk T')) :
    IsRankTurnAtLeast n r 31 B₂ C ∨ IsRankTurnAtLeast n r ((n : ℚ) - 61) C B₂ := by
  obtain ⟨a', K', ha', ha'len, huInv, hB₁Inv⟩ :=
    exists_inverted_designated_turn m n hm hn hbound r hr hprev B₁ a ha L u R K hu hB₁
  obtain ⟨b', J', hb', hb'len, hzInv, hB₂Inv⟩ :=
    exists_inverted_designated_turn m n hm hn hbound r hr hprev B₂ b hb M z T J hz hB₂
  obtain ⟨c', I', hc', _hc'len, hz'Inv, hCInv⟩ :=
    exists_inverted_designated_turn m n hm hn hbound r hr hprev C c hc M z' T' I hz' hC
  have hend : M.length + z.length < L.length + u.length := by
    by_contra hnot
    have heq := hmaxZ.eq_of_interval_containment A M z T L u R hmaxU
      horder.le (by omega)
    have hstart := congrArg List.length heq.1
    omega
  have hwordU := ((isMaximalRankOccurrence_iff n r A L u R).mp hmaxU).2.1
  have hwordZ := ((isMaximalRankOccurrence_iff n r A M z T).mp hmaxZ).2.1
  have hlen := congrArg List.length (hwordU.symm.trans hwordZ)
  simp only [List.length_append] at hlen
  have hInv := merging_factor_diamond_of_retained_right_occurrence m n hm hn hbound r hr hprev
    A⁻¹ B₁⁻¹ B₂⁻¹ C⁻¹ a' b' c'
    (canonicalWords_inv (hprev (r - 1) le_rfl) A hA)
    (FreeGroup.invRev R) (FreeGroup.invRev u) (FreeGroup.invRev L)
    (FreeGroup.invRev T) (FreeGroup.invRev z) (FreeGroup.invRev M)
    (FreeGroup.invRev T') (FreeGroup.invRev z') (FreeGroup.invRev x) K' J' I'
    (hmaxU.inv m n hm hn hbound r hprev) (hmaxZ.inv m n hm hn hbound r hprev)
    ha' hb' hc' huInv hzInv hz'Inv
    (by simp only [FreeGroup.invRev_length]; omega)
    (by simpa only [FreeGroup.invRev_length, ha'len] using hulong)
    (by simpa only [FreeGroup.invRev_length, hb'len] using hzlong)
    hB₁Inv hB₂Inv (hmaxZ'.inv m n hm hn hbound r hprev)
    (invRev_isPrefix hx) (invRev_isPrefix hx')
    (by simpa only [FreeGroup.invRev_length, hb'len] using hxlong) hCInv
  rcases hInv with hForward | hReverse
  · left
    simpa only [inv_inv] using hForward.inv m n hm hn hbound r hr hprev
  · right
    simpa only [inv_inv] using hReverse.inv m n hm hn hbound r hr hprev

end BurnsideX.Proof
