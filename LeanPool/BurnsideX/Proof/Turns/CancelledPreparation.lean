/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SuffixDecomposition
public import LeanPool.BurnsideX.ART.Word.SuffixRemainder
public import LeanPool.BurnsideX.Proof.Rank.SuffixMarkerExtension
public import LeanPool.BurnsideX.Proof.Turns.ProductPreparationInverse
public import LeanPool.BurnsideX.Proof.Turns.CancelledProductNormalization

/-!
# Preparing the large negative occurrence after product cancellation

The original maximal occurrence is the shorter input of product preparation.
Only its cancelled suffix is padded, inside the actual inverse right factor.
Both inputs use the same period at the old right endpoint.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Cancellation leaving fewer than forty-six periods of an old occurrence
creates a literal negative tail longer than n−61 periods after normalization.
The padding is constructed in a canonical word; no auxiliary maximality or
existence hypothesis is imposed on the cancelled suffix. -/
theorem exists_cancelled_product_preparation (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B C a : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (hC : C ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (L u X s c R : List (Fin m × Bool))
    (hmax : IsMaximalRankOccurrence n r A L u X)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (husc : u = s ++ c) (hCword : C.toWord = FreeGroup.invRev X ++ FreeGroup.invRev c ++ R)
    (hlong : 61 * a.toWord.length ≤ u.length)
    (hshort : s.length < 46 * a.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk X)) :
    ∃ p d₁ d₂ d₃ : FreeGroup (Fin m), ∃ w' : List (Fin m × Bool),
      IsCanonicalTriangle n (r - 1) d₁ d₂ d₃ ∧
      L = p.toWord ++ d₁.toWord ∧
      (rankCanonicalForm n (r - 1) (B * C)).toWord = p.toWord ++ d₃.toWord ++ w' ++ R ∧
      ((a ^ n)⁻¹ * FreeGroup.mk s).toWord = d₂.toWord ++ w' ∧
      (n - 61) * a.toWord.length < w'.length := by
  obtain ⟨b, k, t, hb, hblen, ht, _, hudecomp, hphase⟩ :=
    exists_rank_period_suffix_decomposition m n hm hn hbound r hr hprev a ha u K hu
  have hbprop := root_properties_of_pow_mem_relators n r (by omega) hr b hb
  have hbne : b.toWord ≠ [] := fun h => hbprop.1.ne_one (FreeGroup.toWord_eq_nil_iff.mp h)
  have hulen := congrArg List.length husc
  simp only [List.length_append] at hulen
  have hclong : 15 * b.toWord.length ≤ c.length := by rw [hblen]; omega
  have husuffix : u <:+ (List.replicate (k + 1) b.toWord).flatten := by
    obtain ⟨P, hP⟩ := ht
    refine ⟨P, ?_⟩
    rw [hudecomp, List.replicate_succ, List.flatten_cons, ← List.append_assoc, hP]
  have hcsuffix : c <:+ (List.replicate (k + 1) b.toWord).flatten :=
    (show c <:+ u from ⟨s, husc.symm⟩).trans husuffix
  obtain ⟨j, t_c, ht_c, _, hcdecomp⟩ :=
    PowerRemainder.exists_of_suffix_power b.toWord c hbne (k + 1) hcsuffix
  have hCinvword : C⁻¹.toWord = FreeGroup.invRev R ++ c ++ X := by
    simp only [FreeGroup.toWord_inv, hCword, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev, List.append_assoc]
  obtain ⟨D, hD, hDword⟩ := exists_canonical_suffix_period_extension
    (hprev (r - 1) le_rfl) b C⁻¹ hbprop.1
      (relator_not_mem_earlier_of_definition n r (by omega) hr (b ^ n) hb)
      (FreeGroup.invRev R) c X (canonicalWords_inv (hprev (r - 1) le_rfl) C hC)
        hCinvword (k + 1) hcsuffix hclong n
  let c_n := c ++ (List.replicate n b.toWord).flatten
  have hcpword : t_c ++ (List.replicate (j + n) b.toWord).flatten = c_n := by
    simp only [c_n, hcdecomp, List.replicate_add, List.flatten_append, List.append_assoc]
  have hLred := hmax.reduced_parts.1
  have hRred : FreeGroup.IsReduced R := by
    have hCred : FreeGroup.IsReduced C.toWord := FreeGroup.isReduced_toWord
    exact hCred.infix ⟨FreeGroup.invRev X ++ FreeGroup.invRev c, [],
      by simpa only [List.append_nil] using hCword.symm⟩
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, hLred.reduce_eq]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, hRred.reduce_eq]
  have hrightprefix : ∃ E ∈ canonicalWords n (r - 1),
      ((FreeGroup.mk R)⁻¹).toWord ++ t_c ++
        (List.replicate (j + n) b.toWord).flatten <+: E.toWord := by
    refine ⟨D, hD, X, ?_⟩
    simpa only [FreeGroup.toWord_inv, hRword, hcpword, c_n, List.append_assoc] using hDword.symm
  have hmax' : IsMaximalRankOccurrence n r A (FreeGroup.mk L).toWord
      (t ++ (List.replicate k b.toWord).flatten) X := by
    simpa only [hLword, ← hudecomp] using hmax
  have hprepLong : 30 * b.toWord.length ≤
      (t ++ (List.replicate k b.toWord).flatten).length := by
    rw [← hudecomp, hblen]
    omega
  have hprepGap : (t ++ (List.replicate k b.toWord).flatten).length +
      15 * b.toWord.length ≤ (t_c ++ (List.replicate (j + n) b.toWord).flatten).length := by
    rw [← hudecomp, hcpword]
    simp only [c_n, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id, hblen]
    have hmul := Nat.mul_le_mul_right a.toWord.length (show 61 ≤ n by omega)
    omega
  obtain ⟨p, q, d₁, d₂, d₃, w₀, htri, hL, hq, hwhole, hprod, _, hretained⟩ :=
    exists_periodic_product_preparation_inverse m n hm hn hbound r hr hprev
      b (FreeGroup.mk L) (FreeGroup.mk R) A t t_c X hb ht ht_c k (j + n)
        hrightprefix hA hmax' hprepLong hprepGap
  let w' := FreeGroup.invRev w₀
  have hUg : FreeGroup.mk u = FreeGroup.mk t * b ^ k := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hudecomp
  have hrightBlock : FreeGroup.mk t_c * b ^ (j + n) = FreeGroup.mk c * b ^ n := by
    simpa only [c_n, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hcpword
  have hcng : FreeGroup.mk c_n = FreeGroup.mk c * b ^ n := by
    simp only [c_n, ← FreeGroup.mul_mk, ← FreeGroup.pow_mk, FreeGroup.mk_toWord]
  have hmove : FreeGroup.mk u * (b ^ n)⁻¹ = (a ^ n)⁻¹ * FreeGroup.mk u := by
    rw [← hphase n, mul_inv_rev, mul_inv_rev, inv_inv]
    simp only [mul_inv_cancel_left]
  have husg : FreeGroup.mk u = FreeGroup.mk s * FreeGroup.mk c := by
    simpa only [← FreeGroup.mul_mk] using congrArg FreeGroup.mk husc
  have hWg : (a ^ n)⁻¹ * FreeGroup.mk s = FreeGroup.mk u * (FreeGroup.mk c_n)⁻¹ := by
    rw [hcng, mul_inv_rev, ← mul_assoc, hmove, husg]
    simp only [mul_assoc, mul_inv_cancel, mul_one]
  have hleftg : FreeGroup.mk L * FreeGroup.mk t * b ^ k = FreeGroup.mk L * FreeGroup.mk u := by
    rw [mul_assoc, ← hUg]
  have hrightg : (FreeGroup.mk R)⁻¹ * FreeGroup.mk t_c * b ^ (j + n) =
      (FreeGroup.mk R)⁻¹ * (FreeGroup.mk c * b ^ n) := by
    rw [mul_assoc, hrightBlock]
  have hprodg : (FreeGroup.mk L * FreeGroup.mk t * b ^ k) *
      ((FreeGroup.mk R)⁻¹ * FreeGroup.mk t_c * b ^ (j + n))⁻¹ =
        FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk s * FreeGroup.mk R := by
    rw [hleftg, hrightg, ← hcng]
    calc
      _ = FreeGroup.mk L * (FreeGroup.mk u * (FreeGroup.mk c_n)⁻¹) * FreeGroup.mk R := by
        simp only [mul_inv_rev, inv_inv, mul_assoc]
      _ = _ := by rw [← hWg]; simp only [mul_assoc]
  have hCg : C = (FreeGroup.mk X)⁻¹ * (FreeGroup.mk c)⁻¹ * FreeGroup.mk R := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hCword
  have hnormal := canonicalForm_mul_of_cancelled_suffix (hprev (r - 1) le_rfl)
    B C (FreeGroup.mk L) ((a ^ n)⁻¹) (FreeGroup.mk u) (FreeGroup.mk X)
      (FreeGroup.mk c) (FreeGroup.mk R) (FreeGroup.mk s) hB hCg husg
  have houtput : (rankCanonicalForm n (r - 1) (B * C)).toWord =
      p.toWord ++ d₃.toWord ++ w' ++ R := by
    rw [hprodg] at hprod
    simpa only [← hnormal, hq, hRword, w', List.append_assoc] using hprod
  have hwhole' : FreeGroup.invRev u ++ d₂.toWord ++ w' = FreeGroup.invRev c_n := by
    apply List.append_cancel_right (bs := R)
    simpa only [← hudecomp, hcpword, hq, hRword, w', List.append_assoc] using hwhole
  have hcnred : FreeGroup.IsReduced c_n := by
    have hDred : FreeGroup.IsReduced D.toWord := FreeGroup.isReduced_toWord
    exact hDred.infix ⟨FreeGroup.invRev R, X, by simpa only [c_n] using hDword.symm⟩
  have hinvred : FreeGroup.IsReduced (FreeGroup.invRev c_n) := by
    apply FreeGroup.isReduced_iff_reduce_eq.mpr
    rw [FreeGroup.reduce_invRev, hcnred.reduce_eq]
  have hremred : FreeGroup.IsReduced (d₂.toWord ++ w') := by
    apply hinvred.infix
    exact ⟨FreeGroup.invRev u, [], by
      simpa only [List.append_nil, List.append_assoc] using hwhole'⟩
  have hwholeG : (FreeGroup.mk u)⁻¹ * d₂ * FreeGroup.mk w' = (FreeGroup.mk c_n)⁻¹ := by
    simpa only [← FreeGroup.mul_mk, ← FreeGroup.inv_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk hwhole'
  have hrecover : (a ^ n)⁻¹ * FreeGroup.mk s = d₂ * FreeGroup.mk w' := by
    rw [hWg, ← hwholeG]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hWmk : (a ^ n)⁻¹ * FreeGroup.mk s = FreeGroup.mk (d₂.toWord ++ w') := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using hrecover
  have hWword : ((a ^ n)⁻¹ * FreeGroup.mk s).toWord = d₂.toWord ++ w' := by
    rw [hWmk, FreeGroup.toWord_mk, hremred.reduce_eq]
  have htailLength : (n - 61) * a.toWord.length < w'.length := by
    rw [← hudecomp, hcpword] at hretained
    simp only [c_n, List.length_append, List.length_flatten, List.map_replicate,
      List.sum_replicate, nsmul_eq_mul, Nat.cast_id, hblen] at hretained
    have hsplit : n * a.toWord.length = (n - 61) * a.toWord.length + 61 * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 61 ≤ n by omega)]
    simp only [w', FreeGroup.invRev_length]
    omega
  exact ⟨p, d₁, d₂, d₃, w', htri, by simpa only [hLword] using hL,
    houtput, hWword, htailLength⟩

end BurnsideX.Proof
