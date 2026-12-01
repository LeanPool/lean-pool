/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core

/-!
# Powers: Contexts

Part of the phase-one ART formalization. See `Infinitude.md` for obligations
and source correspondence.
-/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Extend a literal primitive-period occurrence inside a canonical word using
IH 11. This is a substantive rank-interface consequence, not a definition law. -/
theorem exists_canonical_with_power (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (_hm : 2 ≤ m) (_hn : Odd n)
    (_hbound : 491 ≤ n) (i : ℕ) (hcore : RankCoreHypotheses m n i triangles) (b : FreeGroup
        (Fin m)) (hb : IsPrimitive b)
    (hcyc : FreeGroup.IsCyclicallyReduced b.toWord)
    (hnot : b ^ n ∉ (⋃ j ≤ i, relators n j))
    (hocc : ∃ A ∈ canonicalWords n i,
      (List.replicate 15 b.toWord).flatten <:+: A.toWord)
    (N : ℕ) (hN : 15 ≤ N) :
    ∃ A ∈ canonicalWords n i,
      (List.replicate N b.toWord).flatten <:+: A.toWord := by
  obtain ⟨A, hA, L, R, hword⟩ := hocc
  have hred : FreeGroup.IsReduced
      (L ++ (List.replicate 15 b.toWord).flatten ++ R) := by
    rw [hword]
    exact FreeGroup.isReduced_toWord
  have hL : FreeGroup.IsReduced L := hred.left_of_append.left_of_append
  have hR : FreeGroup.IsReduced R := hred.right_of_append
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk, hL.reduce_eq]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, hR.reduce_eq]
  have hgroup : FreeGroup.mk L * b ^ 15 * FreeGroup.mk R = A := by
    have hg := congrArg FreeGroup.mk hword
    simpa only [← word_pow_of_cyclicallyReduced b hcyc 15,
      ← FreeGroup.mul_mk, FreeGroup.mk_toWord] using hg
  have hred' : FreeGroup.IsReduced
      ((FreeGroup.mk L).toWord ++ (List.replicate 15 b.toWord).flatten ++
        (FreeGroup.mk R).toWord) := by
    rw [hLword, hRword]
    exact hred
  have hmem : FreeGroup.mk L * b ^ 15 * FreeGroup.mk R ∈ canonicalWords n i := by
    rw [hgroup]
    exact hA
  obtain ⟨hnew, hnewred⟩ := (hcore).extend b hb hnot
    (FreeGroup.mk L) (FreeGroup.mk R) (FreeGroup.mk L) (FreeGroup.mk R)
    hred' hred' hmem hmem N hN
  refine ⟨FreeGroup.mk L * b ^ N * FreeGroup.mk R, hnew, L, R, ?_⟩
  rw [hLword, hRword] at hnewred
  rw [← FreeGroup.mk_toWord (x := b ^ N), word_pow_of_cyclicallyReduced b hcyc N,
    FreeGroup.mul_mk, FreeGroup.mul_mk, FreeGroup.toWord_mk, hnewred.reduce_eq]

/-- One canonical occurrence of sixty primitive periods supplies a fixed right
context equivalent to fifteen periods. IH 12 bounds where the prefix can change.
No separate existence assumption about stronger prefix triangles is introduced. -/
theorem canonical_power_right_context (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (_hm : 2 ≤ m) (_hn : Odd n)
    (_hbound : 491 ≤ n) (r : ℕ) (hcore : RankCoreHypotheses m n r triangles) (a : FreeGroup
        (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (L R : List (Fin m × Bool))
    (hAword : A.toWord = L ++ (List.replicate 60 a.toWord).flatten ++ R) :
    ∃ X : FreeGroup (Fin m),
      FreeGroup.mk L * a ^ 15 * X ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (L ++ (List.replicate 15 a.toWord).flatten ++ X.toWord) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) X =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ 15) ∧
      ∃ D : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
        IsPowerFreeModulo n r 15 D ∧ v <+: (List.replicate 15 a.toWord).flatten ∧
          X.toWord = v ++ D.toWord := by
  let P := FreeGroup.mk (L ++ (List.replicate 30 a.toWord).flatten)
  have hrawpref : L ++ (List.replicate 30 a.toWord).flatten <+: A.toWord := by
    rw [hAword]
    have hprefix : L ++ (List.replicate 30 a.toWord).flatten <+:
        L ++ (List.replicate 60 a.toWord).flatten := by
      obtain ⟨T, hT⟩ := flatten_replicate_prefix a.toWord (show 30 ≤ 60 by omega)
      exact ⟨T, by rw [List.append_assoc, hT]⟩
    exact hprefix.trans (List.prefix_append _ R)
  have hredP : FreeGroup.IsReduced (L ++ (List.replicate 30 a.toWord).flatten) :=
    FreeGroup.isReduced_toWord.infix hrawpref.isInfix
  have hPword : P.toWord = L ++ (List.replicate 30 a.toWord).flatten := by
    rw [FreeGroup.toWord_mk, hredP.reduce_eq]
  have hPpref : P.toWord <+: A.toWord := by rw [hPword]; exact hrawpref
  obtain ⟨Xword, hXword⟩ := periodic_prefix_retained (hcore)
    A hA P a hPpref ha hnot L hPword
  have hXred : FreeGroup.IsReduced Xword := by
    have hred : FreeGroup.IsReduced
        ((L ++ (List.replicate 15 a.toWord).flatten) ++ Xword) := by
      rw [hXword]
      exact FreeGroup.isReduced_toWord
    exact hred.right_of_append
  let X := FreeGroup.mk Xword
  have hX : X.toWord = Xword := by rw [FreeGroup.toWord_mk, hXred.reduce_eq]
  have hcan : rankCanonicalForm n r P = FreeGroup.mk L * a ^ 15 * X := by
    have hg := congrArg FreeGroup.mk hXword
    simpa only [← word_pow_of_cyclicallyReduced a hcyc 15,
      ← FreeGroup.mul_mk, FreeGroup.mk_toWord] using hg.symm
  have hPgroup : P = FreeGroup.mk L * a ^ 30 := by
    rw [← FreeGroup.mk_toWord (x := a ^ 30), word_pow_of_cyclicallyReduced a hcyc 30,
      FreeGroup.mul_mk]
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · rw [← hcan]
    exact rankCanonicalForm_mem (hcore) P
  · rw [hX, hXword]
    exact FreeGroup.isReduced_toWord
  · have hcoset := rankCanonicalForm_preserves_coset (hcore) P
    rw [hcan, hPgroup, map_mul, map_mul, map_mul] at hcoset
    have h30 : a ^ 30 = a ^ 15 * a ^ 15 := pow_add a 15 15
    rw [h30, map_mul, mul_assoc] at hcoset
    exact mul_left_cancel (mul_left_cancel hcoset)
  · obtain ⟨p, d₁, d₃, htri, hleft, hcanword⟩ :=
      (hcore).prefix_triangle A hA P hPpref
    have hno : ¬(List.replicate 15 a.toWord).flatten <:+: d₁.toWord :=
      (isPowerFreeModulo_iff n r 15 d₁).mp htri.free.1 a ha hnot
    have hsplit : P.toWord = (L ++ (List.replicate 15 a.toWord).flatten) ++
        (List.replicate 15 a.toWord).flatten := by
      rw [hPword, List.append_assoc, ← List.flatten_append, ← List.replicate_add]
    have hprefix : L ++ (List.replicate 15 a.toWord).flatten <+: p.toWord :=
      isPrefix_of_suffix_avoids _ _ _ _ (hsplit.symm.trans hleft) hno
    obtain ⟨v, hv⟩ := hprefix
    have hvpre : v <+: (List.replicate 15 a.toWord).flatten := by
      have hpP : p.toWord <+: P.toWord := ⟨d₁.toWord, hleft.symm⟩
      rw [hsplit, ← hv, List.prefix_append_right_inj] at hpP
      exact hpP
    refine ⟨d₃, v, htri.free.2.2, hvpre, ?_⟩
    rw [hX]
    apply List.append_cancel_left (as := L ++ (List.replicate 15 a.toWord).flatten)
    calc
      _ = (rankCanonicalForm n r P).toWord := hXword
      _ = p.toWord ++ d₃.toWord := hcanword
      _ = _ := by rw [← hv, List.append_assoc]

/-- The matching left context follows from the right context by inversion. -/
theorem canonical_power_left_context (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
        (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (A : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (L R : List (Fin m × Bool))
    (hAword : A.toWord = L ++ (List.replicate 60 a.toWord).flatten ++ R) :
    ∃ Y : FreeGroup (Fin m),
      Y * a ^ 15 * FreeGroup.mk R ∈ canonicalWords n r ∧
      FreeGroup.IsReduced (Y.toWord ++ (List.replicate 15 a.toWord).flatten ++ R) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) Y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ 15) ∧
      ∃ D : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
        IsPowerFreeModulo n r 15 D ∧ v <:+ (List.replicate 15 a.toWord).flatten ∧
          Y.toWord = D.toWord ++ v := by
  have hAinv : A⁻¹.toWord = FreeGroup.invRev R ++
      (List.replicate 60 a⁻¹.toWord).flatten ++ FreeGroup.invRev L := by
    simp only [FreeGroup.toWord_inv, hAword, FreeGroup.invRev_append,
      invRev_flatten_replicate, List.append_assoc]
  obtain ⟨X, hmem, hred, heq, hend⟩ := canonical_power_right_context m n hm hn hbound r
      (hcore r le_rfl)
    a⁻¹ ha.inv (cyclicallyReduced_inv a hcyc)
    (inv_pow_not_mem_rankRelators_upto (hcore) a hnot)
    A⁻¹ (canonicalWords_inv ((hcore r le_rfl)) A hA)
    (FreeGroup.invRev R) (FreeGroup.invRev L) hAinv
  refine ⟨X⁻¹, ?_, ?_, ?_, ?_⟩
  · rw [← FreeGroup.inv_mk] at hmem
    have hinv := canonicalWords_inv ((hcore r le_rfl)) _ hmem
    simpa only [mul_inv_rev, inv_pow, inv_inv, mul_assoc] using hinv
  · have hredInv : FreeGroup.IsReduced (FreeGroup.invRev
        (FreeGroup.invRev R ++ (List.replicate 15 a⁻¹.toWord).flatten ++ X.toWord)) := by
      apply FreeGroup.isReduced_iff_reduce_eq.mpr
      rw [FreeGroup.reduce_invRev, hred.reduce_eq]
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append, invRev_flatten_replicate,
      FreeGroup.invRev_invRev, List.append_assoc] using hredInv
  · rw [map_inv, heq, ← map_inv, inv_pow, inv_inv]
  · obtain ⟨D, v, hD, hv, hXend⟩ := hend
    refine ⟨D⁻¹, FreeGroup.invRev v,
      hD.inv_upto (hcore), ?_, ?_⟩
    · simpa only [invRev_flatten_replicate, FreeGroup.toWord_inv,
        FreeGroup.invRev_invRev] using invRev_isPrefix hv
    · rw [FreeGroup.toWord_inv, hXend, FreeGroup.invRev_append, FreeGroup.toWord_inv]

/-- The primitive-period case of `canc_properties` (5): canonical powers have
fixed end contexts and retain the middle after removing thirty periods. -/
theorem canonical_power_shape_with_boundaries (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
        (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∃ Y X : FreeGroup (Fin m),
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) Y =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ 15) ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) X =
        QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ 15) ∧
      (∃ D : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
        IsPowerFreeModulo n r 15 D ∧ v <:+ (List.replicate 15 a.toWord).flatten ∧
          Y.toWord = D.toWord ++ v) ∧
      (∃ D : FreeGroup (Fin m), ∃ v : List (Fin m × Bool),
        IsPowerFreeModulo n r 15 D ∧ v <+: (List.replicate 15 a.toWord).flatten ∧
          X.toWord = v ++ D.toWord) ∧
      ∀ M, 60 ≤ M →
      (rankCanonicalForm n r (a ^ M)).toWord =
        Y.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ X.toWord := by
  obtain ⟨A, hA, L, R, hword⟩ := exists_canonical_with_power m n hm hn hbound r (hcore r le_rfl) a
      ha
    hcyc hnot hocc 60 (by omega)
  obtain ⟨X, hXmem, hXred, hXeq, hXend⟩ := canonical_power_right_context m n hm hn hbound r
      (hcore r le_rfl) a ha
    hcyc hnot A hA L R hword.symm
  obtain ⟨Y, hYmem, hYred, hYeq, hYend⟩ := canonical_power_left_context m n hm hn hbound r hcore a
      ha
    hcyc hnot A hA L R hword.symm
  have hraw : FreeGroup.IsReduced (L ++ (List.replicate 60 a.toWord).flatten ++ R) := by
    rw [hword]
    exact FreeGroup.isReduced_toWord
  have hLword : (FreeGroup.mk L).toWord = L := by
    rw [FreeGroup.toWord_mk,
      FreeGroup.IsReduced.reduce_eq hraw.left_of_append.left_of_append]
  have hRword : (FreeGroup.mk R).toWord = R := by
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hraw.right_of_append]
  have hXred' : FreeGroup.IsReduced
      ((FreeGroup.mk L).toWord ++ (List.replicate 15 a.toWord).flatten ++ X.toWord) := by
    rw [hLword]
    exact hXred
  have hYred' : FreeGroup.IsReduced
      (Y.toWord ++ (List.replicate 15 a.toWord).flatten ++ (FreeGroup.mk R).toWord) := by
    rw [hRword]
    exact hYred
  refine ⟨Y, X, hYeq, hXeq, hYend, hXend, ?_⟩
  intro M hM
  obtain ⟨hmem, hred⟩ := ((hcore r le_rfl)).extend a ha hnot
    Y (FreeGroup.mk R) (FreeGroup.mk L) X hYred' hXred' hYmem hXmem (M - 30) (by omega)
  have hquot :
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i))
        (Y * a ^ (M - 30) * X) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators n i)) (a ^ M) := by
    rw [map_mul, map_mul, hYeq, hXeq, ← map_mul, ← map_mul, ← pow_add, ← pow_add]
    rw [show 15 + (M - 30) + 15 = M by omega]
  have hcan : rankCanonicalForm n r (a ^ M) = Y * a ^ (M - 30) * X := by
    have hc := (((hcore r le_rfl)).classify _ _).mpr hquot.symm
    exact hc.trans (((hcore r le_rfl)).fixed _ hmem)
  rw [hcan, FreeGroup.toWord_mul, FreeGroup.toWord_mul,
    word_pow_of_cyclicallyReduced a hcyc (M - 30),
    FreeGroup.IsReduced.reduce_eq hred.left_of_append,
    hred.reduce_eq]

/-- The fixed-end canonical-power statement, forgetting the finer description
of each boundary as a short periodic fragment and a power-free triangle side. -/
theorem canonical_power_shape (m n : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)} (hm : 2 ≤ m) (hn : Odd n)
    (hbound : 491 ≤ n) (r : ℕ) (hcore : ∀ j, j ≤ r → RankCoreHypotheses m n j triangles)
        (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcyc : FreeGroup.IsCyclicallyReduced a.toWord)
    (hnot : a ^ n ∉ (⋃ i ≤ r, relators n i))
    (hocc : ∃ A ∈ canonicalWords n r,
      (List.replicate 15 a.toWord).flatten <:+: A.toWord) :
    ∃ Y X : FreeGroup (Fin m), ∀ M, 60 ≤ M →
      (rankCanonicalForm n r (a ^ M)).toWord =
        Y.toWord ++ (List.replicate (M - 30) a.toWord).flatten ++ X.toWord := by
  obtain ⟨Y, X, _, _, _, _, hshape⟩ :=
    canonical_power_shape_with_boundaries m n hm hn hbound r hcore a ha hcyc hnot hocc
  exact ⟨Y, X, hshape⟩

end BurnsideX.Proof
