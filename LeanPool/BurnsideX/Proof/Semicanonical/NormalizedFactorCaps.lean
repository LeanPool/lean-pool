/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.Core
public import LeanPool.BurnsideX.Proof.Rank.TriangleFolds
public import LeanPool.BurnsideX.ART.Word.PartialCancellation

/-! # Two free caps from an ending prefix correction lying inside a factor -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Normalize the ending prefix, then its corrected suffix. If the incoming
ending cap fits inside b, the second prefix law supplies one free cap and
the remaining first output cap supplies the other. The retained middle is
a literal factor of the ORIGINAL b, including the empty-middle case. -/
theorem exists_normalized_factor_caps_of_short_ending_cut {m : ℕ} (n r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (a b p e₁ e₃ : FreeGroup (Fin m)) (X : List (Fin m × Bool))
    (ha : a.toWord = X ++ b.toWord)
    (htri : IsCanonicalTriangle n r e₁ 1 e₃)
    (hin : a.toWord = p.toWord ++ e₁.toWord)
    (hout : (rankCanonicalForm n r a).toWord = p.toWord ++ e₃.toWord)
    (hsize : e₁.toWord.length ≤ b.toWord.length) :
    ∃ D P E : FreeGroup (Fin m),
      (rankCanonicalForm n r b).toWord = D.toWord ++ P.toWord ++ E.toWord ∧
      P.toWord <:+: b.toWord ∧ IsPowerFreeModulo n r 15 D ∧ IsPowerFreeModulo n r 15 E := by
  have hcore := hprev r le_rfl
  have he₁a : e₁.toWord <:+ a.toWord := ⟨p.toWord, hin.symm⟩
  have hba : b.toWord <:+ a.toWord := ⟨X, ha.symm⟩
  obtain ⟨t, ht⟩ := List.suffix_of_suffix_length_le he₁a hba hsize
  have hp : p.toWord = X ++ t := by
    apply List.append_cancel_right (bs := e₁.toWord)
    simpa only [← ht, List.append_assoc] using hin.symm.trans ha
  have hnormA : (rankCanonicalForm n r a).toWord = X ++ (t ++ e₃.toWord) := by
    rw [hout, hp, List.append_assoc]
  have hred : FreeGroup.IsReduced (t ++ e₃.toWord) := by
    have h : FreeGroup.IsReduced (X ++ (t ++ e₃.toWord)) := by
      rw [← hnormA]
      exact FreeGroup.isReduced_toWord
    exact h.right_of_append
  let b' := FreeGroup.mk (t ++ e₃.toWord)
  have hb'word : b'.toWord = t ++ e₃.toWord := by
    dsimp only [b']
    rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hred]
  have hbsuffix : b'.toWord <:+ (rankCanonicalForm n r a).toWord :=
    ⟨X, by rw [hb'word]; exact hnormA.symm⟩
  have hbinverse : b'⁻¹.toWord <+: (rankCanonicalForm n r a)⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv] using invRev_isSuffix hbsuffix
  have hcanA := canonicalWords_inv hcore (rankCanonicalForm n r a)
    (rankCanonicalForm_mem hcore a)
  obtain ⟨q, d₁, d₃, htri', hbInv, hnormInv⟩ :=
    hcore.prefix_triangle _ hcanA b'⁻¹ hbinverse
  have hnormB' : (rankCanonicalForm n r b').toWord = d₃⁻¹.toWord ++ q⁻¹.toWord := by
    simpa only [hcore.inv b', FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hnormInv
  have hb'cuts : b'.toWord = d₁⁻¹.toWord ++ q⁻¹.toWord := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
      FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hbInv
  have hqsuffix : q⁻¹.toWord <:+ b'.toWord := ⟨d₁⁻¹.toWord, hb'cuts.symm⟩
  have he₃suffix : e₃.toWord <:+ b'.toWord := ⟨t, hb'word.symm⟩
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
  have hequal : f e₁ = f e₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv, mul_one] using
      ((isCanonicalTriangle_iff n r e₁ 1 e₃).mp htri).2.2.2
  have hbgroup : b = FreeGroup.mk t * e₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using
      congrArg FreeGroup.mk ht.symm
  have hb'group : b' = FreeGroup.mk t * e₃ := by
    dsimp only [b']
    rw [← FreeGroup.mul_mk, FreeGroup.mk_toWord]
  have hcoset : f b = f b' := by
    rw [hbgroup, hb'group, map_mul, map_mul, hequal]
  have hnormEq := (hcore.classify b b').mpr hcoset
  have hDfree : IsPowerFreeModulo n r 15 d₃⁻¹ := htri'.free.2.2.inv_upto hprev
  by_cases hqsize : q⁻¹.toWord.length ≤ e₃.toWord.length
  · have hqsmall := List.suffix_of_suffix_length_le hqsuffix he₃suffix hqsize
    refine ⟨d₃⁻¹, 1, q⁻¹, ?_, ?_, hDfree, htri.free.2.2.of_infix hqsmall.isInfix⟩
    · rw [hnormEq, hnormB']
      simp only [FreeGroup.toWord_one, List.append_nil]
    · rw [FreeGroup.toWord_one]
      exact List.nil_infix
  · have hesize : e₃.toWord.length ≤ q⁻¹.toWord.length := by omega
    obtain ⟨v, hv⟩ := List.suffix_of_suffix_length_le he₃suffix hqsuffix hesize
    obtain ⟨z, hz⟩ := hqsuffix
    have hzv : z ++ v = t := by
      apply List.append_cancel_right (bs := e₃.toWord)
      simpa only [← hv, hb'word, List.append_assoc] using hz
    let P := FreeGroup.mk v
    have hvred : FreeGroup.IsReduced (v ++ e₃.toWord) := by
      rw [hv]
      exact FreeGroup.isReduced_toWord
    have hPword : P.toWord = v := by
      dsimp only [P]
      rw [FreeGroup.toWord_mk, FreeGroup.IsReduced.reduce_eq hvred.left_of_append]
    have hvb : v <:+: b.toWord :=
      (show v <:+ t from ⟨z, hzv⟩).isInfix.trans
        (show t <+: b.toWord from ⟨e₁.toWord, ht⟩).isInfix
    refine ⟨d₃⁻¹, P, e₃, ?_, ?_, hDfree, htri.free.2.2⟩
    · rw [hnormEq, hnormB', hPword, ← hv]
      simp only [List.append_assoc]
    · simpa only [hPword] using hvb

private theorem selected_contexts_inside_partial_residuals {m n r : ℕ}
    {A B p q Z d₁ d₂ d₃ : FreeGroup (Fin m)}
    (hreal : TriangleRealizes n r A B p q Z d₁ d₂ d₃)
    (L R W : List (Fin m × Bool))
    (hA : A.toWord = L ++ W)
    (hB : B.toWord = FreeGroup.invRev W ++ R) :
    p.toWord <+: L ∧ q.toWord <:+ R := by
  obtain ⟨_, hleft, hright, hred, _⟩ :=
    (triangleRealizes_iff n r A B p q Z d₁ d₂ d₃).mp hreal
  have hWZ := matching_suffix_isSuffix_full_cancellation A B
    (p.toWord ++ d₁.toWord) (d₂.toWord ++ q.toWord) Z.toWord W
    hleft
    (by simpa only [FreeGroup.toWord_inv, List.append_assoc] using hright)
    (by simpa only [List.append_assoc] using hred)
    ⟨L, hA.symm⟩ ⟨R, hB.symm⟩
  have hlenW := hWZ.length_le
  have hlenA := congrArg List.length hA
  have hlenB := congrArg List.length hB
  have hlenL := congrArg List.length hleft
  have hlenR := congrArg List.length hright
  simp only [List.length_append, FreeGroup.toWord_inv,
    FreeGroup.invRev_length] at hlenA hlenB hlenL hlenR
  constructor
  · apply List.prefix_of_prefix_length_le
      (show p.toWord <+: A.toWord from ⟨d₁.toWord ++ Z.toWord, by
        simpa only [List.append_assoc] using hleft.symm⟩)
      (show L <+: A.toWord from ⟨W, hA.symm⟩)
    omega
  · apply List.suffix_of_suffix_length_le
      (show q.toWord <:+ B.toWord from ⟨Z⁻¹.toWord ++ d₂.toWord, hright.symm⟩)
      (show R <:+ B.toWord from ⟨FreeGroup.invRev W, hB.symm⟩)
    omega

private theorem exists_four_free_pieces_of_one_two_free_residuals
    {m : ℕ} (n r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A B D E F : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (W : List (Fin m × Bool))
    (hleft : A.toWord = D.toWord ++ W)
    (hright : B.toWord = FreeGroup.invRev W ++ E.toWord ++ F.toWord)
    (hD : IsPowerFreeModulo n r 15 D)
    (hE : IsPowerFreeModulo n r 15 E)
    (hF : IsPowerFreeModulo n r 15 F) :
    ∃ D₀ D₁ D₂ D₃ : FreeGroup (Fin m),
      (rankCanonicalForm n r (A * B)).toWord =
        D₀.toWord ++ D₁.toWord ++ D₂.toWord ++ D₃.toWord ∧
      IsPowerFreeModulo n r 15 D₀ ∧ IsPowerFreeModulo n r 15 D₁ ∧
      IsPowerFreeModulo n r 15 D₂ ∧ IsPowerFreeModulo n r 15 D₃ := by
  have hreal := ((hprev r le_rfl).triangle A hA B hB).1
  generalize htuple : triangles r A B = t at hreal
  obtain ⟨p, q, Z, d₁, d₂, d₃⟩ := t
  obtain ⟨htri, _, _, _, hout⟩ :=
    (triangleRealizes_iff n r A B p q Z d₁ d₂ d₃).mp hreal
  obtain ⟨hpD, hqEF⟩ := selected_contexts_inside_partial_residuals hreal
    D.toWord (E.toWord ++ F.toWord) W hleft
    (by simpa only [List.append_assoc] using hright)
  change p.toWord <+: D.toWord at hpD
  change q.toWord <:+ E.toWord ++ F.toWord at hqEF
  have hpFree := hD.of_infix hpD.isInfix
  have hFsuffix : F.toWord <:+ E.toWord ++ F.toWord := List.suffix_append _ _
  by_cases hshort : q.toWord.length ≤ F.toWord.length
  · have hqF := List.suffix_of_suffix_length_le hqEF hFsuffix hshort
    exact ⟨p, d₃, 1, q,
      by simpa only [FreeGroup.toWord_one, List.append_nil] using hout,
      hpFree, htri.free.2.2, isPowerFreeModulo_one n r 15 (by omega),
      hF.of_infix hqF.isInfix⟩
  · obtain ⟨V, hV⟩ := List.suffix_of_suffix_length_le hFsuffix hqEF (by omega)
    obtain ⟨Z', hZ'⟩ := hqEF
    have hEV : E.toWord = Z' ++ V := by
      apply List.append_cancel_right (bs := F.toWord)
      simpa only [← hV, List.append_assoc] using hZ'.symm
    have hVsub : V <:+: E.toWord :=
      (show V <:+ E.toWord from ⟨Z', hEV.symm⟩).isInfix
    have hVred := FreeGroup.isReduced_toWord.infix hVsub
    have hVword : (FreeGroup.mk V).toWord = V := by
      rw [FreeGroup.toWord_mk, hVred.reduce_eq]
    exact ⟨p, d₃, FreeGroup.mk V, F,
      by rw [hout, hVword, ← hV]; simp only [List.append_assoc],
      hpFree, htri.free.2.2,
      hE.of_infix (by rw [hVword]; exact hVsub), hF⟩

private theorem exists_four_free_pieces_of_two_one_free_residuals
    {m : ℕ} (n r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A B D E F : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r) (hB : B ∈ canonicalWords n r)
    (W : List (Fin m × Bool))
    (hleft : A.toWord = D.toWord ++ E.toWord ++ W)
    (hright : B.toWord = FreeGroup.invRev W ++ F.toWord)
    (hD : IsPowerFreeModulo n r 15 D)
    (hE : IsPowerFreeModulo n r 15 E)
    (hF : IsPowerFreeModulo n r 15 F) :
    ∃ D₀ D₁ D₂ D₃ : FreeGroup (Fin m),
      (rankCanonicalForm n r (A * B)).toWord =
        D₀.toWord ++ D₁.toWord ++ D₂.toWord ++ D₃.toWord ∧
      IsPowerFreeModulo n r 15 D₀ ∧ IsPowerFreeModulo n r 15 D₁ ∧
      IsPowerFreeModulo n r 15 D₂ ∧ IsPowerFreeModulo n r 15 D₃ := by
  obtain ⟨D₀, D₁, D₂, D₃, hword, h₀, h₁, h₂, h₃⟩ :=
    exists_four_free_pieces_of_one_two_free_residuals n r hprev
      B⁻¹ A⁻¹ F⁻¹ E⁻¹ D⁻¹
      (canonicalWords_inv (hprev r le_rfl) B hB)
      (canonicalWords_inv (hprev r le_rfl) A hA) W
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
        FreeGroup.invRev_invRev] using congrArg FreeGroup.invRev hright)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_append,
        FreeGroup.invRev_invRev, List.append_assoc] using congrArg FreeGroup.invRev hleft)
      (hF.inv_upto hprev) (hE.inv_upto hprev) (hD.inv_upto hprev)
  refine ⟨D₃⁻¹, D₂⁻¹, D₁⁻¹, D₀⁻¹, ?_, h₃.inv_upto hprev,
    h₂.inv_upto hprev, h₁.inv_upto hprev, h₀.inv_upto hprev⟩
  simpa only [← mul_inv_rev A B, (hprev r le_rfl).inv,
    FreeGroup.toWord_inv, FreeGroup.invRev_append, FreeGroup.invRev_invRev,
    List.append_assoc] using congrArg FreeGroup.invRev hword
/-- If the actual ending prefix correction covers the factor, its old
normalization consists of four separately free output pieces. No two-cap
filling or freeness of a concatenation is asserted. -/
theorem exists_four_free_pieces_normalized_factor_of_covering_ending_cut
    {m : ℕ} (n r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A a b p e₁ e₃ : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n r) (X Y : List (Fin m × Bool))
    (hAword : A.toWord = X ++ b.toWord ++ Y)
    (ha : a.toWord = X ++ b.toWord)
    (htri : IsCanonicalTriangle n r e₁ 1 e₃)
    (hin : a.toWord = p.toWord ++ e₁.toWord)
    (hout : (rankCanonicalForm n r a).toWord = p.toWord ++ e₃.toWord)
    (hcover : b.toWord.length ≤ e₁.toWord.length) :
    ∃ D₀ D₁ D₂ D₃ : FreeGroup (Fin m),
      (rankCanonicalForm n r b).toWord =
        D₀.toWord ++ D₁.toWord ++ D₂.toWord ++ D₃.toWord ∧
      IsPowerFreeModulo n r 15 D₀ ∧ IsPowerFreeModulo n r 15 D₁ ∧
      IsPowerFreeModulo n r 15 D₂ ∧ IsPowerFreeModulo n r 15 D₃ := by
  have hcore := hprev r le_rfl
  obtain ⟨t, ht⟩ := List.suffix_of_suffix_length_le
    (show b.toWord <:+ a.toWord from ⟨X, ha.symm⟩)
    (show e₁.toWord <:+ a.toWord from ⟨p.toWord, hin.symm⟩) hcover
  have hpX : X = p.toWord ++ t := by
    apply List.append_cancel_right (bs := b.toWord)
    simpa only [ht, List.append_assoc] using ha.symm.trans hin
  have hXred : FreeGroup.IsReduced X := FreeGroup.isReduced_toWord.infix
    (show X <:+: A.toWord from ⟨[], b.toWord ++ Y, by
      simpa only [List.nil_append, List.append_assoc] using hAword.symm⟩)
  let x := FreeGroup.mk X
  have hxword : x.toWord = X := by
    rw [FreeGroup.toWord_mk, hXred.reduce_eq]
  have hxpre : x.toWord <+: A.toWord := ⟨b.toWord ++ Y, by
    simpa only [hxword, List.append_assoc] using hAword.symm⟩
  obtain ⟨P, g₁, g₃, hG, hx, hnx⟩ := hcore.prefix_triangle A hA x hxpre
  have hX : X = P.toWord ++ g₁.toWord := hxword.symm.trans hx
  let H := (rankCanonicalForm n r x)⁻¹
  let B := rankCanonicalForm n r a
  have hH : H ∈ canonicalWords n r :=
    canonicalWords_inv hcore _ (rankCanonicalForm_mem hcore x)
  have hB : B ∈ canonicalWords n r := rankCanonicalForm_mem hcore a
  have hHa : H.toWord = g₃⁻¹.toWord ++ P⁻¹.toWord := by
    change (rankCanonicalForm n r x)⁻¹.toWord = _
    rw [FreeGroup.toWord_inv, hnx, FreeGroup.invRev_append,
      ← FreeGroup.toWord_inv, ← FreeGroup.toWord_inv]
  have hBa : B.toWord = p.toWord ++ e₃.toWord := hout
  have haGroup : a = x * b := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, x] using
      congrArg FreeGroup.mk ha
  have hNorm : rankCanonicalForm n r (H * B) = rankCanonicalForm n r b := by
    apply (hcore.classify _ _).mpr
    let f := QuotientGroup.mk'
      (Subgroup.normalClosure (⋃ i ≤ r, relators (m := m) n i))
    change f (H * B) = f b
    dsimp only [H, B]
    rw [map_mul, map_inv, rankCanonicalForm_preserves_coset hcore,
      rankCanonicalForm_preserves_coset hcore, haGroup, map_mul, inv_mul_cancel_left]
  have hpPre : p.toWord <+: X := ⟨t, hpX.symm⟩
  have hPPre : P.toWord <+: X := ⟨g₁.toWord, hX.symm⟩
  by_cases hlen : P.toWord.length ≤ p.toWord.length
  · obtain ⟨R, hR⟩ := List.prefix_of_prefix_length_le hPPre hpPre hlen
    have hg₁ : g₁.toWord = R ++ t := by
      apply List.append_cancel_left (as := P.toWord)
      simpa only [← hR, List.append_assoc] using hX.symm.trans hpX
    have hRred : FreeGroup.IsReduced R := FreeGroup.isReduced_toWord.infix
      (show R <:+: g₁.toWord from ⟨[], t, by
        simpa only [List.nil_append] using hg₁.symm⟩)
    let E := FreeGroup.mk R
    have hEword : E.toWord = R := by rw [FreeGroup.toWord_mk, hRred.reduce_eq]
    have hEfree : IsPowerFreeModulo n r 15 E := hG.free.1.of_infix
      (by rw [hEword]; exact (show R <+: g₁.toWord from ⟨t, hg₁.symm⟩).isInfix)
    have hResult := exists_four_free_pieces_of_one_two_free_residuals n r
      hprev H B g₃⁻¹ E e₃ hH hB P⁻¹.toWord hHa
      (by rw [hBa, ← hR, hEword];
          simp only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev, List.append_assoc])
      (hG.free.2.2.inv_upto hprev) hEfree htri.free.2.2
    rwa [hNorm] at hResult
  · obtain ⟨T, hT⟩ := List.prefix_of_prefix_length_le hpPre hPPre (by omega)
    have htG : t = T ++ g₁.toWord := by
      apply List.append_cancel_left (as := p.toWord)
      simpa only [← hT, List.append_assoc] using hpX.symm.trans hX
    have hTe₁ : T <+: e₁.toWord := ⟨g₁.toWord ++ b.toWord, by
      simp only [← ht, htG, List.append_assoc]⟩
    have hTred : FreeGroup.IsReduced T := FreeGroup.isReduced_toWord.infix hTe₁.isInfix
    let E := (FreeGroup.mk T)⁻¹
    have hTword : (FreeGroup.mk T).toWord = T := by
      rw [FreeGroup.toWord_mk, hTred.reduce_eq]
    have hEword : E.toWord = FreeGroup.invRev T := by
      rw [FreeGroup.toWord_inv, hTword]
    have hEfree : IsPowerFreeModulo n r 15 E :=
      (htri.free.1.of_infix (by rw [hTword]; exact hTe₁.isInfix)).inv_upto hprev
    have hResult := exists_four_free_pieces_of_two_one_free_residuals n r
      hprev H B g₃⁻¹ E e₃ hH hB p⁻¹.toWord
      (by rw [hHa, FreeGroup.toWord_inv P, ← hT, FreeGroup.invRev_append, hEword];
          simp only [← FreeGroup.toWord_inv, List.append_assoc])
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev] using hBa)
      (hG.free.2.2.inv_upto hprev) hEfree htri.free.2.2
    rwa [hNorm] at hResult

/-- A fitting actual old prefix correction gives two free caps and an
original retained factor. A covering correction instead gives four separate
free output pieces. Only the old canonical ambient and bounded old laws are
used; no current canonicality, power bound or nonemptiness is assumed. -/
theorem exists_normalized_factor_caps_or_four_free_pieces {m : ℕ} (n r : ℕ)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r → RankCoreHypotheses m n i triangles)
    (A b : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n r)
    (hsub : b.toWord <:+: A.toWord) :
    (∃ D P E : FreeGroup (Fin m),
      (rankCanonicalForm n r b).toWord = D.toWord ++ P.toWord ++ E.toWord ∧
      P.toWord <:+: b.toWord ∧ IsPowerFreeModulo n r 15 D ∧
        IsPowerFreeModulo n r 15 E) ∨
    ∃ D₀ D₁ D₂ D₃ : FreeGroup (Fin m),
      (rankCanonicalForm n r b).toWord =
        D₀.toWord ++ D₁.toWord ++ D₂.toWord ++ D₃.toWord ∧
      IsPowerFreeModulo n r 15 D₀ ∧ IsPowerFreeModulo n r 15 D₁ ∧
      IsPowerFreeModulo n r 15 D₂ ∧ IsPowerFreeModulo n r 15 D₃ := by
  obtain ⟨X, Y, hXY⟩ := hsub
  have hword : A.toWord = X ++ b.toWord ++ Y := hXY.symm
  have hred : FreeGroup.IsReduced (X ++ b.toWord) :=
    FreeGroup.isReduced_toWord.infix
      (show X ++ b.toWord <:+: A.toWord from
        (show X ++ b.toWord <+: A.toWord from ⟨Y, hword.symm⟩).isInfix)
  let a := FreeGroup.mk (X ++ b.toWord)
  have ha : a.toWord = X ++ b.toWord := by
    rw [FreeGroup.toWord_mk, hred.reduce_eq]
  have hapre : a.toWord <+: A.toWord := ⟨Y, by rw [ha]; exact hword.symm⟩
  obtain ⟨p, e₁, e₃, htri, hin, hout⟩ :=
    (hprev r le_rfl).prefix_triangle A hA a hapre
  by_cases hfit : e₁.toWord.length ≤ b.toWord.length
  · exact Or.inl (exists_normalized_factor_caps_of_short_ending_cut n r hprev
      a b p e₁ e₃ X ha htri hin hout hfit)
  · exact Or.inr (exists_four_free_pieces_normalized_factor_of_covering_ending_cut
      n r hprev A a b p e₁ e₃ hA X Y hword ha htri hin hout (by omega))

end BurnsideX.Proof
