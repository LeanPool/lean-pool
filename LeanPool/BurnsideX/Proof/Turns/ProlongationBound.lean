/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ProlongationObstruction
public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.ART.Word.PeriodSymmetry
public import LeanPool.BurnsideX.ART.Word.ComplementPeriods
public import LeanPool.BurnsideX.Proof.Rank.TriangleSymmetry

/-! # The left bound on prolonging a retained complement -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A periodic left prolongation cannot cross both incoming triangle sides.
The two periodicity hypotheses keep the common phase at the retained middle;
the contradiction is a nonempty old canonical subword dying in its quotient. -/
theorem left_prolongation_length_le_max (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a d₁ d₂ d₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (htri : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (P u R v' v₁ : List (Fin m × Bool))
    (hword : A.toWord = P ++ d₁.toWord ++ u ++ R)
    (K : ℕ) (huperiod : FreeGroup.invRev u <:+: (List.replicate K (a⁻¹).toWord).flatten)
    (hulen : 15 * a.toWord.length ≤ u.length)
    (hvlen : a.toWord.length ≤ v'.length)
    (hleftperiod : List.HasPeriod (FreeGroup.invRev u ++ d₂.toWord ++ v') a.toWord.length)
    (hextperiod : List.HasPeriod (v₁ ++ v') a.toWord.length)
    (hcontext : v₁ <:+ P ++ d₃.toWord) :
    v₁.length ≤ max d₂.toWord.length d₃.toWord.length := by
  have hapos : 0 < a.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr a ha).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  have hcontra (z : List (Fin m × Bool)) (hz : z ≠ [])
      (hzsuf : z <:+ FreeGroup.invRev u)
      (hctx : z ++ d₂.toWord <:+ P ++ d₃.toWord)
      (hlen : d₃.toWord.length < (z ++ d₂.toWord).length) : False := by
    have hdsuf : d₃.toWord <:+ z ++ d₂.toWord :=
      List.suffix_of_suffix_length_le (List.suffix_append P d₃.toWord) hctx hlen.le
    obtain ⟨z', hseam⟩ := hdsuf
    exact triangle_overlap_cannot_cross_original_context (hprev (r - 1) le_rfl)
      A hA P u R d₁ d₂ d₃ htri hword z z' hz hzsuf hseam hctx
  by_contra hlong
  have h₂ : d₂.toWord.length < v₁.length := by omega
  have h₃ : d₃.toWord.length < v₁.length := by omega
  by_cases hshort : v₁.length ≤ (FreeGroup.invRev u ++ d₂.toWord).length
  · have hvsuf : v₁ <:+ FreeGroup.invRev u ++ d₂.toWord :=
      isSuffix_of_hasPeriod_common_suffix v₁ (FreeGroup.invRev u ++ d₂.toWord) v'
        a.toWord.length hapos hvlen hextperiod
          (by simpa only [List.append_assoc] using hleftperiod) hshort
    have hd₂suf : d₂.toWord <:+ v₁ := List.suffix_of_suffix_length_le
      (List.suffix_append (FreeGroup.invRev u) d₂.toWord) hvsuf h₂.le
    obtain ⟨z, hzword⟩ := hd₂suf
    obtain ⟨W, hW⟩ := hvsuf
    have hzsuf : z <:+ FreeGroup.invRev u := by
      refine ⟨W, ?_⟩
      apply List.append_cancel_right (bs := d₂.toWord)
      simpa only [← hzword, List.append_assoc] using hW
    have hzne : z ≠ [] := by
      intro hzero
      rw [hzero, List.nil_append] at hzword
      rw [← hzword] at h₂
      omega
    apply hcontra z hzne hzsuf
    · simpa only [hzword] using hcontext
    · simpa only [hzword] using h₃
  · have hleftsuf : FreeGroup.invRev u ++ d₂.toWord <:+ v₁ :=
      isSuffix_of_hasPeriod_common_suffix (FreeGroup.invRev u ++ d₂.toWord) v₁ v'
        a.toWord.length hapos hvlen (by simpa only [List.append_assoc] using hleftperiod)
          hextperiod (by omega)
    have hctx := hleftsuf.trans hcontext
    have hlen : d₃.toWord.length < (FreeGroup.invRev u ++ d₂.toWord).length := by
      by_contra hsmall
      have hsub : FreeGroup.invRev u ++ d₂.toWord <:+ d₃.toWord :=
        List.suffix_of_suffix_length_le hctx (List.suffix_append P d₃.toWord) (by omega)
      have huD : FreeGroup.invRev u <:+: d₃.toWord :=
        List.infix_append_left.trans hsub.isInfix
      have hainv : a⁻¹ ^ n ∈ relators n r := by
        simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hprev (a ^ n) ha
      have h := rank_fractional_infix_length_lt_of_powerFreeModulo m n hm hn hbound r hr hprev
        a⁻¹ d₃ hainv 15 K htri.free.2.2 (FreeGroup.invRev u) huD huperiod
      simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at h
      omega
    apply hcontra (FreeGroup.invRev u) ?_ (List.suffix_refl _) hctx hlen
    intro hzero
    have hzeroLen := congrArg List.length hzero
    simp only [FreeGroup.invRev_length, List.length_nil] at hzeroLen
    omega

/-- The left extension is shorter than fifteen periods. If it stays within
D₃, that side's freeness gives the bound; otherwise the obstruction forces it
to be no longer than the already short D₂. -/
theorem left_prolongation_length_lt_fifteen (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b v d₁ d₂ d₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hblen : b.toWord.length = a.toWord.length)
    (htri : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (P u R v' E v₁ : List (Fin m × Bool))
    (hword : A.toWord = P ++ d₁.toWord ++ u ++ R)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hvword : v.toWord = d₂.toWord ++ v' ++ E)
    (hulen : 15 * a.toWord.length ≤ u.length)
    (hvlen : a.toWord.length ≤ v'.length)
    (hextperiod : List.HasPeriod (v₁ ++ v') a.toWord.length)
    (hcontext : v₁ <:+ P ++ d₃.toWord)
    (J : ℕ) (hv₁period : v₁ <:+: (List.replicate J b.toWord).flatten) :
    v₁.length < 15 * a.toWord.length := by
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hcuts := hasPeriod_complementary_cuts a hcyc n u hu v hv
  have hleftperiod : List.HasPeriod
      (FreeGroup.invRev u ++ d₂.toWord ++ v') a.toWord.length := by
    apply hcuts.1.infix
    exact ⟨[], E, by simp only [List.nil_append, hvword, List.append_assoc]⟩
  have huinv : FreeGroup.invRev u <:+: (List.replicate n (a⁻¹).toWord).flatten := by
    simpa only [invRev_flatten_replicate, ← FreeGroup.toWord_inv] using
      (invRev_isPrefix hu).isInfix
  have hmax := left_prolongation_length_le_max m n hm hn hbound r hr hprev
    A a d₁ d₂ d₃ hA ha htri P u R v' v₁ hword n huinv hulen hvlen
      hleftperiod hextperiod hcontext
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hprev (a ^ n) ha
  have hvprefix : v.toWord <+: (List.replicate n (a⁻¹).toWord).flatten := by
    have hlen := hu.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id] at hlen
    exact (complement_prefix_and_length a hcyc n u n hu hlen v hv).1
  have hdsub : d₂.toWord <:+: v.toWord := ⟨[], v' ++ E, by simpa using hvword.symm⟩
  have hdshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a⁻¹ d₂ hainv 15 n htri.free.2.1 d₂.toWord
      (List.infix_refl _) (hdsub.trans hvprefix.isInfix)
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hdshort
  by_cases hsmall : v₁.length ≤ d₂.toWord.length
  · exact hsmall.trans_lt hdshort
  · have hside : v₁ <:+ d₃.toWord := List.suffix_of_suffix_length_le
      hcontext (List.suffix_append P d₃.toWord) (by omega)
    have h := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev b d₃ hb 15 J htri.free.2.2 v₁ hside.isInfix hv₁period
    simpa only [hblen] using h

/-- The right extension has the same strict fifteen-period bound. Reverse
the original canonical word and the second triangle for the geometric bound;
its short incoming side and power-free output side then give the strict bound. -/
theorem right_prolongation_length_lt_fifteen (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a b v e₁ e₂ e₃ : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hblen : b.toWord.length = a.toWord.length)
    (htri : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (L u Q v' D v₂ : List (Fin m × Bool))
    (hword : A.toWord = L ++ u ++ e₂.toWord ++ Q)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hv : v = (a ^ n)⁻¹ * FreeGroup.mk u)
    (hvword : v.toWord = D ++ v' ++ e₁.toWord)
    (hulen : 15 * a.toWord.length ≤ u.length)
    (hvlen : a.toWord.length ≤ v'.length)
    (hextperiod : List.HasPeriod (v' ++ v₂) a.toWord.length)
    (hcontext : v₂ <+: e₃.toWord ++ Q)
    (J : ℕ) (hv₂period : v₂ <:+: (List.replicate J b.toWord).flatten) :
    v₂.length < 15 * a.toWord.length := by
  have hcyc := (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2
  have hainv : a⁻¹ ^ n ∈ relators n r := by
    simpa only [inv_pow] using relators_inv_of_core n r (by omega : 0 < n) hr hprev (a ^ n) ha
  have hcuts := hasPeriod_complementary_cuts a hcyc n u hu v hv
  have hleftperiod : List.HasPeriod
      (u ++ (e₁⁻¹).toWord ++ FreeGroup.invRev v') a.toWord.length := by
    apply hcuts.2.infix
    refine ⟨[], FreeGroup.invRev D, ?_⟩
    simp only [List.nil_append, hvword, FreeGroup.invRev_append,
      ← FreeGroup.toWord_inv, List.append_assoc]
  have hwordinv : (A⁻¹).toWord = FreeGroup.invRev Q ++ (e₂⁻¹).toWord ++
      FreeGroup.invRev u ++ (FreeGroup.invRev L) := by
    simp only [FreeGroup.toWord_inv, hword, FreeGroup.invRev_append, List.append_assoc]
  have huinv : FreeGroup.invRev (FreeGroup.invRev u) <:+:
      (List.replicate n (a⁻¹)⁻¹.toWord).flatten := by
    simpa only [FreeGroup.invRev_invRev, inv_inv] using hu.isInfix
  have hcontextinv : FreeGroup.invRev v₂ <:+ FreeGroup.invRev Q ++ (e₃⁻¹).toWord := by
    simpa only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv] using invRev_isPrefix hcontext
  have hmax := left_prolongation_length_le_max m n hm hn hbound r hr hprev
    A⁻¹ a⁻¹ e₂⁻¹ e₁⁻¹ e₃⁻¹ (canonicalWords_inv (hprev (r - 1) le_rfl) A hA)
      hainv (htri.reverse hprev) (FreeGroup.invRev Q) (FreeGroup.invRev u)
        (FreeGroup.invRev L) (FreeGroup.invRev v') (FreeGroup.invRev v₂) hwordinv n huinv
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hulen)
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hvlen)
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_invRev,
              FreeGroup.invRev_length] using hleftperiod)
          (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length,
              FreeGroup.invRev_append] using hasPeriod_invRev (v' ++ v₂) a.toWord.length hextperiod)
          hcontextinv
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hmax
  have hvprefix : v.toWord <+: (List.replicate n (a⁻¹).toWord).flatten := by
    have hlen := hu.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id] at hlen
    exact (complement_prefix_and_length a hcyc n u n hu hlen v hv).1
  have hesub : e₁.toWord <:+: v.toWord := ⟨D ++ v', [], by simpa using hvword.symm⟩
  have heshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev a⁻¹ e₁ hainv 15 n htri.free.1 e₁.toWord
      (List.infix_refl _) (hesub.trans hvprefix.isInfix)
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at heshort
  by_cases hsmall : v₂.length ≤ e₁.toWord.length
  · exact hsmall.trans_lt heshort
  · have hside : v₂ <+: e₃.toWord := List.prefix_of_prefix_length_le
      hcontext (List.prefix_append e₃.toWord Q) (by omega)
    have h := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev b e₃ hb 15 J htri.free.2.2 v₂ hside.isInfix hv₂period
    simpa only [hblen] using h

end BurnsideX.Proof
