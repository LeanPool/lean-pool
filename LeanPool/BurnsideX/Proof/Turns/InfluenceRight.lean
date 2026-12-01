/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.InfluenceLeft
public import LeanPool.BurnsideX.Proof.Turns.InvertedComplement
public import LeanPool.BurnsideX.Proof.Turns.Inversion

/-! # The bounded influence of a Type-2 turn on a right neighbour -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Reversal transfers the left-neighbour theorem to the right. The right
context stays fixed; a common suffix of sixteen periods survives in the
unchanged outer context, and each length change is below thirty-one periods.
The new period may rotate, so its length is recorded explicitly. -/
theorem exists_right_corresponding_occurrence_of_type_two (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ b : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r)
    (hD : IsCanonicalTriangle n (r - 1) d₁ d₂ d₃)
    (hE : IsCanonicalTriangle n (r - 1) e₁ e₂ e₃)
    (u v' M z T : List (Fin m × Bool)) (K : ℕ)
    (hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord)
    (hwordB : B.toWord = p.toWord ++ d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord)
    (hmaxU : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) u (e₂.toWord ++ q.toWord))
    (hmaxZ : IsMaximalRankOccurrence n r A M z T)
    (hu : u <+: (List.replicate n a.toWord).flatten)
    (hz : z <+: (List.replicate K b.toWord).flatten)
    (hV : V = (a ^ n)⁻¹ * FreeGroup.mk u) (hVword : V.toWord = d₂.toWord ++ v' ++ e₁.toWord)
    (huLong : 16 * a.toWord.length ≤ u.length) (hvLong : 16 * a.toWord.length ≤ v'.length)
    (hzLong : 47 * b.toWord.length ≤ z.length)
    (horder : (p.toWord ++ d₁.toWord).length < M.length) :
    ∃ L' z' : List (Fin m × Bool), ∃ c : FreeGroup (Fin m), ∃ J : ℕ,
    ∃ x : List (Fin m × Bool),
      IsMaximalRankOccurrence n r B L' z' T ∧ c ^ n ∈ relators n r ∧
      c.toWord.length = b.toWord.length ∧ z' <+: (List.replicate J c.toWord).flatten ∧
      x <:+ z ∧ x <:+ z' ∧ 16 * b.toWord.length ≤ x.length ∧ T.length + x.length ≤ q.toWord.length ∧
      z.length < z'.length + 31 * b.toWord.length ∧ z'.length < z.length + 31 * b.toWord.length ∧
      z.length < x.length + 31 * b.toWord.length ∧ z'.length < x.length + 31 * b.toWord.length := by
  obtain ⟨a', ha', ha'len, hu', hV'⟩ := exists_inverse_complement_period m n hm hn hbound r hr
      hprev a V ha u hu hV
  obtain ⟨b', K', hb', hb'len, hz'⟩ := exists_inverse_rank_fractional_prefix m n hm hn hbound r hr
      hprev b hb z K hz
  have hA' := canonicalWords_inv (hprev (r - 1) le_rfl) A hA
  have hwordA' := congrArg FreeGroup.invRev hwordA
  have hwordB' := congrArg FreeGroup.invRev hwordB
  have hVword' := congrArg FreeGroup.invRev hVword
  simp only [FreeGroup.invRev_append, List.append_assoc,
    ← FreeGroup.toWord_inv] at hwordA' hwordB' hVword'
  have hmaxU' := hmaxU.inv m n hm hn hbound r hprev
  simp only [FreeGroup.invRev_append, ← FreeGroup.toWord_inv] at hmaxU'
  have hmaxZ' := hmaxZ.inv m n hm hn hbound r hprev
  have hstop : (p.toWord ++ d₁.toWord).length + u.length < M.length + z.length := by
    by_contra hnot
    obtain ⟨heq, _, _⟩ := hmaxU.eq_of_interval_containment A (p.toWord ++ d₁.toWord) u
      (e₂.toWord ++ q.toWord) M z T hmaxZ (by omega) (by omega)
    have hlen := congrArg List.length heq
    omega
  have htotal := congrArg List.length (((isMaximalRankOccurrence_iff n r A M z T).mp
      hmaxZ).2.1.symm.trans hwordA)
  simp only [List.length_append] at htotal hstop horder
  have hleftOrder : (FreeGroup.invRev T).length < (q⁻¹.toWord ++ e₂⁻¹.toWord).length := by
    simp only [FreeGroup.invRev_length, List.length_append, FreeGroup.toWord_inv]
    omega
  obtain ⟨zNew, RNew, J, x, hmaxNew, hperiodNew, hxOld, hxNew, hxLong, hxOuter, hlen₁, hlen₂,
      htrace₁, htrace₂⟩ :=
    exists_left_corresponding_occurrence_of_type_two m n hm hn hbound r hr hprev
      A⁻¹ B⁻¹ a' V⁻¹ q⁻¹ p⁻¹ e₂⁻¹ e₁⁻¹ e₃⁻¹ d₂⁻¹ d₁⁻¹ d₃⁻¹ b'
      hA' ha' hb' (hE.reverse hprev) (hD.reverse hprev)
      (FreeGroup.invRev u) (FreeGroup.invRev v') (FreeGroup.invRev T) (FreeGroup.invRev z)
      (FreeGroup.invRev M) K'
      (by simpa only [List.append_assoc] using hwordA')
      (by simpa only [List.append_assoc] using hwordB') hmaxU' hmaxZ' hu' hz' hV'
      (by simpa only [List.append_assoc] using hVword')
      (by simpa only [ha'len, FreeGroup.invRev_length] using huLong)
      (by simpa only [ha'len, FreeGroup.invRev_length] using hvLong)
      (by simpa only [hb'len, FreeGroup.invRev_length] using hzLong) hleftOrder
  obtain ⟨c, J', hc, hclen, hperiod⟩ := exists_inverse_rank_fractional_prefix m n hm hn hbound r
      hr hprev b' hb' zNew J hperiodNew
  have hmax := hmaxNew.inv m n hm hn hbound r hprev
  simp only [inv_inv, FreeGroup.invRev_invRev] at hmax
  refine ⟨FreeGroup.invRev RNew, FreeGroup.invRev zNew, c, J', FreeGroup.invRev x,
    hmax, hc, hclen.trans hb'len, hperiod, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [FreeGroup.invRev_invRev] using invRev_isPrefix hxOld
  · exact invRev_isPrefix hxNew
  · simpa only [hb'len, FreeGroup.invRev_length] using hxLong
  · simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hxOuter
  · simpa only [hb'len, FreeGroup.invRev_length] using hlen₁
  · simpa only [hb'len, FreeGroup.invRev_length] using hlen₂
  · simpa only [hb'len, FreeGroup.invRev_length] using htrace₁
  · simpa only [hb'len, FreeGroup.invRev_length] using htrace₂

end BurnsideX.Proof
