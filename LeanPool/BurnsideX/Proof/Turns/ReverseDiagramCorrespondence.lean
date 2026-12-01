/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import LeanPool.BurnsideX.ART.Turns.ComplementLength
public import LeanPool.BurnsideX.Proof.Turns.BoundaryCorrespondence
public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # Pulling another long occurrence back through the actual forward diagram -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A long occurrence to the left of the designated output complement has
an old counterpart at exactly the same left cut and with the same aligned
period. Only the original forward diagram is used; the complementary side
has no upper bound. Its retained prefix loses fewer than thirty-one periods. -/
theorem exists_old_left_occurrence_of_forward_complement_diagram (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A B a : FreeGroup (Fin m)) (ha : a ^ n ∈ relators n r)
    (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (p d₁ d₂ d₃ e root : FreeGroup (Fin m))
    (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hDiag : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p d₁ d₂ d₃ e root middle tail observer a.toWord.length)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r)
    (M z T : List (Fin m × Bool)) (J : ℕ)
    (hmaxZ : IsMaximalRankOccurrence n r B M z T)
    (hz : z <+: (List.replicate J c.toWord).flatten)
    (hzlong : 47 * c.toWord.length ≤ z.length)
    (hleft : M.length < observer.1.length) :
    ∃ old oldRight : List (Fin m × Bool), ∃ I : ℕ, ∃ x : List (Fin m × Bool),
      IsMaximalRankOccurrence n r A M old oldRight ∧
      old <+: (List.replicate I c.toWord).flatten ∧
      x <+: z ∧ x <+: old ∧ 16 * c.toWord.length ≤ x.length ∧
      M.length + x.length ≤ p.toWord.length ∧
      z.length < x.length + 31 * c.toWord.length ∧
      z.length < old.length + 31 * c.toWord.length ∧ M.length < L.length := by
  let oldTail := d₁.toWord ++ u ++ R
  let newTail := d₃.toWord ++ middle ++ tail
  have hframeA : A.toWord = p.toWord ++ oldTail := by
    simpa only [hDiag.left, oldTail, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  have hframeB : B.toWord = p.toWord ++ newTail := by
    simpa only [newTail, List.append_assoc] using hDiag.word
  have hLlen := congrArg List.length hDiag.left
  simp only [List.length_append] at hLlen
  have hcpos : 0 < c.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr c hc).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  by_cases hinterior : M.length + z.length < p.toWord.length
  · obtain ⟨S, _, _, _, hnew⟩ := exists_maximalRankOccurrence_in_common_prefix
      m n hm hn hbound r hprev B A p.toWord newTail oldTail M z T hframeB hframeA hmaxZ hinterior
    exact ⟨z, S ++ oldTail, J, z, hnew, hz, List.prefix_refl _, List.prefix_refl _,
      by omega, by omega, by omega, by omega, by omega⟩
  · let V := (a ^ n)⁻¹ * FreeGroup.mk u
    have hainv : a⁻¹ ^ n ∈ relators n r := by
      simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
    have hulen : u.length ≤ n * a.toWord.length :=
      hhi.trans (Nat.mul_le_mul_right a.toWord.length (Nat.sub_le n 46))
    obtain ⟨hVprefix, hVlen⟩ := complement_prefix_and_length a
      (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2 n u K hu hulen V rfl
    have hn46 : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
      rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
    have hVlong : 46 * a.toWord.length ≤ V.toWord.length := by omega
    have hd₂sub : d₂.toWord <:+: V.toWord := by
      exact ⟨[], middle ++ e.toWord, by
        simpa only [List.nil_append, List.append_assoc] using hDiag.raw.symm⟩
    have hesub : e.toWord <:+: V.toWord := by
      rw [hDiag.raw]
      exact List.infix_append_right
    have hd₂short := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev a⁻¹ d₂ hainv 15 n (IsCanonicalTriangle.free hDiag.triangle).2.1
          d₂.toWord
        (List.infix_refl _) (hd₂sub.trans hVprefix.isInfix)
    have heshort := rank_fractional_infix_length_lt_of_powerFreeModulo
      m n hm hn hbound r hr hprev a⁻¹ e hainv 15 n hDiag.free_right e.toWord
        (List.infix_refl _) (hesub.trans hVprefix.isInfix)
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hd₂short heshort
    have hraw : V.toWord = d₂.toWord ++ middle ++ e.toWord := hDiag.raw
    have hrawlen := congrArg List.length hraw
    simp only [List.length_append] at hrawlen
    have hmidlong : 16 * a.toWord.length ≤ middle.length := by omega
    have hmidSub : middle <:+: V.toWord := ⟨d₂.toWord, e.toWord, hDiag.raw.symm⟩
    obtain ⟨b, I, hb, hblen, hmidPeriod⟩ := exists_aligned_rank_period
      m n hm hn hbound r hr hprev a⁻¹ hainv middle n (hmidSub.trans hVprefix.isInfix)
    have hblen' : b.toWord.length = a.toWord.length := by
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hblen
    have hseedword : B.toWord = (p.toWord ++ d₃.toWord) ++ middle ++ tail := by
      simpa only [List.append_assoc] using hDiag.word
    have hstop : M.length + z.length < p.toWord.length + d₃.toWord.length + middle.length := by
      by_contra hnot
      obtain ⟨hMeq, _, _⟩ := IsMaximalRankOccurrence.eq_of_contains_long_occurrence
        m n hm hn hbound r hprev B (p.toWord ++ d₃.toWord) middle tail hseedword
          b hb I hmidPeriod (by simpa only [hblen'] using hmidlong)
          M z T observer.1 observer.2.1 observer.2.2 hmaxZ hDiag.maximal
          (by simp only [List.length_append]; have := hDiag.contains_start; omega)
          (by simp only [List.length_append]; omega)
          (by simpa only [List.length_append] using hDiag.contains_start)
          (by simpa only [List.length_append] using hDiag.contains_end)
      have hlen := congrArg List.length hMeq
      omega
    have hne : ¬(M = observer.1 ∧ z = observer.2.1 ∧ T = observer.2.2) := by
      intro heq
      have hlen := congrArg List.length heq.1
      omega
    have hgeom := noncentral_complement_intersection_lt_thirtyone
      m n hm hn hbound r hr hprev B p.toWord d₃.toWord middle [] tail M z T
        observer.1 observer.2.1 observer.2.2
        (by simpa only [List.append_nil, List.append_assoc] using hDiag.word)
        hmaxZ hDiag.maximal hne b c hb hc I J hmidPeriod hz
        (by simpa only [hblen'] using hmidlong) hDiag.contains_start hDiag.contains_end
        (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ (IsCanonicalTriangle.free
            hDiag.triangle).2.2
          d₃.toWord (List.infix_refl _))
        (fun d hd => not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃
          (IsCanonicalTriangle.free hDiag.triangle).2.2 [] ⟨[], d₃.toWord, by simp only
              [List.nil_append]⟩ d hd)
    simp only [List.length_nil, Nat.add_zero] at hgeom
    have hbefore : M.length < p.toWord.length := by
      have h := hgeom.1
      omega
    have hZword := ((isMaximalRankOccurrence_iff n r B M z T).mp hmaxZ).2.1
    have htotal := congrArg List.length (hZword.symm.trans hframeB)
    simp only [List.length_append] at htotal
    obtain ⟨x, y, t, hP, hZ, _, _⟩ := exists_pieces_of_crossing_literal_intervals
      B.toWord M z T p.toWord newTail [] hZword
        (by simpa only [List.append_nil] using hframeB)
        hbefore.le (by omega) (by omega)
    have hPlen := congrArg List.length hP
    have hZlen := congrArg List.length hZ
    simp only [List.length_append] at hPlen hZlen
    have hyshort : y.length < 31 * c.toWord.length := by
      have h := hgeom.1
      omega
    have hxlong : 16 * c.toWord.length ≤ x.length := by omega
    have hx : x <+: (List.replicate J c.toWord).flatten :=
      (show x <+: z from ⟨y, hZ.symm⟩).trans hz
    have htraceA : A.toWord = M ++ x ++ oldTail := by rw [hframeA, hP]
    obtain ⟨M', old, oldRight, d, I', hnew, hd, holdPeriod, _, hstart, hend, _⟩ :=
      exists_maximalRankOccurrence_containing_same_period_length
        m n hm hn hbound r hr hprev A M x oldTail htraceA c hc J hx hxlong
    have hMeq : M' = M := IsMaximalRankOccurrence.left_eq_of_shared_long_prefix
      m n hm hn hbound r hr hprev B A M x y T oldTail M' old oldRight
        (by simpa only [hZ] using hmaxZ) htraceA hnew c hc J
          (by simpa only [hZ] using hz) hxlong hstart hend
    rw [hMeq] at hnew hend
    have hnewWord := ((isMaximalRankOccurrence_iff n r A M old oldRight).mp hnew).2.1
    have htails : x ++ oldTail = old ++ oldRight := by
      apply List.append_cancel_left (as := M)
      simpa only [List.append_assoc] using htraceA.symm.trans hnewWord
    have hxOld : x <+: old := List.prefix_of_prefix_length_le
      (show x <+: old ++ oldRight from ⟨oldTail, htails⟩) (List.prefix_append _ _) (by omega)
    have hcd := eq_of_aligned_rank_periods_long n r (by omega) hr c d hc hd x J I' hx
      (hxOld.trans holdPeriod) hxlong
    rw [← hcd] at holdPeriod
    exact ⟨old, oldRight, I', x, hnew, holdPeriod, ⟨y, hZ.symm⟩, hxOld, hxlong,
      by omega, by omega, by have := hxOld.length_le; omega, by omega⟩

end BurnsideX.Proof
