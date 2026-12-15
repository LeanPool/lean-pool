/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.BoundaryCorrespondence
public import LeanPool.BurnsideX.Proof.Turns.InteriorTransport
public import LeanPool.BurnsideX.Proof.Turns.Prolongation
public import LeanPool.BurnsideX.Proof.Turns.ComplementIntersection
public import LeanPool.BurnsideX.Proof.Turns.ShortMiddle

/-! # The bounded influence of a Type-2 turn on a left neighbour -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A left neighbour of measure at least 47 retains a long prefix after a
Type-2 turn. Its corresponding maximal occurrence has the same starting
context and aligned root, and both length differences are below 31 periods. -/
theorem exists_left_corresponding_occurrence_of_type_two (m n : ℕ)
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
    (horder : M.length < (p.toWord ++ d₁.toWord).length) :
    ∃ z' R' : List (Fin m × Bool), ∃ J : ℕ, ∃ x : List (Fin m × Bool),
      IsMaximalRankOccurrence n r B M z' R' ∧ z' <+: (List.replicate J b.toWord).flatten ∧
      x <+: z ∧ x <+: z' ∧ 16 * b.toWord.length ≤ x.length ∧ M.length + x.length ≤ p.toWord.length ∧
      z.length < z'.length + 31 * b.toWord.length ∧ z'.length < z.length + 31 * b.toWord.length ∧
      z.length < x.length + 31 * b.toWord.length ∧ z'.length < x.length + 31 * b.toWord.length := by
  have hbpos : 0 < b.toWord.length := List.length_pos_iff.mpr (fun h =>
    (root_properties_of_pow_mem_relators n r (by omega) hr b hb).1.ne_one
      (FreeGroup.toWord_eq_nil_iff.mp h))
  let T₁ := d₁.toWord ++ u ++ e₂.toWord ++ q.toWord
  let T₂ := d₃.toWord ++ v' ++ e₃.toWord ++ q.toWord
  have hframeA : A.toWord = p.toWord ++ T₁ := by simpa only [T₁, List.append_assoc] using hwordA
  have hframeB : B.toWord = p.toWord ++ T₂ := by simpa only [T₂, List.append_assoc] using hwordB
  by_cases hinterior : M.length + z.length < p.toWord.length
  · obtain ⟨S, _, _, _, hnew⟩ := exists_maximalRankOccurrence_in_common_prefix m n hm hn hbound r
      hprev
      A B p.toWord T₁ T₂ M z T hframeA hframeB hmaxZ hinterior
    exact ⟨z, S ++ T₂, K, z, hnew, hz, List.prefix_refl _, List.prefix_refl _, by omega,
      by omega, by omega, by omega, by omega, by omega⟩
  · have hZword := ((isMaximalRankOccurrence_iff n r A M z T).mp hmaxZ).2.1
    have hstop : M.length + z.length < (p.toWord ++ d₁.toWord).length + u.length := by
      by_contra hnot
      obtain ⟨heq, _, _⟩ := hmaxZ.eq_of_interval_containment A M z T (p.toWord ++ d₁.toWord) u
        (e₂.toWord ++ q.toWord) hmaxU (by omega) (by omega)
      have hlen := congrArg List.length heq
      omega
    have hne : ¬(M = p.toWord ++ d₁.toWord ∧ z = u ∧ T = e₂.toWord ++ q.toWord) := by
      intro h
      have hlen := congrArg List.length h.1
      omega
    have freeNil (D : FreeGroup (Fin m)) (hfree : IsPowerFreeModulo n (r - 1) 15 D) :=
      not_rank_power_fifteen_in_free_fragment n r (by omega) hr D hfree []
        (show [] <:+: D.toWord from ⟨[], D.toWord, by simp only [List.nil_append]⟩)
    have holdGeom := noncentral_complement_intersection_lt_thirtyone m n hm hn hbound r hr hprev
      A p.toWord d₁.toWord u [] (e₂.toWord ++ q.toWord) M z T (p.toWord ++ d₁.toWord) u
      (e₂.toWord ++ q.toWord) (by simpa only [List.append_nil, List.append_assoc] using hwordA)
      hmaxZ hmaxU hne a b ha hb n K hu hz huLong
      (by simp only [List.length_append]; exact le_rfl)
      (by simp only [List.length_append]; exact le_rfl)
      (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₁ hD.free.1 d₁.toWord
          (List.infix_refl _))
      (freeNil d₁ hD.free.1)
    simp only [List.length_nil, Nat.add_zero] at holdGeom
    have hbefore : M.length < p.toWord.length := by
      simp only [List.length_append] at hstop
      have h := holdGeom.1
      omega
    have htotal := congrArg List.length (hZword.symm.trans hframeA)
    simp only [List.length_append] at htotal
    obtain ⟨x, y, t, hP, hZ, _, _⟩ := exists_pieces_of_crossing_literal_intervals
      A.toWord M z T p.toWord T₁ [] hZword (by simpa only [List.append_nil] using hframeA)
      hbefore.le (by omega) (by omega)
    have hPlen := congrArg List.length hP
    have hZlen := congrArg List.length hZ
    simp only [List.length_append] at hPlen hZlen
    have hyShort : y.length < 31 * b.toWord.length := by
      have h := holdGeom.1
      simp only [List.length_append] at hstop
      omega
    have hxLong : 16 * b.toWord.length ≤ x.length := by omega
    have hx : x <+: (List.replicate K b.toWord).flatten :=
      (show x <+: z from ⟨y, hZ.symm⟩).trans hz
    have htraceB : B.toWord = M ++ x ++ T₂ := by rw [hframeB, hP]
    obtain ⟨M', z', R', d, J, hnew, hd, hnewPeriod, _, hstart, hend, _⟩ :=
      exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound r hr hprev
        B M x T₂ htraceB b hb K hx hxLong
    have hMeq : M' = M := IsMaximalRankOccurrence.left_eq_of_shared_long_prefix m n hm hn hbound r
        hr
      hprev A B M x y T T₂ M' z' R' (by simpa only [hZ] using hmaxZ) htraceB hnew
        b hb K (by simpa only [hZ] using hz) hxLong hstart hend
    rw [hMeq] at hnew hend
    have hnewWord := ((isMaximalRankOccurrence_iff n r B M z' R').mp hnew).2.1
    have htail : x ++ T₂ = z' ++ R' := by
      apply List.append_cancel_left (as := M)
      simpa only [List.append_assoc] using htraceB.symm.trans hnewWord
    have hxNew : x <+: z' := List.prefix_of_prefix_length_le
      (show x <+: z' ++ R' from ⟨T₂, htail⟩) (List.prefix_append _ _) (by omega)
    have hbd := eq_of_aligned_rank_periods_long n r (by omega) hr b d hb hd x K J hx
      (hxNew.trans hnewPeriod) hxLong
    rw [← hbd] at hnewPeriod
    obtain ⟨L₀, v₁, v₂, R₀, c, N, hcentral, hc, hcentralPeriod, hclen, hleft, _, hv₁, _, _, _⟩ :=
      exists_bounded_maximal_complement_prolongation m n hm hn hbound r hr hprev
        A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u v' hwordA hwordB hu hV hVword (by omega) hvLong
    have hleftlen := congrArg List.length hleft
    simp only [List.length_append] at hleftlen
    have hnewNe : ¬(M = L₀ ∧ z' = v₁ ++ v' ++ v₂ ∧ R' = R₀) := by
      intro hsame
      have hcPeriod : z' <+: (List.replicate N c.toWord).flatten := by
        simpa only [← hsame.2.1] using hcentralPeriod
      have hbc := eq_of_aligned_rank_periods_long n r (by omega) hr b c hb hc z' J N
        hnewPeriod hcPeriod (hxLong.trans hxNew.length_le)
      have hblen : b.toWord.length = a.toWord.length := (congrArg (fun z : FreeGroup (Fin m) =>
        z.toWord.length) hbc).trans hclen
      have hMlen := congrArg List.length hsame.1
      rw [hblen] at hxLong
      omega
    have hulen := hu.length_le
    simp only [List.length_flatten, List.map_replicate, List.sum_replicate,
      nsmul_eq_mul, Nat.cast_id] at hulen
    have hvprefix := (complement_prefix_and_length a
      (root_properties_of_pow_mem_relators n r (by omega) hr a ha).2 n u n hu hulen V hV).1
    have hainv : a⁻¹ ^ n ∈ relators n r := by
      simpa only [inv_pow] using relators_inv_of_core n r (by omega) hr hprev (a ^ n) ha
    obtain ⟨c', N', hc', hc'len, hvSeed⟩ := exists_aligned_rank_period m n hm hn hbound r hr hprev
      a⁻¹ hainv v' n ((show v' <:+: V.toWord from ⟨d₂.toWord, e₁.toWord, hVword.symm⟩).trans
          hvprefix.isInfix)
    have hc'len' : c'.toWord.length = a.toWord.length := by
      simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hc'len
    have hnewGeom := noncentral_complement_intersection_lt_thirtyone m n hm hn hbound r hr hprev
      B p.toWord d₃.toWord v' [] (e₃.toWord ++ q.toWord) M z' R' L₀ (v₁ ++ v' ++ v₂) R₀
      (by simpa only [List.append_nil, List.append_assoc] using hwordB) hnew hcentral hnewNe
      c' b hc' hb N' J hvSeed hnewPeriod (by simpa only [hc'len'] using hvLong) (by omega)
      (by simp only [List.length_append]; omega)
      (not_rank_power_fifteen_in_free_fragment n r (by omega) hr d₃ hD.free.2.2 d₃.toWord
          (List.infix_refl _))
      (freeNil d₃ hD.free.2.2)
    simp only [List.length_nil, Nat.add_zero] at hnewGeom
    have hnewStop : M.length + z'.length < p.toWord.length + d₃.toWord.length + v'.length := by
      have h := hnewGeom.2
      omega
    have hnewShort : z'.length < x.length + 31 * b.toWord.length := by
      have h := hnewGeom.1
      omega
    exact ⟨z', R', J, x, hnew, hnewPeriod, ⟨y, hZ.symm⟩, hxNew, hxLong,
      by omega, by have h := hxNew.length_le; omega, by omega, by omega, hnewShort⟩

end BurnsideX.Proof
