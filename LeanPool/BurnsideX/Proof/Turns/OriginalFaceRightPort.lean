/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeCutOverlap
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramRealization
public import LeanPool.BurnsideX.Proof.Turns.IsolatedComplementOrder
public import LeanPool.BurnsideX.Proof.Turns.PeriodOverlap

/-! # Comparing right boundary cuts before and after a turn -/

@[expose] public section
namespace BurnsideX.Proof
open ART
section

variable {m n r : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hr : 0 < r)
  {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
    FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
  (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)

include hm hn hbound hprev in
private theorem bare_body_lengths_eq_of_end_in_common_prefix
    (A B : FreeGroup (Fin m)) (P T₁ T₂ L u R L' v S : List (Fin m × Bool))
    (hwordA : A.toWord = P ++ T₁) (hwordB : B.toWord = P ++ T₂)
    (hmaxA : IsMaximalRankOccurrence n r A L u R)
    (hmaxB : IsMaximalRankOccurrence n r B L' v S)
    (hstart : L' = L) (hinside : L.length + u.length < P.length) : u.length = v.length := by
  obtain ⟨tail, _, _, _, htransfer⟩ := exists_maximalRankOccurrence_in_common_prefix
    m n hm hn hbound r hprev A B P T₁ T₂ L u R hwordA hwordB hmaxA hinside
  have heq := maximalRankOccurrence_start_injOn n r B
    (x₁ := (L, u, tail ++ T₂)) (x₂ := (L', v, S)) htransfer hmaxB
    (congrArg List.length hstart.symm)
  exact congrArg (fun o => o.2.1.length) heq


include hm hn hbound hr hprev in
/-- Right boundary of an unturned observer after a right-hand turn. This
uses only the actual Type-2 turn and transported original occurrence. -/
theorem bare_right_growth_has_positioned_port
    (A B a b c : FreeGroup (Fin m))
    (L u R P z S M v T : List (Fin m × Bool))
    (K J H : ℕ)
    (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (hb : b ^ n ∈ relators n r) (hc : c ^ n ∈ relators n r)
    (huMax : IsMaximalRankOccurrence n r A L u R)
    (hzMax : IsMaximalRankOccurrence n r A P z S)
    (hvMax : IsMaximalRankOccurrence n r B M v T)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hz : z <+: (List.replicate J b.toWord).flatten)
    (hv : v <+: (List.replicate H c.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (hObs : 47 * b.toWord.length ≤ z.length)
    (hord : P.length < L.length) (hprefix : M = P)
    (_hperiod : b.toWord.length = c.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (hGrow : z.length + 30 * c.toWord.length < v.length) :
    ∃ o : List (Fin m × Bool), o <:+ v ∧ o.HasPeriod a.toWord.length ∧
      15 * c.toWord.length < o.length ∧
      a.toWord.length < 15 * c.toWord.length ∧ o.length < c.toWord.length + a.toWord.length ∧
      v.length < z.length + (15 * c.toWord.length + o.length) := by
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  obtain ⟨B₁,p,q,d₁,d₂,d₃,e₁,e₂,e₃,mid,_,hstep,hD,hE,hL,hR,hV,hword,hmid,huN,_⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev a A ha hA L u R huMax K hu hlo hhi
  rw [hstep.trans hB.symm] at hword
  have hframe : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL,hR,List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp huMax).2.1
  have h16 : 15 * a.toWord.length ≤ u.length := (Nat.mul_le_mul_right _ (Nat.le_succ 15)).trans hlo
  obtain ⟨Q,v₁,v₂,Qtail,root,F,hQMax,hroot,hFrac,hLen,hCap,_,hShort,_,_,_⟩ :=
    exists_bounded_maximal_complement_prolongation
      m n hm hn hbound r hr hprev A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE
      u mid hframe hword huN rfl hV h16 hmid
  have hTarget : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) u
      (e₂.toWord ++ q.toWord) := by simpa only [hL,hR] using huMax
  have hBefore := left_corresponding_occurrence_start_lt_complement
      m n hm hn hbound r hr hprev A B a V p q d₁ d₂ d₃ e₁ e₂ e₃ b root
      hA ha hb hroot hD hE u mid P z S Q v₁ v₂ Qtail J F
      hframe hword hTarget hzMax huN hz rfl hV hlo hmid hObs
      hQMax hFrac hLen (by simpa only [← hL] using hord) hCap hShort (M,v,T) hvMax hprefix
  have hOld : A.toWord = p.toWord ++ (d₁.toWord ++ u ++ e₂.toWord ++ q.toWord) := by
    simpa only [List.append_assoc] using hframe
  have hNew : B.toWord = p.toWord ++ (d₃.toWord ++ mid ++ e₃.toWord ++ q.toWord) := by
    simpa only [List.append_assoc] using hword
  have hNear (hin : P.length + z.length < p.toWord.length) : z.length = v.length :=
    bare_body_lengths_eq_of_end_in_common_prefix hm hn hbound hprev A B p.toWord _ _
      P z S M v T hOld hNew hzMax hvMax hprefix hin
  have hReach : max M.length p.toWord.length ≤ M.length + z.length := by
    rw [hprefix]
    exact max_le (Nat.le_add_right _ _) (Nat.le_of_not_gt (fun hin =>
      (ne_of_lt ((Nat.le_add_right _ _).trans_lt hGrow)) (hNear hin)))
  have hCapPos : Q.length ≤ p.toWord.length + d₃.toWord.length := by
    have h := congrArg List.length hCap
    simp only [List.length_append] at h
    rw [h]
    exact Nat.le_add_right _ _
  obtain ⟨o,hObsEnd,hRootPort,hO,hBudget,hPosition⟩ :=
    exists_overlap_of_large_shrink_at_free_cut hm hn hbound hr hprev B d₃ c p.toWord
      (mid ++ e₃.toWord ++ q.toWord) M v T Q (v₁ ++ mid ++ v₂) Qtail
      (by simpa only [List.append_assoc] using hword) hD.free.2.2 hvMax hQMax hc H hv
      hBefore hCapPos z.length hReach hGrow
  have hFine := IsMaximalRankOccurrence.end_lt_start_add_fine_wilf hm hn hbound hr hprev
    B M v T Q (v₁ ++ mid ++ v₂) Qtail hvMax hQMax c root hc hroot H F hv hFrac hBefore
  rw [hPosition,hLen] at hFine
  have hShortPeriod : a.toWord.length < 15 * c.toWord.length := by
    apply lt_of_not_ge
    intro hLong
    have h := IsMaximalRankOccurrence.end_lt_start_add_of_long_neighbour_period hm hn hbound hr
        hprev
      B M v T Q (v₁ ++ mid ++ v₂) Qtail hvMax hQMax c root hc hroot H F hv hFrac hBefore
      (hLen.symm ▸ hLong)
    rw [hPosition] at h
    exact (not_lt_of_ge hO.le) (Nat.lt_of_add_lt_add_left h)
  have hPortPeriod := (hasPeriod_flatten_replicate root.toWord F).infix
    (hRootPort.isInfix.trans hFrac.isInfix)
  rw [hLen] at hPortPeriod
  exact ⟨o,hObsEnd,hPortPeriod,hO,hShortPeriod,
    (Nat.lt_of_add_lt_add_left hFine).trans_le (Nat.sub_le _ _),hBudget⟩

end
end BurnsideX.Proof
