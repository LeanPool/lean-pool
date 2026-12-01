/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.SuffixComplementCut
public import LeanPool.BurnsideX.Proof.Turns.SuffixPhaseGeneral
public import LeanPool.BurnsideX.Proof.Turns.ComplementDiagramBudgets
public import LeanPool.BurnsideX.Proof.Turns.FamilyTransportUniqueness

/-! # Actual complement diagrams survive a turn to the target's left -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- A target to the right of an active turn retains its right context and
endpoint period. Reflecting the actual complement diagrams identifies the
prescribed transported observer with the current maximal complement. -/
theorem exists_rank_complement_diagram_after_left_turn {ι : Type*} [LinearOrder ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ k, k ≤ r - 1 → RankCoreHypotheses m n k triangles)
    {E : ι → ι → Prop} {i j : ι} (hij : i < j)
    (A B C D a : FreeGroup (Fin m))
    (hA : A ∈ canonicalWords n (r - 1)) (hC : C ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R))
    (targetCore targetLeft targetRight : List (Fin m × Bool))
    (hdecomp : u = targetLeft ++ targetCore ++ targetRight)
    (hcoreLong : 16 * a.toWord.length ≤ targetCore.length)
    (newTarget : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (newTargetRoot : FreeGroup (Fin m)) (newTargetLeft newTargetRight : List (Fin m × Bool))
    (hTarget : RankTurnOccurrenceTransportHypotheses m n r E i j a.toWord.length C
      (L, u, R) a targetCore targetLeft targetRight
      newTarget newTargetRoot newTargetLeft newTargetRight)
    (hnewLo : 16 * a.toWord.length ≤ newTarget.2.1.length)
    (hnewHi : newTarget.2.1.length ≤ (n - 46) * a.toWord.length)
    (hD : D = rankCanonicalForm n (r - 1)
      (FreeGroup.mk newTarget.1 * (newTargetRoot ^ n)⁻¹ *
        FreeGroup.mk newTarget.2.1 * FreeGroup.mk newTarget.2.2))
    (oldP oldD₁ oldD₂ oldD₃ oldE oldRoot : FreeGroup (Fin m))
    (oldMiddle oldTail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (hOld : RankComplementDiagramHypotheses m n r L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B oldP oldD₁ oldD₂ oldD₃ oldE oldRoot oldMiddle oldTail observer a.toWord.length)
    (observerCore observerLeft observerRight : List (Fin m × Bool))
    (newObserver : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (newObserverRoot : FreeGroup (Fin m)) (newObserverLeft newObserverRight : List (Fin m × Bool))
    (hObserver : RankTurnOccurrenceTransportHypotheses m n r E i j a.toWord.length D
      observer oldRoot observerCore observerLeft observerRight
      newObserver newObserverRoot newObserverLeft newObserverRight) :
    ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n r newTarget.1
        ((newTargetRoot ^ n)⁻¹ * FreeGroup.mk newTarget.2.1).toWord
        D p d₁ d₂ d₃ e newObserverRoot middle tail newObserver a.toWord.length ∧
      (n - 30) * a.toWord.length < newTarget.2.1.length + newObserver.2.1.length ∧
      newTarget.2.1.length + newObserver.2.1.length < (n + 30) * a.toWord.length := by
  have hnewR : newTarget.2.2 = R := (hTarget.after_context hij).1
  have hnewMax : IsMaximalRankOccurrence n r C newTarget.1 newTarget.2.1 R := by
    simpa only [hnewR] using hTarget.maximal
  obtain ⟨J, hnewPeriod⟩ := hTarget.fractional
  have hnewLo' : 16 * newTargetRoot.toWord.length ≤ newTarget.2.1.length := by
    simpa only [hTarget.period_length] using hnewLo
  have hnewHi' : newTarget.2.1.length ≤ (n - 46) * newTargetRoot.toWord.length := by
    simpa only [hTarget.period_length] using hnewHi
  have hphase : (FreeGroup.mk u)⁻¹ * a⁻¹ * FreeGroup.mk u =
      (FreeGroup.mk newTarget.2.1)⁻¹ * newTargetRoot⁻¹ * FreeGroup.mk newTarget.2.1 := by
    have hxOld : targetCore ++ targetRight <:+ u :=
      ⟨targetLeft, by simpa only [List.append_assoc] using hdecomp.symm⟩
    have hxNew : targetCore ++ targetRight <:+ newTarget.2.1 :=
      ⟨newTargetLeft, by
        simpa only [(hTarget.after_context hij).2, List.append_assoc] using
            hTarget.core_decomposition.symm⟩
    have hconj := conjugated_rank_powers_eq_of_common_long_suffix m n hm hn hbound r hr hprev
      a newTargetRoot ha hTarget.relator u newTarget.2.1 (targetCore ++ targetRight)
      K J hu hnewPeriod hxOld hxNew (by simp only [List.length_append]; omega) 1
    simpa only [pow_one, mul_inv_rev, inv_inv, mul_assoc] using congrArg Inv.inv hconj
  have hD' : D = rankCanonicalForm n (r - 1)
      (FreeGroup.mk newTarget.1 * (newTargetRoot ^ n)⁻¹ *
        FreeGroup.mk newTarget.2.1 * FreeGroup.mk R) := by
    simpa only [hnewR] using hD
  obtain ⟨D₀, p, q, d₁, d₂, d₃, e₁, e₂, e₃, middle, _, hforward, htriangle, hE,
      hL, hR, hraw, hword, hmiddleLong, huN, _⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev newTargetRoot C hTarget.relator hC
      newTarget.1 newTarget.2.1 R hnewMax J hnewPeriod hnewLo' hnewHi'
  have hD₀ : D₀ = D := hforward.trans hD'.symm
  rw [hD₀] at hword
  have hframe : C.toWord =
      p.toWord ++ d₁.toWord ++ newTarget.2.1 ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r C newTarget.1 newTarget.2.1 R).mp hnewMax).2.1
  obtain ⟨M, v₁, v₂, T, b, H, hmaxFresh, hb, hperiodFresh, hblen, hcapL, _, _, _, _, _⟩ :=
    exists_bounded_maximal_complement_prolongation m n hm hn hbound r hr hprev
      C D newTargetRoot ((newTargetRoot ^ n)⁻¹ * FreeGroup.mk newTarget.2.1) p q d₁ d₂ d₃ e₁ e₂ e₃
      hC hTarget.relator htriangle hE newTarget.2.1 middle hframe hword huN rfl hraw
      ((Nat.mul_le_mul_right newTargetRoot.toWord.length (by omega : 15 ≤ 16)).trans hnewLo')
          hmiddleLong
  let fresh := (M, v₁ ++ middle ++ v₂, T)
  have hcapLen := congrArg List.length hcapL
  simp only [List.length_append] at hcapLen
  have hFresh : RankComplementDiagramHypotheses m n r newTarget.1
      ((newTargetRoot ^ n)⁻¹ * FreeGroup.mk newTarget.2.1).toWord D p d₁ d₂ d₃ e₁ b
      middle (e₃.toWord ++ q.toWord) fresh newTargetRoot.toWord.length := {
    triangle := htriangle
    free_right := hE.free.1
    left := hL
    raw := hraw
    word := by simpa only [List.append_assoc] using hword
    maximal := hmaxFresh
    relator := hb
    fractional := ⟨H, hperiodFresh⟩
    period_length := hblen
    contains_start := by dsimp only [fresh]; omega
    contains_end := by dsimp only [fresh]; simp only [List.length_append]; omega }
  have hright : observer.2.2 = fresh.2.2 :=
    rank_complement_right_context_eq_of_common_right_context m n hm hn hbound r hr hprev
      (fun t => if t then newTargetRoot else a)
      (fun t => if t then C else A) (fun t => if t then D else B)
      (by intro t; cases t with | false => exact ha | true => exact hTarget.relator)
      (by intro t; cases t with | false => exact hA | true => exact hC)
      (fun t => if t then newTarget.1 else L) (fun t => if t then newTarget.2.1 else u) R
      (by intro t; cases t with | false => exact hmax | true => exact hnewMax)
      (fun t => if t then J else K)
      (by intro t; cases t with | false => exact hu | true => exact hnewPeriod)
      (by intro t; cases t with | false => exact hlo | true => exact hnewLo')
      (by intro t; cases t with | false => exact hhi | true => exact hnewHi') hphase
      (by intro t; cases t with | false => exact hB | true => exact hD')
      (fun t => if t then p else oldP) (fun t => if t then d₁ else oldD₁)
      (fun t => if t then d₂ else oldD₂) (fun t => if t then d₃ else oldD₃)
      (fun t => if t then e₁ else oldE) (fun t => if t then b else oldRoot)
      (fun t => if t then middle else oldMiddle) (fun t => if t then e₃.toWord ++ q.toWord else
          oldTail)
      (fun t => if t then fresh else observer)
      (by intro t; cases t with | false => exact hOld | true => exact hFresh)
  have hsame : newObserver = fresh :=
    maximalRankOccurrence_suffixLength_injOn n r D hObserver.maximal hFresh.maximal (by
      change newObserver.2.2.length = fresh.2.2.length
      rw [(hObserver.after_context hij).1, hright])
  obtain ⟨I, hperiodNew⟩ := hObserver.fractional
  have hlongFresh : 16 * b.toWord.length ≤ fresh.2.1.length := by
    rw [hblen]
    dsimp only [fresh]
    simp only [List.length_append]
    omega
  have hroot : newObserverRoot = b :=
    (eq_of_aligned_rank_periods_long n r (by omega) hr b newObserverRoot hb hObserver.relator
      fresh.2.1 H I hperiodFresh (by simpa only [hsame] using hperiodNew) hlongFresh).symm
  have hResult : RankComplementDiagramHypotheses m n r newTarget.1
      ((newTargetRoot ^ n)⁻¹ * FreeGroup.mk newTarget.2.1).toWord
      D p d₁ d₂ d₃ e₁ newObserverRoot middle (e₃.toWord ++ q.toWord) newObserver a.toWord.length
          := by
    simpa only [hsame, hroot, hTarget.period_length] using hFresh
  have hbudgets := rank_complement_diagram_budgets m n hm hn hbound r hr hprev
    C D newTargetRoot hC hTarget.relator newTarget.1 newTarget.2.1 R J hnewMax hnewPeriod hnewLo'
        hnewHi' hD'
    p d₁ d₂ d₃ e₁ b middle (e₃.toWord ++ q.toWord) fresh hFresh
  refine ⟨p, d₁, d₂, d₃, e₁, middle, e₃.toWord ++ q.toWord, hResult, ?_, ?_⟩
  · simpa only [hsame, hTarget.period_length] using hbudgets.1
  · simpa only [hsame, hTarget.period_length] using hbudgets.2

end BurnsideX.Proof
