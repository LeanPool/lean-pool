/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementNeighbourOrder
public import LeanPool.BurnsideX.Proof.Turns.ComplementObserverCore
public import LeanPool.BurnsideX.Proof.Turns.ObserverInitialization
public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness

/-! # Constructing the actual complementary observer at the target-first corner -/


@[expose] public section
namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Processing an original μ-bounded label constructs its actual inverse
side as an observer of all remaining labels. Its order comes from the same
Type-2 diagram as its inverse formula; intermediate long labels then prove
all nonedge isolation. No observer existence or upper bound is assumed. -/
theorem exists_initial_complement_observer {ι : Type*} [LinearOrder ι] [Fintype ι]
    (m n : ℕ) (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ s, s ≤ r - 1 → RankCoreHypotheses m n s triangles)
    {E : ι → ι → Prop} [DecidableRel E] (hE : ∀ i j, E i j ↔ i ⋖ j ∨ j ⋖ i)
    {lengths : ι → ℕ} {cores : ι → List (Fin m × Bool)}
    {coreRoots : ι → FreeGroup (Fin m)} {A B : FreeGroup (Fin m)}
    {occ : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool)}
    {roots : ι → FreeGroup (Fin m)} {leftCaps rightCaps : ι → List (Fin m × Bool)}
    (h : RankTurnFamilyHypotheses m n r E Finset.univ lengths cores coreRoots A occ roots leftCaps
        rightCaps)
    (hlong : ∀ k, 78 * lengths k ≤ (occ k).2.1.length) (j : ι)
    (hupper : (occ j).2.1.length ≤ (n - 122) * lengths j)
    (hB : B = rankCanonicalForm n (r - 1)
      (FreeGroup.mk (occ j).1 * (roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1 * FreeGroup.mk
          (occ j).2.2))
    (nextOcc : ι → List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (nextRoots : ι → FreeGroup (Fin m)) (nextLeft nextRight : ι → List (Fin m × Bool))
    (hnew : RankTurnFamilyHypotheses m n r E (Finset.univ.erase j) lengths cores coreRoots
      B nextOcc nextRoots nextLeft nextRight)
    (htransport : ∀ k ∈ Finset.univ.erase j,
      RankTurnOccurrenceTransportHypotheses m n r E j k (lengths k) B
        (occ k) (roots k) (cores k) (leftCaps k) (rightCaps k)
        (nextOcc k) (nextRoots k) (nextLeft k) (nextRight k)) :
    ∃ observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool),
    ∃ root : FreeGroup (Fin m), ∃ core : List (Fin m × Bool),
    ∃ coreRoot : FreeGroup (Fin m), ∃ P Q : List (Fin m × Bool),
      RankTurnObserverHypotheses m n r E (Finset.univ.erase j) (lengths j)
        core coreRoot B nextOcc j observer root P Q ∧
      A = rankCanonicalForm n (r - 1)
        (FreeGroup.mk observer.1 * (root ^ n)⁻¹ * FreeGroup.mk observer.2.1 * FreeGroup.mk
            observer.2.2) ∧
      root.toWord.length = lengths j ∧
      ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
        RankComplementDiagramHypotheses m n r (occ j).1
          ((roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1).toWord
          B p d₁ d₂ d₃ e root middle tail observer (roots j).toWord.length := by
  classical
  have hj : j ∈ (Finset.univ : Finset ι) := Finset.mem_univ j
  obtain ⟨K, hu⟩ := h.fractional j hj
  have hupper46 : (occ j).2.1.length ≤ (n - 46) * (roots j).toWord.length := by
    rw [h.period_length j hj]
    exact hupper.trans (Nat.mul_le_mul_right (lengths j) (by omega))
  obtain ⟨B₀, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', _, hforward, hD, hEtri,
    hL, hR, hVword, hwordB, hvlong, huN, hbudget⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev (roots j) A
      (h.relator j hj) h.canonical (occ j).1 (occ j).2.1 (occ j).2.2
      (h.maximal j hj) K hu (h.sixteen_periods hj) hupper46
  have hB₀ : B₀ = B := hforward.trans hB.symm
  rw [hB₀] at hwordB
  have hframeA : A.toWord = p.toWord ++ d₁.toWord ++ (occ j).2.1 ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A (occ j).1 (occ j).2.1 (occ j).2.2).mp (h.maximal j
          hj)).2.1
  have hmaxTarget : IsMaximalRankOccurrence n r A (p.toWord ++ d₁.toWord) (occ j).2.1 (e₂.toWord
      ++ q.toWord) := by
    simpa only [hL, hR] using h.maximal j hj
  obtain ⟨M, v₁, v₂, T, b, J, hmax, hb, hperiod, hblen, hcapLeft, hcapRight,
    hshortLeft, hshortRight, _, _⟩ := exists_bounded_maximal_complement_prolongation
      m n hm hn hbound r hr hprev A B (roots j) ((roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1)
      p q d₁ d₂ d₃ e₁ e₂ e₃ h.canonical (h.relator j hj) hD hEtri (occ j).2.1 v'
      hframeA hwordB huN rfl hVword (by have := h.sixteen_periods hj; omega) hvlong
  have hinverse := canonicalForm_inverse_of_long_complement m n hm hn hbound r hr hprev
    A (roots j) ((roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1) p q d₁ d₂ d₃ e₁ e₂ e₃ b
    h.canonical (h.relator j hj) hb hD hEtri (occ j).2.1 v' M v₁ v₂ T J hframeA huN rfl
      hVword hvlong hperiod hcapLeft hcapRight
  have hbudgetFull : (n - 30) * lengths j < (occ j).2.1.length + (v₁ ++ v' ++ v₂).length := by
    rw [← h.period_length j hj]
    simp only [List.length_append]
    omega
  let d := lengths j
  have hsum : n - 30 = n - 122 + 92 :=
    (Nat.sub_eq_iff_eq_add ((Nat.le_add_right 30 461).trans hbound)).2
      (by
        rw [Nat.add_assoc, show 92 + 30 = 122 from rfl,
          Nat.sub_add_cancel ((Nat.le_add_right 122 369).trans hbound)])
  have hsplit : (n - 30) * d = (n - 122) * d + 92 * d := by
    rw [← Nat.add_mul, ← hsum]
  have hlong92 : 92 * d < (v₁ ++ v' ++ v₂).length :=
    lt_of_add_lt_add_left (calc
      (n - 122) * d + 92 * d = (n - 30) * d := hsplit.symm
      _ < (occ j).2.1.length + (v₁ ++ v' ++ v₂).length := hbudgetFull
      _ ≤ (n - 122) * d + (v₁ ++ v' ++ v₂).length := Nat.add_le_add_right hupper _)
  have hrootlen : b.toWord.length = lengths j := hblen.trans (h.period_length j hj)
  obtain ⟨P, core, Q, coreRoot, hdecomp, hP, hQ, hcoreRel, hcoreLen, hcorePeriod, hcoreLong⟩ :=
    exists_rank_occurrence_protected_core m n hm hn hbound r hr hprev b hb
      (v₁ ++ v' ++ v₂) J hperiod (hrootlen.symm ▸ (Nat.mul_le_mul_right d (Nat.le_add_right 78
          14)).trans hlong92.le)
  have hactiveLong : ∀ k ∈ Finset.univ.erase j,
      47 * (nextRoots k).toWord.length ≤ (nextOcc k).2.1.length := by
    intro k hk
    have hchange := (htransport k hk).length_lower_change
    have hold := hlong k
    rw [hnew.period_length k hk]
    omega
  have hleft : ∀ k ∈ Finset.univ.erase j, k < j → (nextOcc k).1.length < M.length := by
    intro k hk hkj
    have hkAll : k ∈ (Finset.univ : Finset ι) := Finset.mem_univ k
    obtain ⟨Kk, hpk⟩ := h.fractional k hkAll
    exact left_corresponding_occurrence_start_lt_complement m n hm hn hbound r hr hprev
      A B (roots j) ((roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1)
      p q d₁ d₂ d₃ e₁ e₂ e₃ (roots k) b h.canonical (h.relator j hj) (h.relator k hkAll) hb hD hEtri
      (occ j).2.1 v' (occ k).1 (occ k).2.1 (occ k).2.2 M v₁ v₂ T Kk J
      hframeA hwordB hmaxTarget (h.maximal k hkAll) huN hpk rfl hVword
      (h.sixteen_periods hj) hvlong
      (by rw [h.period_length k hkAll]; have := hlong k; omega)
      hmax hperiod hblen (by simpa only [← hL] using h.ordered k hkAll j hj hkj)
      hcapLeft hshortLeft (nextOcc k) (hnew.maximal k hk) ((htransport k hk).before_context hkj).1
  have hright : ∀ k ∈ Finset.univ.erase j, j < k → M.length < (nextOcc k).1.length := by
    intro k hk hjk
    have hkAll : k ∈ (Finset.univ : Finset ι) := Finset.mem_univ k
    obtain ⟨Kk, hpk⟩ := h.fractional k hkAll
    exact complement_start_lt_right_corresponding_occurrence m n hm hn hbound r hr hprev
      A B (roots j) ((roots j ^ n)⁻¹ * FreeGroup.mk (occ j).2.1)
      p q d₁ d₂ d₃ e₁ e₂ e₃ (roots k) b h.canonical (h.relator j hj) (h.relator k hkAll) hb hD hEtri
      (occ j).2.1 v' (occ k).1 (occ k).2.1 (occ k).2.2 M v₁ v₂ T Kk J
      hframeA hwordB hmaxTarget (h.maximal k hkAll) huN hpk rfl hVword
      (h.sixteen_periods hj) hvlong
      (by rw [h.period_length k hkAll]; have := hlong k; omega)
      hmax hperiod hblen (by simpa only [← hL] using h.ordered j hj k hkAll hjk)
      hcapRight hshortRight (nextOcc k) (hnew.maximal k hk) ((htransport k hk).after_context hjk).1
  have hcapLen := congrArg List.length hcapLeft
  simp only [List.length_append] at hcapLen
  refine ⟨(M, v₁ ++ v' ++ v₂, T), b, core, coreRoot, P, Q, ?_, hinverse.symm, hrootlen,
    p, d₁, d₂, d₃, e₁, v', e₃.toWord ++ q.toWord, ?_⟩
  · apply rank_turn_observer_of_complete_family m n hm hn hbound r hr hprev hE hnew j
      (Finset.notMem_erase j Finset.univ)
      (fun k hne => Finset.mem_erase.mpr ⟨hne, Finset.mem_univ k⟩)
      (lengths j) core coreRoot (M, v₁ ++ v' ++ v₂, T) b P Q hmax hb ⟨J, hperiod⟩ hrootlen
      hcoreRel (hcoreLen.trans hrootlen) hcorePeriod
      (by simpa only [hrootlen] using hcoreLong) hdecomp
      (by rw [hP, hrootlen]) (by rw [hQ, hrootlen]) hactiveLong hleft hright
  · exact {
      triangle := hD
      free_right := hEtri.free.1
      left := hL
      raw := hVword
      word := by simpa only [List.append_assoc] using hwordB
      maximal := hmax
      relator := hb
      fractional := ⟨J, hperiod⟩
      period_length := hblen
      contains_start := by dsimp only; omega
      contains_end := by dsimp only; simp only [List.length_append]; omega }

end BurnsideX.Proof
