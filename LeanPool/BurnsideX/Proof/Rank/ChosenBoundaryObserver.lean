/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.GeometryWinnerFrameInterface

/-! # Retain a chosen boundary tuple at its actual signed observer -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The supplied boundary keeps its own two selected triangles. Only its
maximal observer is identified with the stored signed observer. No equality
of independently chosen correcting tuples is asserted. -/
theorem RankChosenTurnBoundaryHypotheses.exists_diagram_at_observer_with_right_triangle
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (B a P Q : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (h : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s B L u R a P Q)
    (hB : B ∈ canonicalWords n (s - 1)) (ha : a ^ n ∈ relators n s)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hupper : u.length ≤ (n - 46) * a.toWord.length)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : FreeGroup (Fin m))
    (hOld : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n s L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B p d₁ d₂ d₃ e root middle tail observer a.toWord.length) :
    ∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
      R = e₂.toWord ++ Q.toWord ∧ IsCanonicalTriangle n (s - 1) e₁ e₂ e₃ ∧
      RankComplementDiagramHypotheses m n s L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B P d₁ d₂ d₃ e₁ root middle (e₃.toWord ++ Q.toWord) observer a.toWord.length ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s -
          1) ∧
        triangles (s - 1) H K = (p, q, X, d₁, d₂, d₃)) ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s -
          1) ∧
        triangles (s - 1) H K = (p, q, X, e₁, e₂, e₃)) := by
  obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hD, hE, _hShape,
    hL, hR, hraw, hword, hDselected, hEselected⟩ := h.diagram
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  have hcyclic := (root_properties_of_pow_mem_relators n s (by omega) (by omega) a ha).2
  obtain ⟨hVprefix, hVlength⟩ := complement_prefix_and_length a hcyclic n u K hu
    (hupper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))) V rfl
  have hsplit : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * a.toWord.length ≤ V.toWord.length := by omega
  have hainv : a⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) (by omega) hprev (a ^ n) ha
  have hDsub : d₂.toWord <:+: V.toWord :=
    ⟨[], middle ++ e₁.toWord, by simpa only [V, List.nil_append, List.append_assoc] using hraw.symm⟩
  have hEsub : e₁.toWord <:+: V.toWord :=
    ⟨d₂.toWord ++ middle, [], by simpa only [V, List.append_nil] using hraw.symm⟩
  have hDshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s (by omega) hprev a⁻¹ d₂ hainv 15 n hD.free.2.1
      d₂.toWord (List.infix_refl _) (hDsub.trans hVprefix.isInfix)
  have hEshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound s (by omega) hprev a⁻¹ e₁ hainv 15 n hE.free.1
      e₁.toWord (List.infix_refl _) (hEsub.trans hVprefix.isInfix)
  simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hDshort hEshort
  have hrawLength := congrArg List.length hraw
  change V.toWord.length = (d₂.toWord ++ middle ++ e₁.toWord).length at hrawLength
  simp only [List.length_append] at hrawLength
  have hmiddleLong : 16 * a.toWord.length ≤ middle.length := by omega
  have hmiddleSub : middle <:+: V.toWord := ⟨d₂.toWord, e₁.toWord, hraw.symm⟩
  obtain ⟨c, J, hc, hclen, hperiod⟩ := exists_aligned_rank_period
    m n hm hn hbound s (by omega) hprev a⁻¹ hainv middle n (hmiddleSub.trans hVprefix.isInfix)
  have hclen' : c.toWord.length = a.toWord.length := by
    simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hclen
  have hseed : B.toWord = (P.toWord ++ d₃.toWord) ++ middle ++ (e₃.toWord ++ Q.toWord) := by
    simpa only [List.append_assoc] using hword
  obtain ⟨M, w, S, b, I, hmax, hb, hperiod', hblen, hstart, hend, _⟩ :=
    exists_maximalRankOccurrence_containing_same_period_length m n hm hn hbound s (by omega)
      hprev B (P.toWord ++ d₃.toWord) middle (e₃.toWord ++ Q.toWord) hseed c hc J hperiod
        (by simpa only [hclen'] using hmiddleLong)
  have hFresh : RankComplementDiagramHypotheses m n s L V.toWord B P d₁ d₂ d₃ e₁ b middle
      (e₃.toWord ++ Q.toWord) (M, w, S) a.toWord.length := {
    triangle := hD
    free_right := hE.free.1
    left := hL
    raw := hraw
    word := by simpa only [List.append_assoc] using hword
    maximal := hmax
    relator := hb
    fractional := ⟨I, hperiod'⟩
    period_length := hblen.trans hclen'
    contains_start := by simpa only [List.length_append] using hstart
    contains_end := by simpa only [List.length_append] using hend }
  obtain ⟨p₀, f₁, f₂, f₃, e₀, middle₀, tail₀, hOldDiagram⟩ := hOld
  obtain ⟨hsame, hrootSame⟩ := rank_complement_witness_data_eq m n hm hn hbound s (by omega)
    hprev a⁻¹ hainv L V.toWord n
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVprefix)
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVlong) B hB
    P d₁ d₂ d₃ e₁ b p₀ f₁ f₂ f₃ e₀ root middle (e₃.toWord ++ Q.toWord) middle₀ tail₀
    (M, w, S) observer
    (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hFresh)
    (by simpa only [V, FreeGroup.toWord_inv, FreeGroup.invRev_length] using hOldDiagram)
  exact ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hR, hE,
    by simpa only [V, hsame, hrootSame] using hFresh, hDselected, hEselected⟩

/-- The already checked all-rank entry keeps its exact statement. -/
theorem RankChosenTurnBoundaryHypotheses.exists_diagram_at_observer_of_rank_ge_two
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 2 ≤ s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (B a P Q : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (h : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n s B L u R a P Q)
    (hB : B ∈ canonicalWords n (s - 1)) (ha : a ^ n ∈ relators n s)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hupper : u.length ≤ (n - 46) * a.toWord.length)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : FreeGroup (Fin m))
    (hOld : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n s L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B p d₁ d₂ d₃ e root middle tail observer a.toWord.length) :
    ∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
      R = e₂.toWord ++ Q.toWord ∧
      RankComplementDiagramHypotheses m n s L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B P d₁ d₂ d₃ e₁ root middle (e₃.toWord ++ Q.toWord) observer a.toWord.length ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s -
          1) ∧
        triangles (s - 1) H K = (p, q, X, d₁, d₂, d₃)) ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n (s - 1) ∧ K ∈ canonicalWords n (s -
          1) ∧
        triangles (s - 1) H K = (p, q, X, e₁, e₂, e₃)) := by
  obtain ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hR, _hE, hDiagram, hDselected, hEselected⟩ :=
    RankChosenTurnBoundaryHypotheses.exists_diagram_at_observer_with_right_triangle
      hm hn hbound hs hprev B a P Q L u R h hB ha K hu hupper observer root hOld
  exact ⟨d₁, d₂, d₃, e₁, e₂, e₃, middle, hR, hDiagram, hDselected, hEselected⟩

/-- The actual source word bounds the left prolongation for the supplied
diagram. Its cut and correcting triangle are kept unchanged. -/
theorem RankComplementDiagramHypotheses.exists_short_left_cap_of_source
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B a p d₁ d₂ d₃ e root : FreeGroup (Fin m))
    (L u R middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h : RankComplementDiagramHypotheses m n s L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p d₁ d₂ d₃ e root middle tail observer a.toWord.length)
    (hA : A ∈ canonicalWords n (s - 1)) (hword : A.toWord = L ++ u ++ R)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlower : 15 * a.toWord.length ≤ u.length)
    (hupper : u.length ≤ (n - 46) * a.toWord.length) :
    ∃ capLeft : List (Fin m × Bool),
      p.toWord ++ d₃.toWord = observer.1 ++ capLeft ∧
        capLeft.length < 15 * a.toWord.length := by
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  have hsize : u.length ≤ n * a.toWord.length :=
    hupper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  have huN : u <+: (List.replicate n a.toWord).flatten :=
    List.prefix_of_prefix_length_le
      (hu.trans (flatten_replicate_prefix _ (show K ≤ K + n by omega)))
      (flatten_replicate_prefix _ (show n ≤ K + n by omega))
      (by simpa only [PowerRemainder.length_flatten_replicate] using hsize)
  have hcyclic := (root_properties_of_pow_mem_relators n s (by omega) hs a ha).2
  obtain ⟨hVprefix, hVlength⟩ := complement_prefix_and_length a hcyclic n u K hu hsize V rfl
  have hsplit : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * a.toWord.length ≤ V.toWord.length := by omega
  have hainv : a⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) hs hprev (a ^ n) ha
  obtain ⟨x, hx, _hRawPrefix, hxLong, _hOutputPrefix, _hPrefixClass⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound s hs hprev
      a⁻¹ hainv L V.toWord n
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVprefix)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVlong)
      B p d₁ d₂ d₃ e root middle tail observer (by simpa only [V,
        FreeGroup.toWord_inv, FreeGroup.invRev_length] using h)
  have hMidLong : a.toWord.length ≤ middle.length := by
    have := hx.length_le
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hxLong
    omega
  have hseed : B.toWord = (p.toWord ++ d₃.toWord) ++ middle ++ tail := by
    simpa only [List.append_assoc] using h.word
  have hmaxword := ((isMaximalRankOccurrence_iff n s B observer.1 observer.2.1
    observer.2.2).mp h.maximal).2.1
  obtain ⟨capLeft, capRight, hleft, _hright, hwhole⟩ :=
    exists_pieces_of_literal_interval_containment B.toWord (p.toWord ++ d₃.toWord)
      middle tail observer.1 observer.2.1 observer.2.2 hseed hmaxword
      (by simpa only [List.length_append] using h.contains_start)
      (by simpa only [List.length_append] using h.contains_end)
  obtain ⟨J, hperiod⟩ := h.fractional
  have hperiodAll : List.HasPeriod (capLeft ++ middle ++ capRight) a.toWord.length := by
    have hp := (hasPeriod_flatten_replicate root.toWord J).infix hperiod.isInfix
    simpa only [hwhole, h.period_length] using hp
  have hperiodLeft : List.HasPeriod (capLeft ++ middle) a.toWord.length :=
    hperiodAll.infix ⟨[], capRight, by simp only [List.nil_append]⟩
  have hcapPeriod : capLeft <:+: (List.replicate J root.toWord).flatten := by
    apply List.IsInfix.trans _ hperiod.isInfix
    rw [hwhole]
    exact ⟨[], middle ++ capRight, by simp only [List.nil_append, List.append_assoc]⟩
  have hSource : A.toWord = p.toWord ++ d₁.toWord ++ u ++ R := by
    simpa only [h.left, List.append_assoc] using hword
  refine ⟨capLeft, hleft, ?_⟩
  exact left_prolongation_length_lt_fifteen m n hm hn hbound s hs hprev
    A a root V d₁ d₂ d₃ hA ha h.relator h.period_length h.triangle
    p.toWord u R middle e.toWord capLeft hSource huN rfl h.raw hlower hMidLong
    hperiodLeft ⟨observer.1, hleft.symm⟩ J hcapPeriod

/-- The same supplied right triangle bounds its actual right cap. -/
theorem RankComplementDiagramHypotheses.exists_short_right_cap_of_source
    {m n s : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (hs : 0 < s)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ s - 1 → RankCoreHypotheses m n i triangles)
    (A B a p d₁ d₂ d₃ e e₂ e₃ Q root : FreeGroup (Fin m))
    (L u R middle : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h : RankComplementDiagramHypotheses m n s L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
      B p d₁ d₂ d₃ e root middle (e₃.toWord ++ Q.toWord) observer a.toWord.length)
    (hE : IsCanonicalTriangle n (s - 1) e e₂ e₃) (hR : R = e₂.toWord ++ Q.toWord)
    (hA : A ∈ canonicalWords n (s - 1)) (hword : A.toWord = L ++ u ++ R)
    (ha : a ^ n ∈ relators n s) (K : ℕ)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlower : 15 * a.toWord.length ≤ u.length)
    (hupper : u.length ≤ (n - 46) * a.toWord.length) :
    ∃ capRight : List (Fin m × Bool),
      e₃.toWord ++ Q.toWord = capRight ++ observer.2.2 ∧
        capRight.length < 15 * a.toWord.length := by
  let V := (a ^ n)⁻¹ * FreeGroup.mk u
  have hsize : u.length ≤ n * a.toWord.length :=
    hupper.trans (Nat.mul_le_mul_right _ (Nat.sub_le n 46))
  have huN : u <+: (List.replicate n a.toWord).flatten :=
    List.prefix_of_prefix_length_le
      (hu.trans (flatten_replicate_prefix _ (show K ≤ K + n by omega)))
      (flatten_replicate_prefix _ (show n ≤ K + n by omega))
      (by simpa only [PowerRemainder.length_flatten_replicate] using hsize)
  have hcyclic := (root_properties_of_pow_mem_relators n s (by omega) hs a ha).2
  obtain ⟨hVprefix, hVlength⟩ := complement_prefix_and_length a hcyclic n u K hu hsize V rfl
  have hsplit : n * a.toWord.length = (n - 46) * a.toWord.length + 46 * a.toWord.length := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show 46 ≤ n by omega)]
  have hVlong : 46 * a.toWord.length ≤ V.toWord.length := by omega
  have hainv : a⁻¹ ^ n ∈ relators n s := by
    simpa only [inv_pow] using relators_inv_of_core n s (by omega) hs hprev (a ^ n) ha
  obtain ⟨x, hx, _hRawPrefix, hxLong, _hOutputPrefix, _hPrefixClass⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound s hs hprev
      a⁻¹ hainv L V.toWord n
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVprefix)
      (by simpa only [FreeGroup.toWord_inv, FreeGroup.invRev_length] using hVlong)
      B p d₁ d₂ d₃ e root middle (e₃.toWord ++ Q.toWord) observer (by simpa only [V,
        FreeGroup.toWord_inv, FreeGroup.invRev_length] using h)
  have hMidLong : a.toWord.length ≤ middle.length := by
    have := hx.length_le
    simp only [FreeGroup.toWord_inv, FreeGroup.invRev_length] at hxLong
    omega
  have hseed : B.toWord = (p.toWord ++ d₃.toWord) ++ middle ++ (e₃.toWord ++ Q.toWord) := by
    simpa only [List.append_assoc] using h.word
  have hmaxword := ((isMaximalRankOccurrence_iff n s B observer.1 observer.2.1
    observer.2.2).mp h.maximal).2.1
  obtain ⟨capLeft, capRight, _hleft, hright, hwhole⟩ :=
    exists_pieces_of_literal_interval_containment B.toWord (p.toWord ++ d₃.toWord)
      middle (e₃.toWord ++ Q.toWord) observer.1 observer.2.1 observer.2.2 hseed hmaxword
      (by simpa only [List.length_append] using h.contains_start)
      (by simpa only [List.length_append] using h.contains_end)
  obtain ⟨J, hperiod⟩ := h.fractional
  have hperiodAll : List.HasPeriod (capLeft ++ middle ++ capRight) a.toWord.length := by
    have hp := (hasPeriod_flatten_replicate root.toWord J).infix hperiod.isInfix
    simpa only [hwhole, h.period_length] using hp
  have hperiodRight : List.HasPeriod (middle ++ capRight) a.toWord.length :=
    hperiodAll.infix ⟨capLeft, [], by simp only [List.append_nil, List.append_assoc]⟩
  have hcapPeriod : capRight <:+: (List.replicate J root.toWord).flatten := by
    apply List.IsInfix.trans _ hperiod.isInfix
    rw [hwhole]
    exact ⟨capLeft ++ middle, [], by simp only [List.append_nil]⟩
  have hSource : A.toWord = L ++ u ++ e₂.toWord ++ Q.toWord := by
    simpa only [hR, List.append_assoc] using hword
  refine ⟨capRight, hright, ?_⟩
  exact right_prolongation_length_lt_fifteen m n hm hn hbound s hs hprev
    A a root V e e₂ e₃ hA ha h.relator h.period_length hE
    L u Q.toWord middle d₂.toWord capRight hSource huN rfl h.raw hlower hMidLong
    hperiodRight ⟨observer.2.2, hright.symm⟩ J hcapPeriod

/-- The original rank-two entry retains its exact statement. -/
theorem RankChosenTurnBoundaryHypotheses.exists_diagram_at_observer
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    (B a P Q : FreeGroup (Fin m)) (L u R : List (Fin m × Bool))
    (h : RankChosenTurnBoundaryHypotheses (triangles := triangles) m n 2 B L u R a P Q)
    (hB : B ∈ canonicalWords n 1) (ha : a ^ n ∈ relators n 2)
    (K : ℕ) (hu : u <+: (List.replicate K a.toWord).flatten)
    (hupper : u.length ≤ (n - 46) * a.toWord.length)
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (root : FreeGroup (Fin m))
    (hOld : ∃ p d₁ d₂ d₃ e : FreeGroup (Fin m), ∃ middle tail : List (Fin m × Bool),
      RankComplementDiagramHypotheses m n 2 L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B p d₁ d₂ d₃ e root middle tail observer a.toWord.length) :
    ∃ d₁ d₂ d₃ e₁ e₂ e₃ : FreeGroup (Fin m), ∃ middle : List (Fin m × Bool),
      R = e₂.toWord ++ Q.toWord ∧
      RankComplementDiagramHypotheses m n 2 L ((a ^ n)⁻¹ * FreeGroup.mk u).toWord
        B P d₁ d₂ d₃ e₁ root middle (e₃.toWord ++ Q.toWord) observer a.toWord.length ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, d₁, d₂, d₃)) ∧
      (∃ H K p q X : FreeGroup (Fin m), H ∈ canonicalWords n 1 ∧ K ∈ canonicalWords n 1 ∧
        triangles 1 H K = (p, q, X, e₁, e₂, e₃)) := by
  exact RankChosenTurnBoundaryHypotheses.exists_diagram_at_observer_of_rank_ge_two
    hm hn hbound (by omega) hprev B a P Q L u R h hB ha K hu hupper observer root hOld

end BurnsideX.Proof
