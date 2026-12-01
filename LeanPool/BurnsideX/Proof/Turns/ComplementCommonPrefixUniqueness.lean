/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness
public import LeanPool.BurnsideX.Proof.Turns.SharedWindowMaximality

/-! # Actual complementary marks inside a shared normalized prefix -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The same actual raw turn fixes its complementary mark inside a shared
literal output prefix. The two external right contexts may differ. Both
raw31 cuts lie in that prefix, so quotient-prefix injectivity compares
their actual positions before the long-overlap argument is applied. -/
theorem rank_complement_witness_prefix_data_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B C : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n (r - 1))
    (common rightB rightC : List (Fin m × Bool))
    (hBword : B.toWord = common ++ rightB) (hCword : C.toWord = common ++ rightC)
    (p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ : FreeGroup (Fin m))
    (middle₁ tail₁ middle₂ tail₂ : List (Fin m × Bool))
    (o₁ o₂ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h₁ : RankComplementDiagramHypotheses m n r L V B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁
        c.toWord.length)
    (h₂ : RankComplementDiagramHypotheses m n r L V C p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂
        c.toWord.length)
    (hinside₁ : o₁.1.length + o₁.2.1.length < common.length) :
    o₁.1 = o₂.1 ∧ o₁.2.1 = o₂.2.1 ∧ b₁ = b₂ := by
  obtain ⟨x₁, hx₁, _, hx₁long, hp₁, hcoset₁⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁ h₁
  obtain ⟨x₂, hx₂, _, hx₂long, hp₂, hcoset₂⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong C p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂ h₂
  have hcommonB : common <+: B.toWord := ⟨rightB, hBword.symm⟩
  have hp₁common : p₁.toWord ++ d₁₃.toWord ++ x₁ <+: common := by
    apply List.prefix_of_prefix_length_le hp₁ hcommonB
    have hlen := hx₁.length_le
    have hstop := h₁.contains_end
    simp only [List.length_append]
    omega
  have hp₁C : p₁.toWord ++ d₁₃.toWord ++ x₁ <+: C.toWord :=
    hp₁common.trans ⟨rightC, hCword.symm⟩
  have hprefix := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq C hC
    (p₁.toWord ++ d₁₃.toWord ++ x₁) (p₂.toWord ++ d₂₃.toWord ++ x₂)
    hp₁C hp₂ (hcoset₁.trans hcoset₂.symm)
  obtain ⟨rest, _, _, _, hmax₁C⟩ := (show IsMaximalRankOccurrence _ _ _ _ _ _ from
      h₁.maximal).in_common_prefix
    m n hm hn hbound r hprev B C o₁.1 o₁.2.1 o₁.2.2 common rightB rightC
      hBword hCword hinside₁
  have hend := congrArg List.length hprefix
  simp only [List.length_append] at hend
  have hx₁len := hx₁.length_le
  have hx₂len := hx₂.length_le
  have hstart₁ := h₁.contains_start
  have hstop₁ := h₁.contains_end
  have hstart₂ := h₂.contains_start
  have hstop₂ := h₂.contains_end
  obtain ⟨J₁, hperiod₁⟩ := h₁.fractional
  obtain ⟨J₂, hperiod₂⟩ := h₂.fractional
  have hsame : o₁.1 = o₂.1 ∧ o₁.2.1 = o₂.2.1 ∧ rest ++ rightC = o₂.2.2 := by
    by_contra hne
    have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev C
      o₁.1 o₁.2.1 (rest ++ rightC) o₂.1 o₂.2.1 o₂.2.2 hmax₁C h₂.maximal hne
      b₁ b₂ h₁.relator h₂.relator J₁ J₂ hperiod₁ hperiod₂).1
    rw [h₁.period_length] at hsmall
    omega
  have hlongBody : 16 * b₁.toWord.length ≤ o₁.2.1.length := by
    rw [h₁.period_length]
    omega
  have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr b₁ b₂ h₁.relator h₂.relator
    o₁.2.1 J₁ J₂ hperiod₁ (by simpa only [hsame.2.1] using hperiod₂) hlongBody
  exact ⟨hsame.1, hsame.2.1, hroot⟩

/-- The actual raw cut fixes the same cap-minus-removed displacement in
two different old-canonical output words when the matched observer lies
strictly inside their shared literal prefix. The external tails may differ. -/
theorem rank_complement_diagram_prefix_cut_displacement_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B C : FreeGroup (Fin m)) (hC : C ∈ canonicalWords n (r - 1))
    (common rightB rightC : List (Fin m × Bool))
    (hBword : B.toWord = common ++ rightB) (hCword : C.toWord = common ++ rightC)
    (p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ : FreeGroup (Fin m))
    (middle₁ tail₁ middle₂ tail₂ : List (Fin m × Bool))
    (o₁ o₂ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h₁ : RankComplementDiagramHypotheses m n r L V B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁
        c.toWord.length)
    (h₂ : RankComplementDiagramHypotheses m n r L V C p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂
        c.toWord.length)
    (hinside₁ : o₁.1.length + o₁.2.1.length < common.length)
    (cap₁ cap₂ : List (Fin m × Bool))
    (hcap₁ : o₁.1 ++ cap₁ = p₁.toWord ++ d₁₃.toWord)
    (hcap₂ : o₂.1 ++ cap₂ = p₂.toWord ++ d₂₃.toWord) :
    cap₁.length + d₂₂.toWord.length = cap₂.length + d₁₂.toWord.length := by
  obtain ⟨x₁, hx₁, hraw₁, _, hp₁, hclass₁⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong B
      p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁ h₁
  obtain ⟨x₂, _, hraw₂, _, hp₂, hclass₂⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong C
      p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂ h₂
  have hp₁common : p₁.toWord ++ d₁₃.toWord ++ x₁ <+: common := by
    apply List.prefix_of_prefix_length_le hp₁ ⟨rightB, hBword.symm⟩
    have hxlen := hx₁.length_le
    have hstop := h₁.contains_end
    simp only [List.length_append]
    omega
  have hp₁C : p₁.toWord ++ d₁₃.toWord ++ x₁ <+: C.toWord :=
    hp₁common.trans ⟨rightC, hCword.symm⟩
  have hprefix := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq C hC
    (p₁.toWord ++ d₁₃.toWord ++ x₁) (p₂.toWord ++ d₂₃.toWord ++ x₂)
    hp₁C hp₂ (hclass₁.trans hclass₂.symm)
  have hstart := (rank_complement_witness_prefix_data_eq m n hm hn hbound r hr hprev
    c hc L V K hV hVlong B C hC common rightB rightC hBword hCword
    p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₁ tail₁ middle₂ tail₂ o₁ o₂
    h₁ h₂ hinside₁).1
  have hprefixLen := congrArg List.length hprefix
  have hrawLen := congrArg List.length (hraw₁.symm.trans hraw₂)
  have hcapLen₁ := congrArg List.length hcap₁
  have hcapLen₂ := congrArg List.length hcap₂
  have hstartLen := congrArg List.length hstart
  simp only [List.length_append] at hprefixLen hrawLen hcapLen₁ hcapLen₂
  omega

end BurnsideX.Proof
