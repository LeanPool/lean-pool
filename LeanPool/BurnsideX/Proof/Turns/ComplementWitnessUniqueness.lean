/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.FreeFragments
public import LeanPool.BurnsideX.Proof.Turns.MaximalIntersection
public import LeanPool.BurnsideX.Proof.Rank.PrefixClasses

/-! # Independence of the maximal complement from its Type-2 witnesses -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Cutting the raw complement after 31 periods gives a literal output
prefix past sixteen periods of the retained middle. Its quotient class is
independent of the correcting triangle. -/
theorem rank_complement_diagram_prefix_at_thirtyone (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B p d₁ d₂ d₃ e root : FreeGroup (Fin m)) (middle tail : List (Fin m × Bool))
    (observer : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h : RankComplementDiagramHypotheses m n r L V B p d₁ d₂ d₃ e root middle tail observer
        c.toWord.length) :
    ∃ x : List (Fin m × Bool), x <+: middle ∧
      V.take (31 * c.toWord.length) = d₂.toWord ++ x ∧
      16 * c.toWord.length < x.length ∧
      p.toWord ++ d₃.toWord ++ x <+: B.toWord ∧
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk (p.toWord ++ d₃.toWord ++ x)) =
      QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators n i))
        (FreeGroup.mk L * FreeGroup.mk (V.take (31 * c.toWord.length))) := by
  have hd₂ : d₂.toWord <+: V := ⟨middle ++ e.toWord, by simpa only [List.append_assoc] using
      h.raw.symm⟩
  have he : e.toWord <:+ V := ⟨d₂.toWord ++ middle, h.raw.symm⟩
  have hdshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev c d₂ hc 15 K h.triangle.2.1 d₂.toWord
      (List.infix_refl _) (hd₂.isInfix.trans hV.isInfix)
  have heshort := rank_fractional_infix_length_lt_of_powerFreeModulo
    m n hm hn hbound r hr hprev c e hc 15 K h.free_right e.toWord
      (List.infix_refl _) (he.isInfix.trans hV.isInfix)
  let w := V.take (31 * c.toWord.length)
  have hw : w <+: V := List.take_prefix _ _
  have hwlen : w.length = 31 * c.toWord.length := by
    simp only [w, List.length_take, min_eq_left (by omega : 31 * c.toWord.length ≤ V.length)]
  obtain ⟨x, hx⟩ := List.prefix_of_prefix_length_le hd₂ hw (by omega)
  have hxlen := congrArg List.length hx
  have hrawlen := congrArg List.length h.raw
  simp only [List.length_append] at hxlen hrawlen
  have hwprefix : w <+: d₂.toWord ++ middle := List.prefix_of_prefix_length_le hw
    ⟨e.toWord, h.raw.symm⟩ (by simp only [List.length_append]; omega)
  obtain ⟨rest, hrest⟩ := hwprefix
  have hmid : x ++ rest = middle := by
    apply List.append_cancel_left (as := d₂.toWord)
    simpa only [← hx, List.append_assoc] using hrest
  have houtputPrefix : p.toWord ++ d₃.toWord ++ x <+: B.toWord := by
    refine ⟨rest ++ tail, ?_⟩
    simpa only [← hmid, List.append_assoc] using h.word.symm
  let f := QuotientGroup.mk' (Subgroup.normalClosure (⋃ i ≤ r - 1, relators (m := m) n i))
  have htriangle : f (d₁ * d₂) = f d₃ := by
    apply QuotientGroup.eq_iff_div_mem.mpr
    simpa only [div_eq_mul_inv] using
      ((isCanonicalTriangle_iff n (r - 1) d₁ d₂ d₃).mp h.triangle).2.2.2
  have hL : FreeGroup.mk L = p * d₁ := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using congrArg FreeGroup.mk h.left
  have hwgroup : FreeGroup.mk w = d₂ * FreeGroup.mk x := by
    simpa only [← FreeGroup.mul_mk, FreeGroup.mk_toWord] using (congrArg FreeGroup.mk hx).symm
  refine ⟨x, ⟨rest, hmid⟩, hx.symm, by omega, houtputPrefix, ?_⟩
  change f (FreeGroup.mk (p.toWord ++ d₃.toWord ++ x)) = f (FreeGroup.mk L * FreeGroup.mk w)
  calc
    _ = f p * f d₃ * f (FreeGroup.mk x) := by
      simp only [← FreeGroup.mul_mk, FreeGroup.mk_toWord, map_mul]
    _ = f p * f (d₁ * d₂) * f (FreeGroup.mk x) := by rw [htriangle]
    _ = _ := by rw [hL, hwgroup]; simp only [map_mul, mul_assoc]

/-- Two actual Type-2 witnesses of the same target determine the same
maximal complement and aligned root. Their common raw cut has equal prefix
class in the same canonical output; the resulting long interval overlap
then forces the marked maximal occurrences to coincide. -/
theorem rank_complement_witness_data_eq (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (c : FreeGroup (Fin m)) (hc : c ^ n ∈ relators n r) (L V : List (Fin m × Bool))
    (K : ℕ) (hV : V <+: (List.replicate K c.toWord).flatten)
    (hVlong : 46 * c.toWord.length ≤ V.length)
    (B : FreeGroup (Fin m)) (hB : B ∈ canonicalWords n (r - 1))
    (p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ : FreeGroup (Fin m))
    (middle₁ tail₁ middle₂ tail₂ : List (Fin m × Bool))
    (o₁ o₂ : List (Fin m × Bool) × List (Fin m × Bool) × List (Fin m × Bool))
    (h₁ : RankComplementDiagramHypotheses m n r L V B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁
        c.toWord.length)
    (h₂ : RankComplementDiagramHypotheses m n r L V B p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂
        c.toWord.length) :
    o₁ = o₂ ∧ b₁ = b₂ := by
  obtain ⟨x₁, hx₁, _, hx₁long, hp₁, hcoset₁⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁ h₁
  obtain ⟨x₂, hx₂, _, hx₂long, hp₂, hcoset₂⟩ := rank_complement_diagram_prefix_at_thirtyone
    m n hm hn hbound r hr hprev c hc L V K hV hVlong B p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂ h₂
  have hprefix := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq B hB
    (p₁.toWord ++ d₁₃.toWord ++ x₁) (p₂.toWord ++ d₂₃.toWord ++ x₂)
    hp₁ hp₂ (hcoset₁.trans hcoset₂.symm)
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
  have hsame : o₁ = o₂ := by
    by_contra hne
    have hne' : ¬(o₁.1 = o₂.1 ∧ o₁.2.1 = o₂.2.1 ∧ o₁.2.2 = o₂.2.2) :=
      fun heq => hne (Prod.ext heq.1 (Prod.ext heq.2.1 heq.2.2))
    have hsmall := (maximal_rank_occurrence_intersection_lt_sixteen m n hm hn hbound r hr hprev B
      o₁.1 o₁.2.1 o₁.2.2 o₂.1 o₂.2.1 o₂.2.2 h₁.maximal h₂.maximal hne'
      b₁ b₂ h₁.relator h₂.relator J₁ J₂ hperiod₁ hperiod₂).1
    rw [h₁.period_length] at hsmall
    omega
  have hlongBody : 16 * b₁.toWord.length ≤ o₁.2.1.length := by
    rw [h₁.period_length]
    omega
  have hroot := eq_of_aligned_rank_periods_long n r (by omega) hr b₁ b₂ h₁.relator h₂.relator
    o₁.2.1 J₁ J₂ hperiod₁ (by simpa only [hsame] using hperiod₂) hlongBody
  exact ⟨hsame, hroot⟩

end BurnsideX.Proof
