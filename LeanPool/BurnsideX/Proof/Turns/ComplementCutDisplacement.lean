/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.ComplementWitnessUniqueness

/-! # The exact cut displacement is independent of correcting diagrams -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- The same raw thirty-one-period cut fixes the absolute signed output
displacement independently of both correcting witnesses. -/
theorem rank_complement_diagram_left_displacement_eq (m n : ℕ)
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
        c.toWord.length)
 :
    (p₁.toWord.length : ℤ) + d₁₃.toWord.length - d₁₂.toWord.length =
      (p₂.toWord.length : ℤ) + d₂₃.toWord.length - d₂₂.toWord.length := by
  obtain ⟨x₁, _hx₁, hraw₁, _hlong₁, hp₁, hclass₁⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound r hr hprev
      c hc L V K hV hVlong B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁ h₁
  obtain ⟨x₂, _hx₂, hraw₂, _hlong₂, hp₂, hclass₂⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound r hr hprev
      c hc L V K hV hVlong B p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂ h₂
  have hprefix := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq B hB
    (p₁.toWord ++ d₁₃.toWord ++ x₁) (p₂.toWord ++ d₂₃.toWord ++ x₂)
      hp₁ hp₂ (hclass₁.trans hclass₂.symm)
  have hprefixLength := congrArg List.length hprefix
  have hrawLength := congrArg List.length (hraw₁.symm.trans hraw₂)
  simp only [List.length_append] at hprefixLength hrawLength
  omega

/-- The common raw thirty-one-period cut has the same prefix class and
therefore the same literal output prefix. Cancelling the SAME maximal
observer start fixes the exact cap-minus-removed displacement, not just
its residue or a bound. -/
theorem rank_complement_diagram_cut_displacement_eq (m n : ℕ)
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
        c.toWord.length)
    (cap₁ cap₂ : List (Fin m × Bool))
    (hcap₁ : o₁.1 ++ cap₁ = p₁.toWord ++ d₁₃.toWord)
    (hcap₂ : o₂.1 ++ cap₂ = p₂.toWord ++ d₂₃.toWord) :
    cap₁.length + d₂₂.toWord.length = cap₂.length + d₁₂.toWord.length := by
  obtain ⟨x₁, _hx₁, hraw₁, _hlong₁, hp₁, hclass₁⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound r hr hprev
      c hc L V K hV hVlong B p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ middle₁ tail₁ o₁ h₁
  obtain ⟨x₂, _hx₂, hraw₂, _hlong₂, hp₂, hclass₂⟩ :=
    rank_complement_diagram_prefix_at_thirtyone m n hm hn hbound r hr hprev
      c hc L V K hV hVlong B p₂ d₂₁ d₂₂ d₂₃ e₂ b₂ middle₂ tail₂ o₂ h₂
  have hprefix := (hprev (r - 1) le_rfl).eq_of_prefixes_of_coset_eq B hB
    (p₁.toWord ++ d₁₃.toWord ++ x₁) (p₂.toWord ++ d₂₃.toWord ++ x₂)
      hp₁ hp₂ (hclass₁.trans hclass₂.symm)
  have hsame := (rank_complement_witness_data_eq m n hm hn hbound r hr hprev
    c hc L V K hV hVlong B hB p₁ d₁₁ d₁₂ d₁₃ e₁ b₁ p₂ d₂₁ d₂₂ d₂₃ e₂ b₂
      middle₁ tail₁ middle₂ tail₂ o₁ o₂ h₁ h₂).1
  have hprefixLength := congrArg List.length hprefix
  have hrawLength := congrArg List.length (hraw₁.symm.trans hraw₂)
  have hcapLength₁ := congrArg List.length hcap₁
  have hcapLength₂ := congrArg List.length hcap₂
  have hsameStart := congrArg (fun o => o.1.length) hsame
  simp only [List.length_append] at hprefixLength hrawLength hcapLength₁ hcapLength₂
  omega

end BurnsideX.Proof
