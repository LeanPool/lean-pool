/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Rank.RankOneCorrectionShape
public import LeanPool.BurnsideX.Proof.Rank.PeriodicRunWindows
public import LeanPool.BurnsideX.Proof.Semicanonical.ProductPreparationInterface

/-! # The actual rank-two prepared middle and its primitive-power bound -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Read the stronger rank-two middle at the actual last preparation step.
If there was no step, the SAME selected old product supplies its shape.
No conclusion about an arbitrary old triangle or an unrelated preparation
history is substituted in either branch. -/
theorem RankPreparedProductHypotheses.rank_two_middle_of_selected
    {m n : ℕ} (hm : 0 < m) (hn : Odd n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : RankConstructionHypotheses m n 1 triangles) {κ : ℚ}
    {A B p₀ q₀ X C L Q R U V : FreeGroup (Fin m)}
    (h : RankPreparedProductHypotheses m n 2 κ A B p₀ q₀ X C L Q R U V)
    (hA : A ∈ canonicalWords n 1) (hB : B ∈ canonicalWords n 1)
    (hselected : ∃ e₁ e₂ e₃ : FreeGroup (Fin m),
      triangles 1 A B = (p₀, q₀, X, e₁, e₂, e₃)) :
    ∃ D z E, RankTwoMiddleShapeHypotheses m n Q D z E := by
  obtain ⟨N, H, P, M, S, hH₀, hP₀, hS₀, hH, hP, hM, hS,
    hstates, _, hsteps⟩ := h.selected_run
  by_cases hN : N = 0
  · subst N
    obtain ⟨e₁, e₂, e₃, hselected⟩ := hselected
    have hshape := rankOne_selected_correction_shape hm hn hprev
      A B p₀ q₀ X e₁ e₂ e₃ hA hB hselected
    have hreal := (hprev.triangle A hA B hB).1
    rw [hselected] at hreal
    have houtput := ((triangleRealizes_iff n 1 A B p₀ q₀ X e₁ e₂ e₃).mp hreal).2.2.2.2
    have hC : C = rankCanonicalForm n 1 (A * B) := hH.symm.trans hH₀
    have hL : L = p₀ := hP.symm.trans hP₀
    have hR : R = q₀ := hS.symm.trans hS₀
    have hword := h.word
    rw [hC, hL, hR] at hword
    have hQ : Q = e₃ := FreeGroup.toWord_injective
      (List.append_cancel_left (List.append_cancel_right (hword.symm.trans houtput)))
    rw [hQ]
    exact exists_rankTwo_middle_shape_of_two_runs e₃ hshape.output
  · have hlast : N - 1 < N := by omega
    have hsucc : N - 1 + 1 = N := by omega
    have hshape := (hsteps (N - 1) hlast).rank_two_middle rfl
    simpa only [hsucc, hM] using hshape

/-- A tested absent primitive power in an actual two-cap/fractional middle
has exponent below six. The estimate includes an empty fractional piece. -/
theorem RankTwoMiddleShapeHypotheses.power_exponent_lt_six
    {m n : ℕ} (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ 1 → RankCoreHypotheses m n i triangles)
    {Q : FreeGroup (Fin m)} {D z E : List (Fin m × Bool)}
    (h : RankTwoMiddleShapeHypotheses m n Q D z E)
    (a : FreeGroup (Fin m)) (ha : IsPrimitive a)
    (hcan : IsCyclicallyCanonical n 1 a)
    (hnot : a ^ n ∉ (⋃ i ≤ 2, relators n i)) (N : ℕ)
    (hpower : (List.replicate N a.toWord).flatten <:+: Q.toWord) : N < 6 := by
  have hblocks : ∀ B ∈ [D, z, E],
      (∃ b : FreeGroup (Fin m), ∃ K : ℕ, b ^ n ∈ relators n 2 ∧
        B <:+: (List.replicate K b.toWord).flatten) ∨
      (∃ c d : Fin m × Bool, ∃ K L : ℕ,
        B = List.replicate K c ++ List.replicate L d) := by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with hB | hB | hB
    · exact Or.inr (by rw [hB]; exact h.left)
    · rcases h.periodic with hz | ⟨b, K, hb, hz⟩
      · obtain ⟨c, d, K, L, _⟩ := h.left
        exact Or.inr ⟨c, d, 0, 0, by rw [hB, hz]; rfl⟩
      · exact Or.inl ⟨b, K, hb, by rw [hB]; exact hz.isInfix⟩
    · exact Or.inr (by rw [hB]; exact h.right)
  have hwindow : (List.replicate N a.toWord).flatten <:+: [D, z, E].flatten := by
    simpa only [h.word, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc] using hpower
  exact power_exponent_lt_twice_periodic_run_block_count m n hm hn hbound 2 le_rfl
    hprev a ha hcan hnot N [D, z, E] (List.cons_ne_nil _ _) hblocks hwindow

end BurnsideX.Proof
