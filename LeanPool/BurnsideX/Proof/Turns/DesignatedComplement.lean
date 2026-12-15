/-
Copyright (c) 2026 Elias Judin and Stefano Rocca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elias Judin, Stefano Rocca
-/

-- This file was modified from BurnsideX for Lean Pool.

module

public import LeanPool.BurnsideX.Proof.Turns.Correspondence
public import LeanPool.BurnsideX.Proof.Turns.InverseTurn

/-! # An actual designated complement with both length budgets and recovery -/

@[expose] public section

namespace BurnsideX.Proof

open ART -- Pinned upstream proof declarations

/-- Turning a bounded maximal occurrence constructs its actual maximal
complement. The same marked occurrence witnesses the reverse turn and both
complement budgets; an unrelated long occurrence cannot supply that data. -/
theorem exists_designated_rank_complement (m n : ℕ)
    (hm : 2 ≤ m) (hn : Odd n) (hbound : 491 ≤ n) (r : ℕ) (hr : 0 < r)
    {triangles : ℕ → FreeGroup (Fin m) → FreeGroup (Fin m) →
      FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m) ×
        FreeGroup (Fin m) × FreeGroup (Fin m) × FreeGroup (Fin m)}
    (hprev : ∀ i, i ≤ r - 1 → RankCoreHypotheses m n i triangles)
    (A a : FreeGroup (Fin m)) (hA : A ∈ canonicalWords n (r - 1))
    (ha : a ^ n ∈ relators n r) (L u R : List (Fin m × Bool)) (K : ℕ)
    (hmax : IsMaximalRankOccurrence n r A L u R)
    (hu : u <+: (List.replicate K a.toWord).flatten)
    (hlo : 16 * a.toWord.length ≤ u.length)
    (hhi : u.length ≤ (n - 46) * a.toWord.length) :
    ∃ B : FreeGroup (Fin m), ∃ M v T : List (Fin m × Bool),
      ∃ b : FreeGroup (Fin m), ∃ J : ℕ,
      IsRankTurn n r A B ∧
      B = rankCanonicalForm n (r - 1)
        (FreeGroup.mk L * (a ^ n)⁻¹ * FreeGroup.mk u * FreeGroup.mk R) ∧
      IsMaximalRankOccurrence n r B M v T ∧
      b ^ n ∈ relators n r ∧ b.toWord.length = a.toWord.length ∧
      v <+: (List.replicate J b.toWord).flatten ∧
      16 * a.toWord.length ≤ v.length ∧
      (n - 30) * a.toWord.length < u.length + v.length ∧
      u.length + v.length < (n + 30) * a.toWord.length ∧
      A = rankCanonicalForm n (r - 1)
        (FreeGroup.mk M * (b ^ n)⁻¹ * FreeGroup.mk v * FreeGroup.mk T) ∧
      IsRankTurn n r B A := by
  obtain ⟨B, p, q, d₁, d₂, d₃, e₁, e₂, e₃, v', hturn, hforward, hD, hE,
    hL, hR, hvword, hwordB, hvlong, huN, hbudgetLo⟩ :=
    exists_long_type_two_rank_turn m n hm hn hbound r hr hprev a A ha hA L u R
      hmax K hu hlo hhi
  have hwordA : A.toWord = p.toWord ++ d₁.toWord ++ u ++ e₂.toWord ++ q.toWord := by
    simpa only [hL, hR, List.append_assoc] using
      ((isMaximalRankOccurrence_iff n r A L u R).mp hmax).2.1
  obtain ⟨M, v₁, v₂, T, b, J, hmaxV, hb, hv, hblen, hleft, hright,
    _, _, _, hbudgetHi⟩ := exists_bounded_maximal_complement_prolongation
      m n hm hn hbound r hr hprev A B a ((a ^ n)⁻¹ * FreeGroup.mk u)
      p q d₁ d₂ d₃ e₁ e₂ e₃ hA ha hD hE u v' hwordA hwordB huN rfl hvword
      (by omega) hvlong
  have hinverse := canonicalForm_inverse_of_long_complement m n hm hn hbound r hr hprev
    A a ((a ^ n)⁻¹ * FreeGroup.mk u) p q d₁ d₂ d₃ e₁ e₂ e₃ b
    hA ha hb hD hE u v' M v₁ v₂ T J hwordA huN rfl hvword hvlong hv hleft hright
  refine ⟨B, M, v₁ ++ v' ++ v₂, T, b, J, hturn, hforward, hmaxV, hb, hblen,
    hv, ?_, ?_, hbudgetHi, hinverse.symm, ?_⟩
  · simp only [List.length_append]
    omega
  · simp only [List.length_append]
    omega
  · exact (isRankTurn_iff n r B A).mpr
      ⟨hturn.mem_canonicalWords (hprev (r - 1) le_rfl), M, v₁ ++ v' ++ v₂, T,
        b, J, hmaxV, hb, hv, hinverse.symm⟩

end BurnsideX.Proof
