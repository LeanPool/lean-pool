/-
Copyright (c) 2026 Ting-Chun Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ting-Chun Huang
-/
module

public import LeanPool.SparseCirculantTwists.General

/-!
# Abelian quotients of arbitrary finite groups

Groups are written additively, including the potentially nonabelian source.
Project the jumps first. Loops disappear, coincident jumps count only once.
-/

@[expose] public section

noncomputable section
namespace Twist

variable {H A : Type} [AddGroup H] [Fintype H] [DecidableEq H]
  [AddCommGroup A] [Fintype A] [DecidableEq A] {m : ℕ} [NeZero m]
  {T : Finset H}

omit [Fintype H] [Fintype A] [DecidableEq H] in
theorem connected_projection {π : H →+ A} (hs : Function.Surjective π)
    (hc : (cayley T).Connected) : (cayley (T.image π)).Connected := by
  have step (u v) (e : (cayley T).Adj u v) : (cayley (T.image π)).Reachable (π u) (π v) := by
    by_cases h : π u = π v
    · rw [h]
    apply SimpleGraph.Adj.reachable
    refine ⟨h, ?_⟩
    rcases e.2 with hu | hv
    · left
      exact Finset.mem_image.mpr ⟨u - v, hu, map_sub π _ _⟩
    · right
      exact Finset.mem_image.mpr ⟨v - u, hv, map_sub π _ _⟩
  constructor
  intro a b
  obtain ⟨u, rfl⟩ := hs a
  obtain ⟨v, rfl⟩ := hs b
  obtain ⟨w⟩ := hc u v
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | cons e _ ih => exact (step _ _ e).trans ih

omit [Fintype H] [Fintype A] [DecidableEq H] [NeZero m] in
theorem positive_on_pullback (π : H →+ A) {χ : A →+ ZMod m}
    (hp : ∀ u v, (cayley (T.image π)).Adj u v →
      0 < Real.cos (charAngle χ u - charAngle χ v)) :
    ∀ u v, (cayley T).Adj u v →
      0 < Real.cos (charAngle (χ.comp π) u - charAngle (χ.comp π) v) := by
  intro u v huv
  change 0 < Real.cos (charAngle χ (π u) - charAngle χ (π v))
  by_cases h : π u = π v
  · simp [h]
  apply hp
  refine ⟨h, ?_⟩
  rcases huv.2 with hu | hv
  · left
    exact Finset.mem_image.mpr ⟨u - v, hu, map_sub π _ _⟩
  · right
    exact Finset.mem_image.mpr ⟨v - u, hv, map_sub π _ _⟩

omit [Fintype H] [Fintype A] [DecidableEq H] [DecidableEq A] [NeZero m] in
private theorem pullback_injective {π : H →+ A} (hs : Function.Surjective π) :
    Function.Injective (fun χ : A →+ ZMod m => χ.comp π) := by
  intro χ ψ e
  ext a
  obtain ⟨g, rfl⟩ := hs a
  exact DFunLike.congr_fun e g

/-- Count distinct stable characters upstairs in terms of the order and
the number of distinct nonzero signed jumps downstairs. -/
theorem count_stable_pullbacks {π : H →+ A} (hs : Function.Surjective π)
    (hc : (cayley T).Connected) :
    2 * ((Fintype.card A ⌈/⌉ (2 ^ (cayley (T.image π)).degree 0 : ℕ)) - 1) ≤
      {χ : H →+ ZMod (Fintype.card A) | χ ≠ 0 ∧ CharStable T χ}.ncard := by
  let : Finite (H →+ ZMod (Fintype.card A)) :=
    Finite.of_injective (fun χ : H →+ ZMod (Fintype.card A) =>
      (χ : H → ZMod (Fintype.card A))) DFunLike.coe_injective
  apply (count_positive_characters_double (connected_projection hs hc)).trans
  refine Set.ncard_le_ncard_of_injOn (fun χ => χ.comp π) ?_ (pullback_injective hs).injOn
  intro χ hχ
  refine ⟨fun he => hχ.1 (pullback_injective hs he), ?_⟩
  exact char_stable_of_positive hc (positive_on_pullback π hχ.2)

/-- A nontrivial stable twist on an arbitrary finite Cayley graph, obtained
through a sufficiently large abelian quotient. -/
theorem exists_stable_pullback {π : H →+ A} (hs : Function.Surjective π)
    (hc : (cayley T).Connected)
    (h : 2 ^ (cayley (T.image π)).degree 0 < Fintype.card A) :
    ∃ χ : A →+ ZMod (Fintype.card A), torusChar (χ.comp π) ≠ 0 ∧
      field (cayley T) (charAngle (χ.comp π)) = 0 ∧ CharStable T (χ.comp π) := by
  let : Finite (A →+ ZMod (Fintype.card A)) :=
    Finite.of_injective (fun χ : A →+ ZMod (Fintype.card A) =>
      (χ : A → ZMod (Fintype.card A))) DFunLike.coe_injective
  have hceil : 1 < Fintype.card A ⌈/⌉ (2 ^ (cayley (T.image π)).degree 0 : ℕ) := by
    by_contra! hc'
    have := (ceilDiv_le_iff_le_mul
      (by positivity : 0 < (2 ^ (cayley (T.image π)).degree 0 : ℕ))).mp hc'
    rw [mul_one] at this
    exact not_le_of_gt h this
  have hp := lt_of_lt_of_le (Nat.sub_pos_of_lt hceil) (count_positive_characters (T.image π))
  obtain ⟨χ, hχ, hw⟩ := (Set.ncard_pos (Set.toFinite _)).mp hp
  refine ⟨χ, torusChar_ne_zero ?_, char_equilibrium _ _, ?_⟩
  · intro e
    exact hχ (pullback_injective hs e)
  · exact char_stable_of_positive hc (positive_on_pullback π hw)

end Twist
