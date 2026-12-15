/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.LongLexicographicOrder

/-!
# Constant paths in the long lexicographic sum

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open Set Topology TopologicalSpace Function
open Prod.Lex

namespace TopologyByExample
namespace LongLexicographicRay

/-- Collapse all earlier blocks to the minimum and all later blocks to the maximum. -/
noncomputable def blockClamp (α : OmegaOne) (p : LongLexicographicRay) : LexicographicHilbertCube :=
  if (ofLex p).1 < α then ⊥ else
    if (ofLex p).1 = α then (ofLex p).2.val else ⊤

/-- The block collapse preserves the order. -/
theorem monotone_blockClamp (α : OmegaOne) : Monotone (blockClamp α) := by
  intro p q hpq
  have hfst := monotone_fst _ _ hpq
  by_cases hp : (ofLex p).1 < α
  · simp only [blockClamp, hp, ↓reduceIte]
    exact bot_le
  by_cases hq : (ofLex q).1 < α
  · exact (hp (hfst.trans_lt hq)).elim
  by_cases hp' : (ofLex p).1 = α
  · by_cases hq' : (ofLex q).1 = α
    · simp only [blockClamp, hp', hq', lt_self_iff_false, ↓reduceIte]
      rcases toLex_le_toLex.1 hpq with h | ⟨_, h⟩
      · change (ofLex p).1 < (ofLex q).1 at h
        rw [hp', hq'] at h
        exact (lt_irrefl _ h).elim
      · exact h
    · simp only [blockClamp, hq, hp', hq', lt_self_iff_false, ↓reduceIte]
      exact le_top
  · have hq' : (ofLex q).1 ≠ α := fun h =>
      hp' (le_antisymm (hfst.trans_eq h) (le_of_not_gt hp))
    simp only [blockClamp, hp, hq, hp', hq', ↓reduceIte]
    exact le_rfl

/-- Every point of the compact cube is attained by a block collapse. -/
theorem surjective_blockClamp (α : OmegaOne) : Surjective (blockClamp α) := by
  intro x
  by_cases hx : x = ⊤
  · subst x
    exact ⟨toLex (Order.succ α, blockMin), by
      simp [blockClamp, not_lt_of_ge (Order.lt_succ α).le, (Order.lt_succ α).ne']⟩
  · exact ⟨toLex (α, ⟨x, lt_top_iff_ne_top.mpr hx⟩), by simp [blockClamp]⟩

/-- The block collapse is continuous because it is a monotone surjection onto a dense order. -/
theorem continuous_blockClamp (α : OmegaOne) : Continuous (blockClamp α) :=
  (monotone_blockClamp α).continuous_of_surjective (surjective_blockClamp α)

/-- The block containing the smaller point distinguishes any ordered pair of points. -/
theorem blockClamp_lt_of_lt {p q : LongLexicographicRay} (hpq : p < q) :
    blockClamp (ofLex p).1 p < blockClamp (ofLex p).1 q := by
  obtain ⟨⟨α, a⟩, rfl⟩ := toLex.surjective p
  obtain ⟨⟨β, b⟩, rfl⟩ := toLex.surjective q
  rcases toLex_lt_toLex.1 hpq with h | ⟨rfl, h⟩
  · simpa [blockClamp, not_lt_of_ge h.le, h.ne'] using a.property
  · simpa [blockClamp] using
      (show (a : LexicographicHilbertCube) < b from h)

/-- Every path in the long sum is constant. -/
instance : TotallyPathDisconnectedSpace LongLexicographicRay := by
  constructor
  intro p q hpq
  rcases lt_trichotomy p q with h | rfl | h
  · exact ((blockClamp_lt_of_lt h).ne (TotallyPathDisconnectedSpace.eq_of_joined _ _
      (hpq.map (continuous_blockClamp _)))).elim
  · rfl
  · exact ((blockClamp_lt_of_lt h).ne (TotallyPathDisconnectedSpace.eq_of_joined _ _
      (hpq.symm.map (continuous_blockClamp _)))).elim

end LongLexicographicRay
namespace LongLexicographicClosedRay

/-- Extend a block collapse by sending the final endpoint to the cube's maximum. -/
noncomputable def blockClamp (α : OmegaOne) :
    LongLexicographicClosedRay → LexicographicHilbertCube :=
  WithTop.recTopCoe ⊤ (LongLexicographicRay.blockClamp α)

/-- The extended block collapse preserves the order. -/
theorem monotone_blockClamp (α : OmegaOne) : Monotone (blockClamp α) := by
  intro p q hpq
  induction p using WithTop.recTopCoe with
  | top =>
    have hq : q = ⊤ := top_le_iff.mp hpq
    subst q
    exact le_rfl
  | coe p =>
    induction q using WithTop.recTopCoe with
    | top => exact le_top
    | coe q => exact LongLexicographicRay.monotone_blockClamp α (WithTop.coe_le_coe.mp hpq)

/-- The extended collapse still attains every point of the cube. -/
theorem surjective_blockClamp (α : OmegaOne) : Surjective (blockClamp α) := by
  intro x
  obtain ⟨p, hp⟩ := LongLexicographicRay.surjective_blockClamp α x
  exact ⟨(p : WithTop LongLexicographicRay), hp⟩

/-- The extended block collapse is continuous. -/
theorem continuous_blockClamp (α : OmegaOne) : Continuous (blockClamp α) :=
  (monotone_blockClamp α).continuous_of_surjective (surjective_blockClamp α)

/-- Every path in the long sum with its final endpoint is constant. -/
instance : TotallyPathDisconnectedSpace LongLexicographicClosedRay := by
  constructor
  suffices h : ∀ p q : LongLexicographicClosedRay, p < q → ¬ Joined p q by
    intro p q hpq
    rcases lt_trichotomy p q with hp | rfl | hq
    · exact (h p q hp hpq).elim
    · rfl
    · exact (h q p hq hpq.symm).elim
  intro p q hpq hj
  induction p using WithTop.recTopCoe with
  | top => exact (not_lt_of_ge le_top hpq).elim
  | coe p =>
    have he := TotallyPathDisconnectedSpace.eq_of_joined _ _
      (hj.map (continuous_blockClamp (ofLex p).1))
    induction q using WithTop.recTopCoe with
    | top =>
      have hne : blockClamp (ofLex p).1 (p : WithTop LongLexicographicRay) <
          blockClamp (ofLex p).1 ⊤ := by
        simp only [blockClamp, WithTop.recTopCoe_coe,
          LongLexicographicRay.blockClamp, lt_self_iff_false, ↓reduceIte]
        exact (ofLex p).2.property
      exact hne.ne he
    | coe q => exact (LongLexicographicRay.blockClamp_lt_of_lt
        (WithTop.coe_lt_coe.mp hpq)).ne he

end LongLexicographicClosedRay
end TopologyByExample
