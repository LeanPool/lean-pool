/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Theorems.RightOrderTopologies
public import LeanPool.TopologyByExample.Theorems.ChartCardinality
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Sum.Order

/-!
# Further right order representatives

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

public section
open Set Cardinal
namespace TopologyByExample.RightOrderSourceRepresentatives

/-- The unit interval is not conversely well ordered. -/
theorem interval_not_wellFoundedGT (K : Type*) [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] : ¬ WellFoundedGT (Icc (0 : K) 1) := by
  intro h
  obtain ⟨x, hx, hmax⟩ := WellFounded.has_min h
    {x : Icc (0 : K) 1 | (x : K) < 1}
    ⟨⟨0, le_rfl, zero_le_one⟩, zero_lt_one⟩
  change (x : K) < 1 at hx
  let y : Icc (0 : K) 1 := ⟨((x : K) + 1) / 2, by constructor <;> linarith [x.property.1]⟩
  exact hmax y (by change ((x : K) + 1) / 2 < 1; linarith)
    (by change (x : K) < ((x : K) + 1) / 2; linarith)

/-- Any countable linear order embeds in the real line. -/
theorem countable_embeds_real (X : Type*) [LinearOrder X] [Countable X] :
    ∃ f : X → ℝ, StrictMono f := by
  obtain ⟨f⟩ := Order.embedding_from_countable_to_dense X ℝ
  exact ⟨f, f.strictMono⟩

/-- The right order unit interval has continuum cardinality. -/
theorem interval_cardinality :
    CardinalityContinuum (Topology.WithUpper (Icc (0 : ℝ) 1)) := by
  change #(Icc (0 : ℝ) 1) = 𝔠
  exact mk_Icc_real (by norm_num)

/-- The rational unit interval is countable. -/
theorem rational_interval_countable : Countable (Topology.WithUpper (Icc (0 : ℚ) 1)) := by
  change Countable (Icc (0 : ℚ) 1)
  infer_instance

/-- The order omega plus one plus reverse omega. -/
abbrev JoinedOrder := WithTop ℕ ⊕ₗ ℕᵒᵈ

/-- This countable concatenation is not conversely well ordered. -/
theorem joined_not_wellFoundedGT : ¬ WellFoundedGT JoinedOrder := by
  intro h
  let f : ℕ → JoinedOrder := fun n => toLex (Sum.inl (n : WithTop ℕ))
  obtain ⟨_, ⟨n, rfl⟩, hmax⟩ := WellFounded.has_min h (range f) (range_nonempty _)
  apply hmax (f (n + 1)) (mem_range_self _)
  change Sum.Lex (· < ·) (· < ·) (Sum.inl (n : WithTop ℕ))
    (Sum.inl ((n + 1 : ℕ) : WithTop ℕ))
  exact Sum.Lex.inl (WithTop.coe_lt_coe.mpr n.lt_succ_self)

/-- The concatenation is countable. -/
theorem joined_countable : Countable (Topology.WithUpper JoinedOrder) := by
  change Countable (WithTop ℕ ⊕ ℕ)
  infer_instance

/-- The concatenation embeds in the real line. -/
theorem joined_embeds_real : ∃ f : JoinedOrder → ℝ, StrictMono f := by
  let : Countable JoinedOrder := joined_countable
  exact countable_embeds_real _

end TopologyByExample.RightOrderSourceRepresentatives
