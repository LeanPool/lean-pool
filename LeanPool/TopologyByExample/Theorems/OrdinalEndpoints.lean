/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal
public import Mathlib.SetTheory.Cardinal.Aleph

/-!
# Cofinality-one points below an uncountable-cofinality endpoint

Adding `ω₁` to a strict lower bound stays below any endpoint of uncountable
cofinality, with equality allowed. This supplies points of the original Rudin
space densely below the unrestricted endpoints of its realcompactification.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public section

open scoped Cardinal Ordinal

namespace TopologyByExample

/-- A strict lower bound plus `ω₁` stays below an endpoint of uncountable cofinality. -/
theorem add_omegaOne_le_of_uncountable_cofinality {a b : Ordinal.{0}}
    (hab : a < b) (hb : ℵ₀ < b.cof) : a + ω₁ ≤ b := by
  have hsub : b - a ≠ 0 := by
    intro he
    have h := Ordinal.add_sub_cancel_of_le hab.le
    rw [he, add_zero] at h
    exact hab.ne h
  have hc : (b - a).cof = b.cof := by
    rw [← Ordinal.cof_add a hsub, Ordinal.add_sub_cancel_of_le hab.le]
  have hle : ω₁ ≤ b - a := by
    have h := (Cardinal.ord_le_ord.2 (Cardinal.aleph_one_le_iff.2 hb)).trans
      (hc ▸ Ordinal.ord_cof_le (b - a))
    simpa only [Cardinal.ord_aleph] using h
  calc
    a + ω₁ ≤ a + (b - a) := add_le_add_right hle a
    _ = b := Ordinal.add_sub_cancel_of_le hab.le

end TopologyByExample
