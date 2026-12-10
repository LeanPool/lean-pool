/-
Copyright (c) 2026 David R. MacIver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David R. MacIver
-/
module

public import LeanPool.TopologyByExample.Spaces.StoneCechRemainder
public import LeanPool.TopologyByExample.Theorems.StoneCechRemainder

/-!
# Identification of the two free-ultrafilter interfaces

The nonprincipal and cofinite-filter descriptions of the remainder are
homeomorphic by the identity on their underlying ultrafilters. Existing clients
can retain either interface without introducing another model of the space.

This file was written by Codex (OpenAI's AI model) working under the direction of
David R. MacIver, who reviews it and is responsible for it.
-/

@[expose] public noncomputable section
open Set Filter Topology
namespace TopologyByExample.StoneCechRemainder

/-- An ultrafilter is nonprincipal exactly when it contains the cofinite filter. -/
theorem not_mem_range_pure_iff_le_cofinite (p : Ultrafilter ℕ) :
    p ∉ range (pure : ℕ → Ultrafilter ℕ) ↔ (p : Filter ℕ) ≤ cofinite := by
  constructor
  · intro hp
    rcases p.le_cofinite_or_eq_pure with h | ⟨n, rfl⟩
    · exact h
    · exact False.elim (hp (mem_range_self n))
  · rintro hp ⟨n, rfl⟩
    have hn := hp (finite_singleton n).compl_mem_cofinite
    simp at hn

/-- The two public remainder carriers agree by the identity on ultrafilters. -/
def cofiniteHomeomorph : StoneCechRemainder ≃ₜ Carrier where
  toFun p := ⟨p.val, (not_mem_range_pure_iff_le_cofinite p.val).mp p.property⟩
  invFun p := ⟨p.val, (not_mem_range_pure_iff_le_cofinite p.val).mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

/-- The comparison preserves the ambient ultrafilter. -/
@[simp] theorem cofiniteHomeomorph_val (p : StoneCechRemainder) :
    (cofiniteHomeomorph p).val = p.val := rfl

/-- The comparison preserves each basic clopen set. -/
@[simp] theorem preimage_cofiniteHomeomorph_basic (A : Set ℕ) :
    cofiniteHomeomorph ⁻¹' basic A = basicSet A := rfl

end TopologyByExample.StoneCechRemainder
