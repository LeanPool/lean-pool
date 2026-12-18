/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.BCHChartCutoffSmooth

/-! # Real Grid Rational Lift -/

@[expose] public section
namespace OAI

section

namespace Erdos3

open Module
open scoped TensorProduct

theorem realDenominatorGrid_exists_rational {ι : Type*} (l : ℕ) (hl : 0 < l)
    (x : ι → ℝ) (hx : x ∈ realDenominatorGrid l) :
    ∃ y : ι → ℚ, y ∈ denominatorGrid l ∧ (fun i => (y i : ℝ)) = x := by
  obtain ⟨z, hz⟩ := hx
  let y : ι → ℚ := fun i => (z i : ℚ) / l
  have hy : (fun i => (y i : ℝ)) = x := by
    funext i
    change (((z i : ℚ) / l : ℚ) : ℝ) = x i
    push_cast
    apply (div_eq_iff (show (l : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hl.ne')).mpr
    have hi := congrFun hz i
    change (z i : ℝ) = (l : ℝ) * x i at hi
    simpa only [mul_comm] using hi
  refine ⟨y, (real_cast_mem_denominatorGrid_iff l y).mp ?_, hy⟩
  rw [hy]
  exact ⟨z, hz⟩

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℚ L]

omit [Fintype ι] in
theorem real_grid_exists_rationalLieInclusion [Finite ι] (e : Basis ι ℚ L) (l : ℕ) (hl : 0 < l)
    (x : ℝ ⊗[ℚ] L) (hx : (e.baseChange ℝ).equivFun x ∈ realDenominatorGrid l) :
    ∃ a : L, e.equivFun a ∈ denominatorGrid l ∧ rationalLieInclusion a = x := by
  let _ := Fintype.ofFinite ι
  obtain ⟨y, hy, heq⟩ := realDenominatorGrid_exists_rational l hl _ hx
  refine ⟨e.equivFun.symm y, ?_, ?_⟩
  · simpa only [LinearEquiv.apply_symm_apply] using hy
  · apply (e.baseChange ℝ).equivFun.injective
    funext i
    calc
      _ = (e.equivFun (e.equivFun.symm y) i : ℝ) :=
        rationalLieInclusion_coordinates e (e.equivFun.symm y) i
      _ = (y i : ℝ) := by rw [LinearEquiv.apply_symm_apply]
      _ = _ := congrFun heq i

namespace NilpotentLieBCHGroup

variable {s : ℕ} {hnil : LieModule.lowerCentralSeries ℚ L L s = ⊥}

omit [Fintype ι] in
theorem realification_grid_iff [Finite ι] (e : Basis ι ℚ L) (l : ℕ) (hl : 0 < l)
    (g : NilpotentLieBCHGroup (ℝ ⊗[ℚ] L) s (realification_lowerCentralSeries_eq_bot hnil)) :
    (e.baseChange ℝ).equivFun g.coord ∈ realDenominatorGrid l ↔
      ∃ a : NilpotentLieBCHGroup L s hnil,
        e.equivFun a.coord ∈ denominatorGrid l ∧ realificationHom a = g := by
  let _ := Fintype.ofFinite ι
  constructor
  · intro hg
    obtain ⟨a, ha, heq⟩ := real_grid_exists_rationalLieInclusion e l hl g.coord hg
    exact ⟨⟨a⟩, ha, ext heq⟩
  · rintro ⟨a, ha, rfl⟩
    rw [realificationHom_coordinates, real_cast_mem_denominatorGrid_iff]
    exact ha

end NilpotentLieBCHGroup
end Erdos3

end

end OAI
