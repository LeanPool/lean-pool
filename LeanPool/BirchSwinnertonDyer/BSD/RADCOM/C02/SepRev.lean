/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Window.RevStage
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.SepMetric

/-!
# Reversing metric separation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.Sep

open OAI.NumberTheory.HeckeWeil AR G

/-- The dual of the mixer `g` on the product slots. -/
def dualMixer {k D : ℕ} [NeZero k] [NeZero D] (g : Mixer k D) : Mixer k D :=
  ((slots k).prod (slots D)).dual g

/-- The request with every test mixer replaced by its dual. -/
def Request.dual (r : Request) : Request :=
  { r with tests := fun i => { r.tests i with g := dualMixer (r.tests i).g } }

theorem dual_transpose (D : ℕ) [NeZero D] : dualMixer (transpose D) = transpose D := by
  unfold dualMixer
  apply LinearEquiv.toLinearMap_injective
  apply LinearMap.toMatrix'.injective
  rw [Slots.toMatrix'_dual]
  ext i j
  rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
  simp only [transpose, LinearEquiv.symm_mk, LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply,
      Prod.swap_eq_iff_eq_swap]
  congr 1
  exact propext (Prod.swap_eq_iff_eq_swap.symm.trans eq_comm)

theorem StageSep.rev {P : Type} {ν : P → ℝ} {D₀ : ℕ → ℕ} {S : Stage ν}
    (h : StageSep D₀ S) (w : S.Windows) : StageSep D₀ (S.rev w) := by
  intro r hr
  obtain ⟨A, X, lo, hi, h0, hm⟩ := h r.dual hr
  refine ⟨A, revPt X, ?_, lo, h0, fun _ => hm.upper _, ?_⟩
  · change X ≤ shift 0 (- -20)
    simpa using hi
  · change _ ≤ displ X _ (dualMixer (transpose r.dual.D))
    rw [dual_transpose]
    exact hm.lower

end OAI.NumberTheory.BSD.RADCOM.Sep
