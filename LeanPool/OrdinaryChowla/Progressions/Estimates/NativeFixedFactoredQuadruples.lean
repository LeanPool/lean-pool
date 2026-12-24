/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Adapted from openai/math, revision 0a7d702ba75db81ba09de7600adeefcd637588c1.
-- Modified for Lean Pool and the Lean 4.36 module system.

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.NativeSelectedCorrelators

/-! # Native Fixed Factored Quadruples -/

@[expose] public section
namespace OAI

section

namespace Erdos3.NativeCorrelationStructure

open scoped BigOperators TensorProduct

attribute [local instance] NativeVectorCorrelation.lie NativeVectorCorrelation.algebra
  NativeVectorCorrelation.topology NativeVectorCorrelation.topologicalAdd
  NativeVectorCorrelation.continuousSMul NativeVectorCorrelation.hausdorff

variable {s r N : ℕ} [NeZero N] {p : ℝ} {f : ZMod N → ℂ}
  (W : NativeCorrelationStructure s r N p f)

/-- Cyclic mixed component chosen by the witness at the given shift. -/
noncomputable def selectedMixed (h : W.shifts) (x : ZMod N) : ℂ :=
  W.mixed.evalCyclic N (W.selectedWitness h).coordinate.1 (correlationInput h.val x)

/-- Rank component chosen by the same witness. -/
noncomputable def selectedRank (h : W.shifts) (x : ZMod N) : ℂ :=
  W.family.evalCyclic N (W.selectedWitness h).coordinate.2 h.val x

/-- Cyclic value of the selected lower-order witness. -/
noncomputable def selectedLower (h : W.shifts) (x : ZMod N) : ℂ :=
  (W.selectedWitness h).test.evalCyclic N (fun _ => x)

theorem selectedProduct_eq (h : W.shifts) (x : ZMod N) :
    W.selectedProduct h x = W.selectedMixed h x * W.selectedRank h x * W.selectedLower h x := rfl

theorem selectedProduct_fourPoint_factorization (h₁ h₂ h₃ h₄ : W.shifts) (a x : ZMod N) :
    fourPointProduct (W.selectedProduct h₁) (W.selectedProduct h₂)
      (W.selectedProduct h₃) (W.selectedProduct h₄) a x =
      fourPointProduct (W.selectedMixed h₁) (W.selectedMixed h₂)
        (W.selectedMixed h₃) (W.selectedMixed h₄) a x *
      fourPointProduct (W.selectedRank h₁) (W.selectedRank h₂)
        (W.selectedRank h₃) (W.selectedRank h₄) a x *
      fourPointProduct (W.selectedLower h₁) (W.selectedLower h₂)
        (W.selectedLower h₃) (W.selectedLower h₄) a x := by
  simp only [fourPointProduct, W.selectedProduct_eq, star_mul]
  ring

theorem selectedCorrelator_quadruple_factored (a h k : ZMod N)
    (h₁ : h ∈ W.shifts) (h₂ : h - a ∈ W.shifts)
    (h₃ : k ∈ W.shifts) (h₄ : k - a ∈ W.shifts) :
    additiveQuadrupleCorrelation W.selectedCorrelator a h k =
      ‖𝔼 x,
        fourPointProduct (W.selectedMixed ⟨h, h₁⟩) (W.selectedMixed ⟨h - a, h₂⟩)
          (W.selectedMixed ⟨k, h₃⟩) (W.selectedMixed ⟨k - a, h₄⟩) a x *
        fourPointProduct (W.selectedRank ⟨h, h₁⟩) (W.selectedRank ⟨h - a, h₂⟩)
          (W.selectedRank ⟨k, h₃⟩) (W.selectedRank ⟨k - a, h₄⟩) a x *
        fourPointProduct (W.selectedLower ⟨h, h₁⟩) (W.selectedLower ⟨h - a, h₂⟩)
          (W.selectedLower ⟨k, h₃⟩) (W.selectedLower ⟨k - a, h₄⟩) a x‖ := by
  unfold additiveQuadrupleCorrelation
  congr 1
  apply Finset.expect_congr rfl
  intro x _
  rw [W.selectedCorrelator_of_mem h h₁, W.selectedCorrelator_of_mem (h - a) h₂,
    W.selectedCorrelator_of_mem k h₃, W.selectedCorrelator_of_mem (k - a) h₄]
  exact W.selectedProduct_fourPoint_factorization ⟨h, h₁⟩ ⟨h - a, h₂⟩ ⟨k, h₃⟩ ⟨k - a, h₄⟩ a x

end Erdos3.NativeCorrelationStructure

end

end OAI
