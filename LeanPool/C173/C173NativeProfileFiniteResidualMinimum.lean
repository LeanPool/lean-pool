/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh project (AI-generated Lean proofs)
-/
module
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic.Module

/-! # Attained and positive finite nuisance residual in the physical Hilbert space -/
@[expose] public section
noncomputable section
open Set
namespace C173.Call47

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The exact nuisance combination for the printed ((A,B,C)) coordinates. -/
def nativeProfileNuisance (A U K : F) : (ℝ × ℝ × ℝ) →ₗ[ℝ] F where
  toFun z := z.1 • A + z.2.1 • U + z.2.2 • K
  map_add' x y := by
    change (x.1+y.1) • A+(x.2.1+y.2.1) • U+(x.2.2+y.2.2) • K = _
    simp only [add_smul]
    abel
  map_smul' a x := by
    change (a*x.1) • A+(a*x.2.1) • U+(a*x.2.2) • K = _
    simp only [mul_smul,smul_add,RingHom.id_apply]

/-- The printed nuisance residual has an attained positive minimum if
the measured four-probe annihilates all three actual nuisance vectors
and detects the original unprofiled contrast. No minimizer of the
nonlinear fixed-box likelihood is presumed. -/
theorem nativeProfile_nuisance_residual_minimum [CompleteSpace F]
    (A U K q : F) (probe : F →L[ℝ] ℝ)
    (hA : probe A = 0) (hU : probe U = 0) (hK : probe K = 0) (hq : probe q ≠ 0) :
    ∃ z : ℝ × ℝ × ℝ,
      let d := ‖q-nativeProfileNuisance A U K z‖
      0 < d ∧ ∀ w : ℝ × ℝ × ℝ, d ≤ ‖q-nativeProfileNuisance A U K w‖ := by
  let J := nativeProfileNuisance A U K
  let V := LinearMap.range J
  have hClosed : IsClosed (V : Set F) := V.isClosed_of_finiteDimensional
  obtain ⟨v,hv,hMin⟩ := V.exists_norm_eq_iInf_of_complete_subspace hClosed.isComplete q
  obtain ⟨z,hz⟩ := hv
  have hZero (w : ℝ × ℝ × ℝ) : probe (J w) = 0 := by
    change probe (w.1 • A+w.2.1 • U+w.2.2 • K) = _
    simp [map_add,hA,hU,hK]
  have hp : q-J z ≠ 0 := by
    intro hEq
    apply hq
    rw [sub_eq_zero.mp hEq,hZero]
  refine ⟨z,norm_pos_iff.mpr hp,?_⟩
  intro w
  change ‖q-J z‖ ≤ ‖q-J w‖
  rw [hz,hMin]
  have hb : BddBelow (range fun v : V ↦ ‖q-(v:F)‖) := ⟨0,by
    rintro _ ⟨x,rfl⟩
    exact norm_nonneg _⟩
  exact ciInf_le hb (⟨J w,⟨w,rfl⟩⟩ : V)

end C173.Call47
