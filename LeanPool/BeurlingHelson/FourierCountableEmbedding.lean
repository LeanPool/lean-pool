/-
Copyright (c) 2026 John Tripodo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: John Tripodo
-/
-- Modified by Lean Pool for its public library.

module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Tactic

/-! # Real embeddings of countable groups -/

@[expose] public section
namespace FourierBank

noncomputable section
namespace FourierCountableEmbedding
open scoped nonZeroDivisors Cardinal
open Cardinal

/-- Any countable torsion-free additive group embeds additively into the reals.
The proof is algebraic rational localization and dimension comparison. -/
theorem exists_injective_real_hom (G : Type) [AddCommGroup G] [Countable G]
    [Module.IsTorsionFree ℤ G] :
    ∃ f : G →+ ℝ, Function.Injective f := by
  classical
  let S := (nonZeroDivisors ℤ)
  let V := LocalizedModule S G
  let i := LocalizedModule.mkLinearMap S G
  have hi : Function.Injective i := by
    intro x y h
    change LocalizedModule.mk x (1:S)=LocalizedModule.mk y (1:S) at h
    obtain ⟨r,hr⟩:=LocalizedModule.mk_eq.mp h
    simp only [one_smul] at hr
    exact Module.IsTorsionFree.isSMulRegular (r := (r:ℤ))
        (isRegular_iff_ne_zero.mpr (nonZeroDivisors.ne_zero r.property)) hr
  let : Module ℚ V := LocalizedModule.moduleOfIsLocalization
  have hs : Function.Surjective (fun p : G × S => LocalizedModule.mk p.1 p.2) := by
    intro x
    induction x using LocalizedModule.induction_on with
    | _ g s => exact ⟨(g,s),rfl⟩
  let : Countable V := hs.countable
  have hr : Module.rank ℚ V < Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    exact (rank_le_card ℚ V).trans_lt
        ((Cardinal.mk_le_aleph0_iff.mpr inferInstance).trans_lt Cardinal.aleph0_lt_continuum)
  obtain ⟨j,hj⟩ := Module.Free.exists_linearMap_injective_of_rank_lt hr
  exact ⟨j.toAddMonoidHom.comp i.toAddMonoidHom,hj.comp hi⟩

end FourierCountableEmbedding

end
end FourierBank
