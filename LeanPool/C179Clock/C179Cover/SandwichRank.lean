/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C179Clock.C179Cover.NativeLorentzScalar
public import Mathlib.LinearAlgebra.Matrix.Dual
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-! Appendix E: Sandwich Rank. -/

@[expose] public section
namespace C179Cover

open Matrix Set Module
noncomputable section

/-- The linear matrix readout formed by the row and column orbit vectors. -/
def realSandwichLinear (r c : Fin 3 → CoverVector) :
    CoverMatrix →ₗ[ℝ] (Fin 3 × Fin 3 → ℝ) where
  toFun X p := dotProduct (r p.1) (X.mulVec (c p.2))
  map_add' X Y := by
    funext p
    simp only [Matrix.add_mulVec, dotProduct_add, Pi.add_apply]
  map_smul' s X := by
    funext p
    simp only [Matrix.smul_mulVec, dotProduct_smul, RingHom.id_apply, Pi.smul_apply]

theorem real_sandwich_injective (r c : Fin 3 → CoverVector)
    (hr : Submodule.span ℝ (Set.range r) = ⊤)
    (hc : Submodule.span ℝ (Set.range c) = ⊤) :
    Function.Injective (realSandwichLinear r c) := by
  intro X Y h
  have hcj (j : Fin 3) : X.mulVec (c j) = Y.mulVec (c j) := by
    apply (dotProductEquiv ℝ (Fin 3)).injective
    apply LinearMap.ext_on_range hr
    intro i
    change dotProduct (X.mulVec (c j)) (r i) = dotProduct (Y.mulVec (c j)) (r i)
    rw [dotProduct_comm (X.mulVec (c j)), dotProduct_comm (Y.mulVec (c j))]
    exact congrFun h (i, j)
  have hMap : X.mulVecLin = Y.mulVecLin :=
    LinearMap.ext_on_range hc hcj
  apply Matrix.ext_iff_mulVec.2
  intro z
  exact congrArg (fun f : CoverVector →ₗ[ℝ] CoverVector => f z) hMap

theorem sandwich_rank_le_81 (K : Type*) [Field K] [Algebra K ℝ]
    (r c : Fin 3 → CoverVector)
    (hr : Submodule.span ℝ (Set.range r) = ⊤)
    (hc : Submodule.span ℝ (Set.range c) = ⊤)
    (W : Submodule K CoverMatrix) (U : Submodule K ℝ)
    [FiniteDimensional K U] (hU : finrank K U ≤ 9)
    (hEntries : ∀ (X : W) (i j : Fin 3), dotProduct (r i) (X.val.mulVec (c j)) ∈ U) :
    FiniteDimensional K W ∧ finrank K W ≤ 81 := by
  let F : CoverMatrix →ₗ[K] (Fin 3 × Fin 3 → ℝ) :=
    (realSandwichLinear r c).restrictScalars K
  let E : W →ₗ[K] (Fin 3 × Fin 3 → U) := {
    toFun := fun X p => ⟨F X.val p, hEntries X p.1 p.2⟩
    map_add' := by
      intro X Y
      funext p
      apply Subtype.ext
      exact congrFun (F.map_add X.val Y.val) p
    map_smul' := by
      intro s X
      funext p
      apply Subtype.ext
      exact congrFun (F.map_smul s X.val) p }
  have hE : Function.Injective E := by
    intro X Y h
    apply Subtype.ext
    apply real_sandwich_injective r c hr hc
    funext p
    exact congrArg (fun a : U => a.val) (congrFun h p)
  have hdim : finrank K (Fin 3 × Fin 3 → U) = 9 * finrank K U := by
    simp only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    rfl
  have hBound := LinearMap.finrank_le_finrank_of_injective hE
  rw [hdim] at hBound
  exact ⟨FiniteDimensional.of_injective E hE, by omega⟩

end
end C179Cover
