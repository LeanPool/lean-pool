/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RealSubquotientEquiv

/-! # Transport of the central-character obstruction through a rational subgroup and quotient -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L M N : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [LieRing N] [LieAlgebra ℚ N]

/-- Pull back the quotient subgroup and then embed it in the original space. -/
def through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) : LieSubalgebra ℚ L :=
  (K.comap ψ).map φ

theorem real_comap (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) :
    realificationLieSubalgebra (K.comap ψ) =
      (realificationLieSubalgebra K).comap (realificationLieHom ψ) := by
  apply LieSubalgebra.toSubmodule_injective
  exact realification_comap K.toSubmodule ψ.toLinearMap

theorem mem_through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N) (K : LieSubalgebra ℚ N) (x : ℝ ⊗[ℚ] L) :
    x ∈ realificationLieSubalgebra (through φ ψ K) ↔
      ∃ y : ℝ ⊗[ℚ] M, realificationLieHom ψ y ∈ realificationLieSubalgebra K ∧
        realificationLieHom φ y = x := by
  rw [through, realificationLieSubalgebra_map, real_comap]
  rfl

variable {s t r d f : ℕ} (D : RationalFilteredNilmanifold L s d)
  (E : NilpotentLieFiltration M t) (Q : RationalFilteredNilmanifold N r f)

/-- Map on real groups induced by a Lie algebra homomorphism. -/
abbrev groupMap (φ : M →ₗ⁅ℚ⁆ L) : E.realification.Group →* D.RealGroup :=
  realificationMap (hnil := E.lowerCentralSeries_eq_bot)
    (hM := D.filtration.lowerCentralSeries_eq_bot) φ

variable [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  [TopologicalSpace (ℝ ⊗[ℚ] N)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] N)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] N)] [T2Space (ℝ ⊗[ℚ] N)]

theorem avoids_through (φ : M →ₗ⁅ℚ⁆ L) (ψ : M →ₗ⁅ℚ⁆ N)
    (hφ : Function.Injective (realificationLieHom φ))
    (hψ : Function.Surjective (realificationLieHom ψ))
    (T : D.Niltest wt) (S : Q.Niltest wt) (a b : D.RealGroup)
    (hobs : ∀ x : E.realification.Group,
      S.observable (QuotientGroup.mk (groupMap Q E ψ x)) =
      T.observable (QuotientGroup.mk (a * groupMap D E φ x * b)))
    (K : LieSubalgebra ℚ N) (hK : Avoids Q S K) :
    Avoids D T (through φ ψ K) := by
  have hinj : Function.Injective (groupMap D E φ) := fun _ _ h =>
    NilpotentLieBCHGroup.ext (hφ (congrArg (fun y : D.RealGroup => y.coord) h))
  have hsurj : Function.Surjective (groupMap Q E ψ) := by
    intro x
    obtain ⟨y, hy⟩ := hψ x.coord
    exact ⟨⟨y⟩, NilpotentLieBCHGroup.ext hy⟩
  intro z hz hcent c hc
  obtain ⟨y, hy, hyz⟩ := (mem_through φ ψ K z.coord).mp hz
  let w : E.realification.Group := ⟨y⟩
  have hw : groupMap D E φ w = z := NilpotentLieBCHGroup.ext hyz
  have hcomm (x : E.realification.Group) : Commute w x := by
    change w * x = x * w
    apply hinj
    rw [map_mul, map_mul, hw, (hcent _).eq]
  refine hK (groupMap Q E ψ w) hy ?_ c ?_
  · intro x
    obtain ⟨v, rfl⟩ := hsurj x
    exact (hcomm v).map _
  · intro x
    obtain ⟨v, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨v, rfl⟩ := hsurj v
    change S.observable (QuotientGroup.mk (groupMap Q E ψ w * groupMap Q E ψ v)) = _
    rw [← map_mul, hobs, hobs, map_mul, hw, ← mul_assoc, (hcent a).eq.symm,
      mul_assoc z a, mul_assoc z]
    exact hc (QuotientGroup.mk (a * groupMap D E φ v * b))

end Chowla.StepDrop
