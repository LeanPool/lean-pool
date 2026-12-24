/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Through
public import LeanPool.OrdinaryChowla.StepDrop.Outer
public import LeanPool.OrdinaryChowla.StepDrop.Section
public import LeanPool.OrdinaryChowla.StepDrop.Transport
public import LeanPool.OrdinaryChowla.StepDrop.Progression

/-! # Data of one drop in filtration length

A vertical component of the input observable is passed to a quotient
of a refiltered subgroup. The identities retain the full observable
on that subgroup and the exact group polynomial. -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct BigOperators

namespace Chowla.StepDrop

universe u

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L (s + 1) d)
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

/-- Keep the orbit and all translation eigenrelations of the original observable. -/
def Preserves (T U : D.Niltest wt) : Prop :=
  U.orbit = T.orbit ∧ ∀ (z : D.RealGroup) (c : ℂ),
    (∀ x, T.observable (z • x) = c * T.observable x) →
     ∀ x, U.observable (z • x) = c * U.observable x

theorem Preserves.transfer {T U : D.Niltest wt} (h : Preserves D T U)
    {H p : ℝ} (hU : Conclusion D U H p) : Conclusion D T H p := by
  obtain ⟨K, hK, hz, hg⟩ := hU
  refine ⟨K, hK, fun z hzm hc c hu => hz z hzm hc c (h.2 z c hu), ?_⟩
  have he : traj D U = traj D T :=
    congrArg (D.filtration.realification.polynomialOrbitCoordinates wt) h.1
  rwa [he] at hg

/-- Factorization of a niltest through a quotient of smaller step retaining bias on a
progression. -/
structure Branch (T : D.Niltest wt) (H p : ℝ) where
  /-- Lie algebra of the intermediate geometry. -/
  M : Type u
  /-- Lie ring structure on the intermediate algebra. -/
  [ring : LieRing M]
  /-- Rational Lie algebra structure on the intermediate algebra. -/
  [alg : LieAlgebra ℚ M]
  /-- Dimension of the intermediate model. -/
  e : ℕ
  /-- Intermediate filtered nilmanifold embedded in the original model. -/
  E : RationalFilteredNilmanifold M (s + 1) e
  cost : E.GeometryComplexityLE p
  /-- Dimension after quotienting by the top layer. -/
  f : ℕ
  /-- Topology on the realification of the top-layer quotient. -/
  [topology : TopologicalSpace (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]
  [add : IsTopologicalAddGroup (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]
  [smul : ContinuousSMul ℝ (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]
  [hausdorff : T2Space (ℝ ⊗[ℚ] (M ⧸ E.filtration.layerIdeal (s + 1)))]
  /-- Model on the quotient by the highest filtration layer. -/
  Q : RationalFilteredNilmanifold (M ⧸ E.filtration.layerIdeal (s + 1)) s f
  top : Q.filtration = E.filtration.quotientTop
  /-- Weights exhibiting the quotient basis as adapted to its filtration. -/
  w : Fin f → ℕ
  adapted : ∀ j, Q.filtration.layer j = Submodule.span ℚ (Q.basis '' {i | j ≤ w i})
  /-- Filtered Lie algebra map to the original geometry. -/
  φ : M →ₗ⁅ℚ⁆ L
  filtered : Filtered E.filtration D.filtration φ.toLinearMap
  inj : Function.Injective (realificationLieHom φ)
  embedding : MatrixBound E D φ.toLinearMap p
  projection : MatrixBound E Q (topProjection E.filtration).toLinearMap p
  /-- Niltest on the quotient of smaller step. -/
  S : Q.Niltest wt
  complexity : S.ComplexityLE p
  /-- Starting point of the progression on which the quotient test is biased. -/
  a : ℤ
  /-- Positive stride of that progression. -/
  q : ℕ
  /-- Number of terms retained on the progression. -/
  n : ℕ
  shift : |(a : ℝ)| ≤ Real.exp p * H
  pos : 0 < q
  stride : (q : ℝ) ≤ Real.exp p
  lower : Real.exp (-p) * H ≤ n
  upper : (n : ℝ) ≤ Real.exp p * H
  bias : Bias Q S a q n p
  /-- Fixed left translate relating the two observables. -/
  left : D.RealGroup
  /-- Fixed right translate relating the two observables. -/
  right : D.RealGroup
  obs : ∀ x : E.RealGroup,
    S.observable (QuotientGroup.mk (groupMap Q E.filtration (topProjection E.filtration) x)) =
    T.observable (QuotientGroup.mk (left * groupMap D E.filtration φ x * right))
  /-- Intermediate polynomial trajectory projecting to the quotient test. -/
  Y : PolyGroup E.filtration.realification
  curve : traj Q S = push E.filtration Q.filtration (topProjection E.filtration)
    (by rw [top]; exact topProjection_filtered E.filtration) Y
  /-- Left outer factor of the original polynomial trajectory. -/
  X : PolyGroup D.filtration.realification
  /-- Right outer factor of the original polynomial trajectory. -/
  Z : PolyGroup D.filtration.realification
  outer : Outer D H p X Z
  exactness : X * push E.filtration D.filtration φ filtered Y * Z = traj D T

/-- A biased test admits one step of the reduction while preserving its translation
eigenrelations. -/
def Single (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
    [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
    (D : RationalFilteredNilmanifold L (s + 1) d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ (T : D.Niltest wt) (n : ℕ) (p H : ℝ),
    1 ≤ p → T.ComplexityLE p → Real.exp ((p + C) ^ C) ≤ H →
    Real.exp (-p) * H ≤ n → (n : ℝ) ≤ Real.exp p * H →
    Real.exp (-p) ≤ ‖𝔼 i ∈ Finset.range n, T.eval (fun _ => i)‖ →
    ∃ U : D.Niltest wt, Preserves D T U ∧ Nonempty (Branch D U H ((p + C) ^ C))

end Chowla.StepDrop
