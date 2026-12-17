/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Data
public import LeanPool.OrdinaryChowla.LocalLift.Affine
public import LeanPool.OrdinaryChowla.Direct.Projection
public import LeanPool.OrdinaryChowla.OrbitNet.Orbit

/-! # The native orbit problem and target comparison -/

@[expose] public section
noncomputable section
open OAI.Erdos3
open scoped TensorProduct
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

namespace Data

/-- Orbit data given by projection to the base and evaluation on the original nilmanifold. -/
def orbit (h : Data D B π k p) :
    Orbit (Transport.Orbit B.filtration.realification)
      (Transport.Orbit D.filtration.realification) D.Space :=
  letI := D.metricSpace
  { π := Direct.projectOrbit D.filtration B.filtration π h.layers
    read := fun g n => OrbitNet.point D.filtration.realification D.realLattice g n
    d := dist
    nonneg := fun _ _ => dist_nonneg }

end Data

/-- Bounds are in the native logarithmic scale. C is independent of
the ambient dimension, the trajectory and the test. -/
def Comparison (s k C : ℕ) : Prop :=
  ∀ {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
      [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
      [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
      {d e : ℕ} (D : RationalFilteredNilmanifold L s d)
      (B : RationalFilteredNilmanifold M s e) (π : L →ₗ⁅ℚ⁆ M)
      (p : ℝ), 2 ≤ p → ∀ (A : Data D B π k p) (P H₀ H Q : ℕ) (T : ℝ),
    H₀ ^ 2 ≤ P → H₀ ≤ H → 1 ≤ Q → 1 ≤ T → (Q : ℝ) ≤ Real.exp p → T ≤ Real.exp p →
      Real.log P ≤ (H₀ : ℝ) ^ (1 / 5 : ℝ) → (H₀ : ℝ) ^ (1 / 20 : ℝ) ≤ Real.log P →
      Real.exp ((p + C) ^ C) ≤ H₀ →
      ∀ g ∈ A.orbit.π.range,
        (A.orbit.problem (Transport.progression B.filtration.realification) g (P * H) Q).Holds
          (Law.primes P) (P * H) (1 / T) (1 / T)

namespace Data

theorem progression_read (h : Data D B π k p)
    (q : ℕ) (b : Fin q) (g : Transport.Orbit D.filtration.realification) (n : ℕ) :
    h.orbit.read (Transport.progression D.filtration.realification q b g) n =
      h.orbit.read g (b.val + q * n) := by
  simp only [orbit, OrbitNet.point, Transport.progression_eval, Nat.cast_add, Nat.cast_mul]

/-- Affine reindexing action on the projected orbit data. -/
def affine (h : Data D B π k p) :
    h.orbit.Affine (Transport.progression B.filtration.realification) where
  reindex a c := D.filtration.realification.polynomialOrbitSubstitute
    (Transport.affineSub a c) (Transport.affine_degree a c)
  read a c g n := by
    simp only [orbit, OrbitNet.point]
    congr 1
    apply D.filtration.realification.polynomialOrbitSubstitute_eval
    intro i
    simp [Transport.affineSub, add_comm]
  kernel a c g hg := by
    let l := B.filtration.realification.polynomialOrbitSubstitute
      (Transport.affineSub a c) (Transport.affine_degree a c)
    refine Eq.trans ?_ ((congrArg l hg).trans (map_one _))
    apply Subtype.ext
    apply NilpotentLieBCHGroup.ext
    exact VectorPolynomial.map_substitute _ _ _
  proj q b g := Direct.projectOrbit_progression _ _ _ h.layers q b g
  left u v w n he := by
    simp only [orbit, OrbitNet.point, map_mul] at he ⊢
    exact congrArg (fun x : D.Space => D.filtration.realification.polynomialOrbitEval
      (fun _ : Unit => 1) (fun _ => n) u • x) he

end Data
end Chowla.LocalLift
