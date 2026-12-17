/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Minimax.Factors
public import LeanPool.OrdinaryChowla.Minimax.Branches
public import LeanPool.OrdinaryChowla.LocalLift.Split
public import LeanPool.OrdinaryChowla.LocalLift.QuotientBranch

/-! # The dichotomy for a local lift

Each lift either has an admissible central average or factors through
one of the small rational subgroups missing the central direction.
This is the covering hypothesis for subgroup_step.
-/

@[expose] public section
noncomputable section
open OAI.Erdos3
open Real (exp)
open scoped TensorProduct

namespace Chowla.Minimax
open LocalLift Vertical Law

universe u
variable {L : Type u} {M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k P H Q : ℕ} {u T : ℝ}
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]

theorem dichotomy {C : ℕ} (crit : StepDrop.Criterion.{u} s C)
    (a : Data D B π (k + 1) u) (w : Fin d → ℕ) (hw : ∀ j, D.filtration.layer j =
      Submodule.span ℚ (D.basis '' {i | j ≤ w i}))
    (v : L) (hz : ∀ y : L, ⁅v, y⁆ = 0)
    (hu : 2 ≤ u) (hv : ∀ i, rationalLogHeight (D.basis.repr v i) ≤ u)
    (hQ : (Q : ℝ) ≤ exp u) (hT : 1 ≤ T) (ht : T ≤ exp u)
    (hroom : exp ((verticalSize u + C) ^ C) ≤ H) (hH : 2 ≤ H)
    (g : Transport.Orbit B.filtration.realification) :
    let := D.metricSpace
    let l := Transport.progression B.filtration.realification
    let Z := a.orbit.problem l g (P * H) Q
    let z := (verticalSize u + C) ^ C
    ∀ p ∈ primes P, ∀ (b : Fin p) F, Z.allowed F → ∀ y ∈ Z.localLifts p b,
      a.orbit.averaged l g (P * H) Q (Central.action D v hz) (1 / (2 * T)) p b F y ∨
        ∃ K, StepDrop.Small D K z ∧ v ∉ K ∧
          a.orbit.factors l g (P * H) Q (subgroupOrbit D.filtration K)
            (Transport.Quality D.filtration D.basis H ⌈exp z⌉₊) p b F y := by
  intro _ l Z z
  rintro p hp b F hF _ ⟨x, hx, rfl⟩
  apply Classical.or_iff_not_imp_left.mpr
  intro h
  unfold Orbit.averaged at h
  obtain ⟨K, hK, hvK, hs⟩ := LocalLift.split crit D w hw v hz hu a.source hv hQ hT ht hroom hH
    hp b x F hF (lt_of_not_ge h)
  have hpos : 0 < (H : ℝ) := by exact_mod_cast (show 0 < H by omega)
  exact ⟨K, hK, hvK, factors_of_split (N:=P * H) (Q:=Q) (b:=b) (g:=g) (x:=x) a hpos hs hx F⟩

end Chowla.Minimax
