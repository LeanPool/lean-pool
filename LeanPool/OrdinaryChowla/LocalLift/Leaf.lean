/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.LocalLift.Native
public import LeanPool.OrdinaryChowla.LocalSieve.Terminal
public import LeanPool.OrdinaryChowla.LocalSieve.Manifold
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
import Mathlib.RingTheory.Flat.Equalizer

/-! # The native zero-kernel comparison -/

@[expose] public section
noncomputable section
open Module OAI.Erdos3 OAI.Erdos3.VectorPolynomial
open scoped TensorProduct
namespace Chowla.LocalLift

variable {L M : Type*} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {s d e k : ℕ} {p : ℝ}
  [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)]
  {D : RationalFilteredNilmanifold L s d} {B : RationalFilteredNilmanifold M s e}
  {π : L →ₗ⁅ℚ⁆ M}

theorem Data.injective (h : Data D B π k p) (hi : Function.Injective π) :
    Function.Injective h.orbit.π := by
  have hreal : Function.Injective (realificationLieHom π) :=
    Module.Flat.lTensor_preserves_injective_linearMap (M := ℝ) π.toLinearMap hi
  intro u v he
  apply Subtype.ext
  apply NilpotentLieBCHGroup.ext
  change u.log = v.log
  apply coefficients.injective
  apply Finsupp.ext
  intro a
  apply hreal
  have hh := congrArg (fun g : Transport.Orbit B.filtration.realification =>
    coefficients g.log a) he
  change coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers u).log a =
    coefficients (Direct.projectOrbit D.filtration B.filtration π h.layers v).log a at hh
  rw [Direct.projectOrbit_log, Direct.projectOrbit_log, coefficients_map, coefficients_map] at hh
  exact hh

omit [TopologicalSpace (ℝ ⊗[ℚ] L)] [IsTopologicalAddGroup (ℝ ⊗[ℚ] L)]
  [ContinuousSMul ℝ (ℝ ⊗[ℚ] L)] [T2Space (ℝ ⊗[ℚ] L)] in
theorem Data.inj_of_zero (h : Data D B π 0 p) : Function.Injective π := by
  have : Module.Finite ℚ L := Module.Finite.of_basis D.basis
  exact LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp (Nat.eq_zero_of_le_zero h.kernel))

theorem Comparison.zero (s : ℕ) : ∃ C, 2 ≤ C ∧ Comparison s 0 C := by
  obtain ⟨C, hC, hs⟩ := LocalSieve.bch_uniform_power s
  refine ⟨C, hC, ?_⟩
  intro L M _ _ _ _ _ _ _ _ d e D B π p hp A P H₀ H Q T
    hP hH hQ hT hq ht hlog _ hsize g hg
  obtain ⟨u, hu⟩ := hg
  have hp₀ : 0 ≤ p := by linarith
  have hsc (i j k) :
      RationalHeightLE (lieStructureConstants D.basis i j k) ⌊Real.exp p⌋₊ := by
    obtain ⟨ha, hb⟩ := (rationalLogHeight_le_iff ..).mp (A.source.2.2.1 i j k)
    exact ⟨Nat.le_floor ha, Nat.le_floor hb⟩
  let := D.metricSpace
  have uni := hs D.basis D.filtration.lowerCentralSeries_eq_bot D.lattice
    D.grid _ p D.grid_pos D.inner_grid D.outer_grid hsc hp₀
    (by simpa only [Fintype.card_fin] using A.source.1) (Nat.floor_le (Real.exp_pos p).le)
    A.source.2.1 P H₀ H Q T hP hH hQ hT hq ht hlog hsize (A.orbit.read u)
  refine LocalSieve.Uniform.terminal u hu (A.injective A.inj_of_zero)
    (Transport.progression D.filtration.realification) ?_ ?_ uni
  · intro q b
    rw [← hu]
    exact Direct.projectOrbit_progression _ _ _ A.layers _ _ _
  · exact fun q b n => A.progression_read q b u n

end Chowla.LocalLift
