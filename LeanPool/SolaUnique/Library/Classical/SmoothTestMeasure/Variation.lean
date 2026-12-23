/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Defs
public import LeanPool.SolaUnique.Library.Classical.SmoothTestMeasure.Density
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.Variation
public import LeanPool.SolaUnique.Library.Measure.SignedRadon.SignedRiesz
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.VectorMeasure.Integral
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import LeanPool.SolaUnique.Library.Common.Sobolev.MeasureBasics

/-!
# The continuous extension of a test functional and its variation norm

For bounded open `Ω`, a linear functional `T` on the smooth tests `smoothTestSubmodule P Ω hΩ`
with `|T φ| ≤ M ‖φ‖`, represented on the tests by a finite signed measure `σ` on the carrier
`P.carrier Ω`, extends to the continuous functional `L f = ∫ f dσ` on `C₀(P.carrier Ω, ℝ)`, and
`‖L‖ = |σ|(carrier) = sup {|T φ|: ‖φ‖ ≤ 1} ≤ M` (`PLaplace.smooth_test_extension_variation`).

The route: `PLaplace.Radon.c0Action_bijective` gives `L`; `PLaplace.Radon.norm_c0Action` gives
`‖L‖ = |σ|(carrier)`; a bound `|L φ| ≤ c ‖φ‖` on the dense (`PLaplace.dense_smooth_testSpace`)
test submodule passes to all of `C₀` by continuity (`PLaplace.M3_opNorm_le_of_dense`). With
`c = M` this gives `‖L‖ ≤ M`; with `c` the test supremum (a test `φ ≠ 0` rescaled to `φ / ‖φ‖`)
it gives `‖L‖ ≤ sup`, and `|T φ| = |L φ| ≤ ‖L‖` for `‖φ‖ ≤ 1` gives the converse.
-/

public section

open MeasureTheory
open scoped ZeroAtInfty

namespace PLaplace

section M3Helpers

/-- A bound `‖L x‖ ≤ c ‖x‖` on a dense set bounds the operator norm of a continuous functional. -/
theorem M3_opNorm_le_of_dense {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : StrongDual ℝ E) {D : Set E} (hD : Dense D) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x ∈ D, ‖L x‖ ≤ c * ‖x‖) : ‖L‖ ≤ c := by
  refine ContinuousLinearMap.opNorm_le_bound _ hc fun x => ?_
  have hcl : IsClosed {x : E | ‖L x‖ ≤ c * ‖x‖} :=
    isClosed_le L.continuous.norm (continuous_const.mul continuous_norm)
  exact hcl.closure_subset_iff.2 h (hD x)

end M3Helpers

/-- If `σ` represents `T` on the smooth tests and `|T φ| ≤ M ‖φ‖`, then the continuous extension of
`T` to `C₀` is integration against `σ`, and its operator norm, the variation mass of `σ` and the
supremum of `|T φ|` over the test unit ball coincide and are at most `M`. -/
theorem smooth_test_extension_variation {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ)) (hΩ : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (T : smoothTestSubmodule P Ω hΩ →ₗ[ℝ] ℝ) (M : NNReal) (σ : SignedMeasure (P.carrier Ω))
    (hσ : ∀ φ : smoothTestSubmodule P Ω hΩ, T φ = ∫ᵛ x, (φ : C₀(P.carrier Ω, ℝ)) x ∂<•σ)
    (hT : ∀ φ : smoothTestSubmodule P Ω hΩ, |T φ| ≤ (M : ℝ) * ‖(φ : C₀(P.carrier Ω, ℝ))‖) :
    ∃ L : StrongDual ℝ C₀(P.carrier Ω, ℝ),
      (∀ φ : smoothTestSubmodule P Ω hΩ, L φ = T φ) ∧
      (∀ f : C₀(P.carrier Ω, ℝ), L f = ∫ᵛ x, f x ∂<•σ) ∧
      ‖L‖ = σ.totalVariation.real Set.univ ∧
      σ.totalVariation.real Set.univ =
        sSup {z : ℝ | ∃ φ : smoothTestSubmodule P Ω hΩ,
          ‖(φ : C₀(P.carrier Ω, ℝ))‖ ≤ 1 ∧ z = |T φ|} ∧
      σ.totalVariation.real Set.univ ≤ (M : ℝ) := by
  have := locallyCompactSpace_problemCarrier P Ω
  obtain ⟨L, hL⟩ := Radon.c0Action_bijective.1 σ
  have hLT : ∀ φ : smoothTestSubmodule P Ω hΩ, L φ = T φ := fun φ => by rw [hL, hσ]
  have hnorm : ‖L‖ = σ.totalVariation.real Set.univ := Radon.norm_c0Action σ L hL
  have hD := dense_smooth_testSpace P Ω hΩ
  set S := {z : ℝ | ∃ φ : smoothTestSubmodule P Ω hΩ,
    ‖(φ : C₀(P.carrier Ω, ℝ))‖ ≤ 1 ∧ z = |T φ|} with hS
  have hS0 : (0 : ℝ) ∈ S := ⟨0, by simp, by simp⟩
  have hSle : ∀ z ∈ S, z ≤ ‖L‖ := by
    rintro z ⟨φ, hφ, rfl⟩
    rw [← hLT, ← Real.norm_eq_abs]
    calc ‖L φ‖ ≤ ‖L‖ * ‖(φ : C₀(P.carrier Ω, ℝ))‖ := L.le_opNorm _
      _ ≤ ‖L‖ * 1 := by gcongr
      _ = ‖L‖ := mul_one _
  have hSbdd : BddAbove S := ⟨‖L‖, hSle⟩
  have hsup0 : 0 ≤ sSup S := le_csSup hSbdd hS0
  have hLsup : ‖L‖ ≤ sSup S := by
    refine M3_opNorm_le_of_dense L hD hsup0 fun f hf => ?_
    lift f to smoothTestSubmodule P Ω hΩ using hf
    rcases eq_or_ne (f : C₀(P.carrier Ω, ℝ)) 0 with h0 | h0
    · rw [h0, map_zero]; simp
    have hpos : 0 < ‖(f : C₀(P.carrier Ω, ℝ))‖ := norm_pos_iff.2 h0
    have hmem : |T (‖(f : C₀(P.carrier Ω, ℝ))‖⁻¹ • f)| ∈ S := by
      refine ⟨‖(f : C₀(P.carrier Ω, ℝ))‖⁻¹ • f, ?_, rfl⟩
      rw [Submodule.coe_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne']
    have h1 := le_csSup hSbdd hmem
    rw [map_smul, smul_eq_mul, abs_mul, abs_inv, abs_norm, ← hLT, ← Real.norm_eq_abs,
      inv_mul_le_iff₀ hpos] at h1
    rwa [mul_comm]
  have hLM : ‖L‖ ≤ (M : ℝ) := by
    refine M3_opNorm_le_of_dense L hD M.coe_nonneg fun f hf => ?_
    lift f to smoothTestSubmodule P Ω hΩ using hf
    rw [hLT, Real.norm_eq_abs]
    exact hT f
  refine ⟨L, hLT, hL, hnorm, ?_, hnorm ▸ hLM⟩
  rw [← hnorm]
  exact le_antisymm hLsup (csSup_le ⟨0, hS0⟩ hSle)

end PLaplace

end
