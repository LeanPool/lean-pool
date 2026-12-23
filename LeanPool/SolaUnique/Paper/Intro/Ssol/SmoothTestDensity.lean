/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.ProblemIsSmoothTest
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
import LeanPool.SolaUnique.Library.Potential.WolffEnergyDual.TestDensity
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity

/-! # Ssol: Smooth Test Density -/

public section

open Filter MeasureTheory Topology

namespace PLaplace.Paper

/-- `ssol#smooth-test-density`. Every element of the Dirichlet test
space is a Sobolev norm limit of compactly supported smooth tests. Every element of the
Neumann test space is a Sobolev norm limit of restrictions of ambient smooth tests. -/
theorem ssol.smooth_test_density {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (_hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    (∀ w : Problem.dirichlet.testSubmodule Ω p,
      ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (z : ℕ → Problem.dirichlet.testSubmodule Ω p),
        (∀ j, Problem.dirichlet.IsSmoothTest Ω (φ j) ∧
          (z j : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ j ∧
          (fun x => WithLp.ofLp ((z j : SobolevSpace Ω p).grad x))
            =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              (fun x i => fderiv ℝ (φ j) x (Pi.single i 1))) ∧
        Tendsto z atTop (𝓝 w)) ∧
    (∀ w : Problem.neumann.testSubmodule Ω p,
      ∃ (φ : ℕ → (Fin n → ℝ) → ℝ) (z : ℕ → Problem.neumann.testSubmodule Ω p),
        (∀ j, Problem.neumann.IsSmoothTest Ω (φ j) ∧
          (z j : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ j ∧
          (fun x => WithLp.ofLp ((z j : SobolevSpace Ω p).grad x))
            =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
              (fun x i => fderiv ℝ (φ j) x (Pi.single i 1))) ∧
        Tendsto z atTop (𝓝 w)) := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  constructor
  · intro w
    obtain ⟨φ, z, hφ, hz⟩ := exists_tendsto_smoothTest Ω p w
    refine ⟨φ, z, fun j => ?_, hz⟩
    obtain ⟨hs, hc, hΩ, hv, hg⟩ := hφ j
    exact ⟨⟨hs, hc, hΩ⟩, hv, hg⟩
  · intro w
    obtain ⟨φ, _, _, t, hφ, _, _, ht, _⟩ :=
      exists_ambient_smooth_approx Ω hΩb hΩL p (w : SobolevSpace Ω p)
    refine ⟨φ, fun j => ⟨t j, Submodule.mem_top⟩, fun j => ?_, tendsto_subtype_rng.2 ht⟩
    obtain ⟨hs, _, _, _, hv, hg⟩ := hφ j
    exact ⟨hs, hv, hg⟩

end PLaplace.Paper

end
