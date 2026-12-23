/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.Dot
public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceGrad
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents
import LeanPool.SolaUnique.Library.Classical.SobolevDual.LpDuality
import LeanPool.SolaUnique.Library.DMOP.ForwardLevels.Dual
import LeanPool.SolaUnique.Paper.Existence.GL.ClosedGradientRange
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Gradient representation of a Dirichlet load (`eq:GL`)

In the Dirichlet setting of Subsection `dirichletsec`
(`𝓜 = Ω`, `V = W^{1,p}_0(Ω)`, a fixed `ℒ ∈ W^{-1,p'}`): "By Poincaré's inequality
the map `φ ↦ Dφ` is an isomorphism of `W^{1,p}_0(Ω)` onto a closed subspace of `L^p(Ω; ℝⁿ)`; by
the Hahn–Banach theorem there exists `G_ℒ ∈ L^{p'}(Ω; ℝⁿ)` such that
`ℒ(φ) = ∫_Ω G_ℒ · Dφ dx` holds for all `φ ∈ W^{1,p}_0(Ω)` (eq:GL). We fix such a `G_ℒ`."

The statement uses only `Ω` (bounded, connected, Lipschitz; Section 1.2), `2 < p < n` and the
load `ℒ`, a continuous linear functional on `V = Problem.dirichlet.testSubmodule Ω p`; the field
`a`, the trace `g` and the measure `μ` of the section are not used. `G_ℒ ∈ L^{p'}(Ω; ℝⁿ)` is
`MemLp` with the exponent `p' = conjExponent n p hp hpn`; with `Dφ ∈ L^p`, the integrand is
integrable. The conclusion has exactly the form of the hypotheses `_hGℒ`, `_hGℒeq` of
`IsBoundaryAction` (`eq:DU`). No norm bound and no uniqueness is asserted; "we fix such a
`G_ℒ`" is the user's choice of a witness.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:GL`: every `ℒ ∈ W^{-1,p'}` is `φ ↦ ∫_Ω G_ℒ · Dφ` for some
`G_ℒ ∈ L^{p'}(Ω; ℝⁿ)`. -/
theorem eq_GL {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (_hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) :
    ∃ Gℒ : (Fin n → ℝ) → (Fin n → ℝ),
      MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact _hΩb.measure_lt_top⟩
  obtain ⟨_, e, he, htransport⟩ := eq_GL.closed_gradient_range Ω _hΩb _hΩc _hΩL p hp hpn
  obtain ⟨F, hF⟩ := htransport ℒ
  obtain ⟨g, hg, _⟩ := exists_extension_norm_eq _ F
  have hp₁ : 1 < p := lt_trans (by norm_num) hp
  obtain ⟨G, hG, _⟩ := exists_lp_inner_density_norm_eq hp₁ g
  refine ⟨fun x => WithLp.ofLp (G x), ?_, fun φ => ?_⟩
  · exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' (Lp.memLp G)
  · calc
      ℒ φ = F (e φ) := (hF φ).symm
      _ = g (e φ).val := (hg (e φ)).symm
      _ = ∫ x in (Ω : Set (Fin n → ℝ)), inner ℝ (G x) ((φ : SobolevSpace Ω p).grad x) := by
        rw [he φ, hG]
      _ = _ := by
        congr 1
        funext x
        exact DMOP.DL2_inner_toLp (WithLp.ofLp (G x)) ((φ : SobolevSpace Ω p).grad x)

end PLaplace.Paper

end
