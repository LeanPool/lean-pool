/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyPairing
public import LeanPool.SolaUnique.Frozen.Sobolev.ProblemTestSubmodule
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.Analysis.Calculus.ContDiff.Defs

public import LeanPool.SolaUnique.Paper.Pure.DualApprox.Balance
public import LeanPool.SolaUnique.Paper.Pure.DualApprox.Separation

import LeanPool.SolaUnique.Library.Classical.SmoothMeasureApprox.Load
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.AmbientDensity
import LeanPool.SolaUnique.Paper.Pure.PureEq.UnitBump.Spec

/-! # Pure: Dual Approx -/

public section

open MeasureTheory Filter Topology
open scoped ContDiff

namespace PLaplace.Paper

private theorem energy_pairing_zero {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (P : Problem)
    (L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ)
    (hL : IsEnergyPairing P Ω hΩb hΩL p 0 L) : L = 0 := by
  have hzero (w : P.testSubmodule Ω p) (φ : (Fin n → ℝ) → ℝ)
      (hφ : P.IsSmoothTest Ω φ)
      (hw : (w : SobolevSpace Ω p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ) :
      L w = 0 := by
    obtain ⟨v, hv, _, hLv⟩ := hL φ hφ
    have heq : w = v := Subtype.ext (Y1_eq_of_value_eq (Lp.ext (hw.trans hv.symm)))
    rw [heq, hLv, VectorMeasure.integral_zero_vectorMeasure]
  cases P with
  | dirichlet =>
    exact Y3_eq_zero_of_generators L fun w ⟨φ, hd, hc, hs, hv, _⟩ =>
      hzero w φ ⟨hd, hc, hs⟩ hv
  | neumann =>
    ext w
    change L w = 0
    obtain ⟨φ, _, _, t, hφ, _, _, ht, _⟩ :=
      exists_ambient_smooth_approx Ω hΩb hΩL p (w : SobolevSpace Ω p)
    let wj (j : ℕ) : Problem.neumann.testSubmodule Ω p := ⟨t j, Submodule.mem_top⟩
    have hwj : Tendsto wj atTop (𝓝 w) := tendsto_subtype_rng.2 ht
    have hlim : Tendsto (fun j => L (wj j)) atTop (𝓝 (L w)) :=
      (L.continuous.tendsto w).comp hwj
    have hconst : (fun j => L (wj j)) = fun _ => 0 :=
      funext fun j => hzero (wj j) (φ j) (hφ j).1 (hφ j).2.2.2.2.1
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

private theorem neumann_dual_approx {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (α : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (hα : IsEnergyMeasure .neumann Ω hΩb p α) (hα₀ : α ≠ 0)
    (Lα : StrongDual ℝ (Problem.neumann.testSubmodule Ω p))
    (hLα : IsEnergyPairing .neumann Ω hΩb hΩL p α Lα) (ε : ℝ) (hε : 0 < ε) :
    ∃ f : (Fin n → ℝ) → ℝ, Problem.dirichlet.IsSmoothTest Ω f ∧
      eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        α.totalVariation Set.univ + ENNReal.ofReal ε ∧
      (∃ F : StrongDual ℝ (Problem.neumann.testSubmodule Ω p),
        (∀ φ : Problem.neumann.testSubmodule Ω p,
          F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x) ∧
        ‖F - Lα‖ ≤ ε) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)), f x = α Set.univ := by
  obtain ⟨η₀, hη₀⟩ := exists_isUnitBump Ω hΩc.nonempty
  obtain ⟨ε', hε', hbalance⟩ :=
    lem_dual_approx.balance p hp hpn (volume (Ω : Set (Fin n → ℝ))) η₀ ε hε
  obtain ⟨f₀, hf₀, hf₀M, F₀, hF₀, herr⟩ :=
    lem_dual_approx.separation Ω hΩb hΩc hΩL p hp hpn .neumann α hα hα₀ Lα hLα ε' hε'
  have hcorrected := hbalance Ω hΩb hΩc hΩL rfl hη₀ α hα Lα hLα f₀ hf₀ hf₀M F₀ hF₀ herr
  exact ⟨_, hcorrected⟩

/-- `lem:dual-approx`: approximation in the energy dual.
For an energy measure `α` on `𝓜`, with pairing `⟨α, ·⟩ ∈ V'`, and `ε > 0` there is
`f ∈ C_c^∞(Ω)` with `‖f‖_{L¹(Ω)} ≤ |α|(𝓜) + ε`, `‖f dx - α‖_{V'} ≤ ε` and, in the Neumann
problem, `∫_Ω f dx = α(Ω̄)`. The functional `f dx ∈ V'` is `φ ↦ ∫_Ω f φ dx`. -/
theorem lem_dual_approx {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n) (P : Problem)
    (α : SignedMeasure ↥(P.carrier Ω)) (hα : IsEnergyMeasure P Ω hΩb p α)
    (Lα : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ) (hLα : IsEnergyPairing P Ω hΩb hΩL p α Lα)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : (Fin n → ℝ) → ℝ,
      (ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ (Ω : Set (Fin n → ℝ))) ∧
      eLpNorm f 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤
        α.totalVariation Set.univ + ENNReal.ofReal ε ∧
      (∃ F : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ,
        (∀ φ : ↥(P.testSubmodule Ω p),
          F φ = ∫ x in (Ω : Set (Fin n → ℝ)), f x * (φ : SobolevSpace Ω p).value x) ∧
        ‖F - Lα‖ ≤ ε) ∧
      (P = .neumann → ∫ x in (Ω : Set (Fin n → ℝ)), f x = α Set.univ) := by
  by_cases hα₀ : α = 0
  · subst α
    let V := P.testSubmodule Ω p
    let iN : NormedAddCommGroup V := inferInstance
    let iS : NormedSpace ℝ V := inferInstance
    have hL₀ := energy_pairing_zero Ω hΩb hΩL p P Lα hLα
    refine ⟨0, isSmoothTest_zero .dirichlet Ω, by simp, ⟨0, fun _ => by simp, ?_⟩,
      fun _ => by simp⟩
    change ‖(0 : StrongDual ℝ V) - Lα‖ ≤ ε
    rw [hL₀, sub_self]
    exact (show ‖(0 : StrongDual ℝ V)‖ = 0 from @norm_zero (StrongDual ℝ V) _).trans_le hε.le
  cases P with
  | dirichlet =>
    obtain ⟨f, hf, hfM, F, hF, herr⟩ :=
      lem_dual_approx.separation Ω hΩb hΩc hΩL p hp hpn .dirichlet α hα hα₀ Lα hLα ε hε
    exact ⟨f, hf, hfM.trans le_self_add, ⟨F, hF, herr⟩, fun h => by cases h⟩
  | neumann =>
    obtain ⟨f, hf, hfM, hF, hmass⟩ :=
      neumann_dual_approx Ω hΩb hΩc hΩL p hp hpn α hα hα₀ Lα hLα ε hε
    exact ⟨f, hf, hfM, hF, fun _ => hmass⟩

end PLaplace.Paper

end
