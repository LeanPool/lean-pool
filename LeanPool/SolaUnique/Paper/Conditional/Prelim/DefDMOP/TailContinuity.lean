/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Basic.IsLipschitzDomain
public import LeanPool.SolaUnique.Frozen.Basic.Len
public import LeanPool.SolaUnique.Frozen.Basic.ProblemCarrier
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.SobolevSpaceValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Continuous representatives of the tail partners, conditional on the Hölder trace theorem
(`def:DMOP#tail-continuity`)

The conditional version `def_DMOP.tail_continuity_of_inputs` of
`def:DMOP#tail-continuity`: a tail partner `w ∈ W^{1,r}(Ω) ∩ L^∞(Ω)`,
`r > n`, on a bounded Lipschitz domain has a representative `f` continuous on `closure Ω`, and
`f` restricted to the carrier `Problem.dirichlet.carrier Ω = Ω` is integrable against every
finite measure there (so it can be integrated against the concentrated parts `μ_c^±`).

Premise `h_holder_rep`: the Hölder trace theorem
`PLaplace.exists_holder_rep` (Morrey's embedding on bounded Lipschitz domains, module
`PLaplace.Library.Sobolev.HolderRepresentative.Morrey`, not imported here). It is applied once,
at `s = r`, to the bundled element `u` below; its continuity, a.e.-agreement and sup-bound clauses
give the continuous representative and the bound used for integrability.

Bridge from `MemSobolev` to the frozen `SobolevSpace`: `A14_exists_sobolevSpace` bundles
`(w, G)` as the element `toLp (hw.toLp w, hG₂.toLp (toLp 2 ∘ G))` of `sobolevSubmodule Ω r`,
whose membership is the weak-gradient identity for the `Lp` representatives, obtained from
`HasWeakGradient Ω w G` by `A14_hasWeakGradient_congr` (invariance under a.e. change on `Ω`).
Its value agrees with `w` a.e. on `Ω`. The hypothesis `hwb` (`w ∈ L^∞`) is not needed.
-/

public section

open MeasureTheory

namespace PLaplace.Paper

section A14_helpers

/-- `HasWeakGradient` is invariant under a.e. change of `u` and `G` on `Ω`. -/
theorem A14_hasWeakGradient_congr {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {u u' : (Fin n → ℝ) → ℝ} {G G' : (Fin n → ℝ) → (Fin n → ℝ)}
    (hu : u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u')
    (hG : G =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] G')
    (h : HasWeakGradient Ω u G) : HasWeakGradient Ω u' G' := by
  intro i φ hφ hc hs
  obtain ⟨h1, h2, h3⟩ := h i φ hφ hc hs
  have e1 : (fun x => u x * fderiv ℝ φ x (Pi.single i 1))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => u' x * fderiv ℝ φ x (Pi.single i 1) := by
    filter_upwards [hu] with x hx
    rw [hx]
  have e2 : (fun x => G x i * φ x) =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => G' x i * φ x := by
    filter_upwards [hG] with x hx
    rw [hx]
  refine ⟨h1.congr e1, h2.congr e2, ?_⟩
  rw [← integral_congr_ae e1, ← integral_congr_ae e2, h3]

/-- The function-level Sobolev data `(w, G)` bundle into an element of the frozen
`SobolevSpace Ω r` whose value agrees with `w` a.e. on `Ω`. -/
theorem A14_exists_sobolevSpace {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] {w : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (hw : MemLp w (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hG : MemLp G (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hwg : HasWeakGradient Ω w G) :
    ∃ u : SobolevSpace Ω r, u.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w := by
  have hG₂ : MemLp (fun x => (WithLp.toLp 2 (G x) : EuclideanSpace ℝ (Fin n)))
      (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    hG.continuousLinearMap_comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℝ)).symm.toContinuousLinearMap
  let v : WithLp (ENNReal.ofReal r)
      (Lp ℝ (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) ×
        Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal r)
          (volume.restrict (Ω : Set (Fin n → ℝ)))) :=
    WithLp.toLp _ (hw.toLp w, hG₂.toLp _)
  have hv : v ∈ sobolevSubmodule Ω r := by
    change HasWeakGradient Ω (⇑(hw.toLp w)) (fun x i => (hG₂.toLp _) x i)
    refine A14_hasWeakGradient_congr hw.coeFn_toLp.symm ?_ hwg
    filter_upwards [hG₂.coeFn_toLp] with x hx
    funext i
    rw [hx]
  exact ⟨⟨v, hv⟩, hw.coeFn_toLp⟩

end A14_helpers

/-- Conditional version of `def:DMOP#tail-continuity`: the statement,
with `exists_holder_rep` taken as a premise. -/
theorem def_DMOP.tail_continuity_of_inputs
    (h_holder_rep : ∀ {n : ℕ} (_hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
      (_hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
      (_hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (s : ℝ) [Fact (1 ≤ s)]
      (_hs : (n : ℝ) < s),
      ∃ C : ℝ, 0 < C ∧ ∀ u : SobolevSpace Ω s, ∃ f : (Fin n → ℝ) → ℝ,
        ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) ∧
        f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value ∧
        (∀ g : (Fin n → ℝ) → ℝ, ContinuousOn g (closure (Ω : Set (Fin n → ℝ))) →
          g =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u.value →
          Set.EqOn g f (closure (Ω : Set (Fin n → ℝ)))) ∧
        ∃ B M : ℝ, 0 ≤ B ∧ 0 ≤ M ∧ B + M ≤ C * ‖u‖ ∧
          (∀ x ∈ closure (Ω : Set (Fin n → ℝ)), |f x| ≤ B) ∧
          ∀ x ∈ closure (Ω : Set (Fin n → ℝ)), ∀ y ∈ closure (Ω : Set (Fin n → ℝ)),
            |f x - f y| ≤ M * len (x - y) ^ (1 - (n : ℝ) / s))
    {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < n)
    (r : ℝ) (hr : (n : ℝ) < r) (w : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
    (hw : MemSobolev Ω r (by linarith) w G)
    (hwb : MemLp w ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ f : (Fin n → ℝ) → ℝ, f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w ∧
      ContinuousOn f (closure (Ω : Set (Fin n → ℝ))) ∧
      ∀ ν : FiniteMeasure ↥(Problem.dirichlet.carrier Ω),
        Integrable (fun x : ↥(Problem.dirichlet.carrier Ω) => f x)
          (ν : Measure ↥(Problem.dirichlet.carrier Ω)) := by
  have _ := hwb
  have : Fact (1 ≤ r) := ⟨by linarith⟩
  have hn : 2 ≤ n := by
    have h2 : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast h2
  obtain ⟨u, hu⟩ := A14_exists_sobolevSpace hw.1 hw.2.1 hw.2.2
  obtain ⟨C, -, hC⟩ := h_holder_rep hn Ω hΩb hΩL r hr
  obtain ⟨f, hfc, hfu, -, B, M, -, -, -, hB, -⟩ := hC u
  refine ⟨f, hfu.trans hu, hfc, fun ν => ?_⟩
  have hcont : Continuous (fun x : ↥(Problem.dirichlet.carrier Ω) => f x) :=
    (hfc.mono subset_closure).domRestrict
  refine Integrable.of_bound hcont.aestronglyMeasurable B (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hB x (subset_closure x.2)

end PLaplace.Paper

end
