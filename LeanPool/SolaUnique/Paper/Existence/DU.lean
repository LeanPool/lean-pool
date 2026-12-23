/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.SatisfiesEnergyEquation
public import LeanPool.SolaUnique.Frozen.Measure.IsEnergyMeasure
public import LeanPool.SolaUnique.Frozen.Capacity.IsQuasiRepOn
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents

import LeanPool.SolaUnique.Library.Common.Flux
import LeanPool.SolaUnique.Library.Common.Potential.LocalIntegrability
import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
import LeanPool.SolaUnique.Library.DMOP.DiffuseData.Diffuse
import LeanPool.SolaUnique.Library.DMOP.ReverseLevels.Tail
import LeanPool.SolaUnique.Library.Geometry.LipschitzDomain.Extension

/-!
# The boundary action (`eq:DU`)

In the Dirichlet setting of Subsection `dirichletsec`
(`𝓜 = Ω`, `V = W^{1,p}_0(Ω)`, `a` Carathéodory with (growth), `ℒ ∈ W^{-1,p'}`).
"We fix such a `G_ℒ`. Let `U` be an energy solution for `(a, α, ℒ)`, where `α` is an energy measure
on `Ω`. Its boundary action is the functional defined by
`D_U(φ) := ∫_Ω (a(x, DU) − G_ℒ) · Dφ dx − ∫_Ω φ̃ dα`, `φ ∈ W^{1,p}(Ω) ∩ L^∞(Ω)`.
The last integral is well defined since `φ̃` is bounded and `α` is a finite measure which does not
charge polar sets, see Lemma `energylem-measure`. The functional `D_U` depends on the choice of
`G_ℒ`, which is fixed."

* `G_ℒ` is fixed as in (eq:GL): `G_ℒ ∈ L^{p'}(Ω; ℝⁿ)` with
  `ℒ(φ) = ∫_Ω G_ℒ · Dφ dx` for all `φ ∈ W^{1,p}_0(Ω)`; it is an argument with these properties as
  hypotheses (the existence is the separate statement `eq:GL`).
* `U` satisfies the frozen energy equation for `(a, α, ℒ)` in the Dirichlet problem (the trace of
  `U` plays no role in the definition), and `α` is an energy measure on `Ω`; hypotheses.
* `φ̃` is a quasi continuous representative of `φ` on `𝓜 = Ω` (`IsQuasiRepOn`). The manuscript does
  not choose one, so the predicate quantifies over every such representative, and it records that
  one exists.

The definition is the relation `IsBoundaryAction … φ hφ d`, "`d = D_U(φ)`". It states that the
first integrand is integrable on `Ω`, and that for every quasi continuous representative `φ̃` the
function `φ̃` is `α`-integrable and `d` equals the formula. At most one `d` satisfies it
(`eq_DU.unique`); that one exists (the "well defined" after (eq:DU), through Lemma
`energylem-measure` and Lemma `lem:qc`) is a fact proved elsewhere.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

/-- `eq:DU`: `d` is the boundary action `D_U(φ)` of the energy solution
`U` for `(a, α, ℒ)`, for the fixed `G_ℒ` of (eq:GL) and a test `φ ∈ W^{1,p}(Ω) ∩ L^∞(Ω)`:
`d = ∫_Ω (a(x, DU) − G_ℒ) · Dφ dx − ∫_Ω φ̃ dα` for every quasi continuous representative `φ̃`. -/
def IsBoundaryAction {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (_hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (_hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (_hα : IsEnergyMeasure Problem.dirichlet Ω hΩb p α)
    (U : SobolevSpace Ω p) (_hU : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a α ℒ U)
    (φ : SobolevSpace Ω p) (_hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (d : ℝ) : Prop :=
  Integrable (fun x => dot (a x (WithLp.ofLp (U.grad x)) - Gℒ x) (WithLp.ofLp (φ.grad x)))
      (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
    (∃ φt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL φ φt) ∧
    ∀ φt : (Fin n → ℝ) → ℝ, IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL φ φt →
      α.Integrable (fun x => φt (x : Fin n → ℝ)) ∧
      d = (∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp (U.grad x)) - Gℒ x) (WithLp.ofLp (φ.grad x))) -
        ∫ᵛ x, φt (x : Fin n → ℝ) ∂<•α

/-- `eq:DU`, the uniqueness half of "well defined": the boundary action
has at most one value at each `φ`. -/
theorem eq_DU.unique {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : IsEnergyMeasure Problem.dirichlet Ω hΩb p α)
    (U : SobolevSpace Ω p) (hU : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a α ℒ U)
    (φ : SobolevSpace Ω p) (hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (d₁ d₂ : ℝ)
    (h₁ : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
      φ hφ d₁)
    (h₂ : IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα U hU
      φ hφ d₂) : d₁ = d₂ := by
  obtain ⟨-, ⟨φt, hφt⟩, h₁⟩ := h₁
  rw [(h₁ φt hφt).2, (h₂.2.2 φt hφt).2]

/-- The restriction of a Borel quasi continuous representative of a Sobolev extension
is compatible with every Sobolev extension on the open Dirichlet carrier. -/
private theorem exists_measurable_dirichlet_quasiRep {n : ℕ} (hn : 0 < n)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    {p : ℝ} [Fact (1 ≤ p)] (hp : 1 < p) (φ : SobolevSpace Ω p) :
    ∃ f : (Fin n → ℝ) → ℝ, Measurable f ∧ IsQuasiRepOn p Problem.dirichlet Ω hΩb hΩL φ f := by
  obtain ⟨E, _, -, hE⟩ := exists_reflection_extension Ω hΩb hΩL p
  obtain ⟨f, hfm, hf, -⟩ := Capacity.exists_preciseRep hn hp (E φ)
  have hfΩ := DMOP.DR1_qc_mono hf.1 (Set.subset_univ (Ω : Set (Fin n → ℝ)))
  have hfφ : f =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ.value :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hf.2) (hE φ).1
  refine ⟨f, hfm, hfΩ, hfφ, ?_⟩
  intro w F hw hF
  have hFφ : F =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] φ.value :=
    Filter.EventuallyEq.trans (ae_restrict_of_ae hF.2) hw
  exact Capacity.qe_eq_of_ae_eq hp Ω hfΩ
    (DMOP.DR1_qc_mono hF.1 (Set.subset_univ _))
    (hfφ.trans hFφ.symm)

/-- `eq:DU`: each bounded Sobolev test has a boundary action value
given by the displayed formula for every quasi continuous representative. -/
theorem eq_DU.exists_value {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (Gℒ : (Fin n → ℝ) → (Fin n → ℝ))
    (hGℒ : MemLp Gℒ (ENNReal.ofReal (conjExponent n p hp hpn))
      (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hGℒeq : ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
      ℒ φ = ∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Gℒ x) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
    (α : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (hα : IsEnergyMeasure Problem.dirichlet Ω hΩb p α)
    (U : SobolevSpace Ω p) (hU : SatisfiesEnergyEquation Problem.dirichlet Ω hΩb hΩL p a α ℒ U)
    (φ : SobolevSpace Ω p) (hφ : MemLp φ.value ⊤ (volume.restrict (Ω : Set (Fin n → ℝ)))) :
    ∃ d : ℝ, IsBoundaryAction Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth ℒ Gℒ hGℒ hGℒeq α hα
      U hU φ hφ d := by
  have hp1 : 1 < p := one_lt_two.trans hp
  have hn : 2 ≤ n := by exact_mod_cast (hp.trans hpn).le
  let μ := volume.restrict (Ω : Set (Fin n → ℝ))
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  let q := ENNReal.ofReal (p / (p - 1))
  let : q.HolderConjugate (ENNReal.ofReal p) :=
    (Real.HolderConjugate.conjExponent hp1).symm.ennrealOfReal
  have hflux : MemLp (fun x => a x (WithLp.ofLp (U.grad x))) q μ := by
    have hgrow : ∀ᵐ x ∂μ, ∀ z, len (a x z) ≤ Λ * (1 + len z ^ (p - 1)) :=
      hgrowth.mono fun _ hx z => (hx z z z).1
    have h := memLp_flux hp1 ha.1 ha.2 (memLp_const (μ := μ) (1 : ℝ)) hgrow (Lp.memLp U.grad)
    exact (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap.comp_memLp' h
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun x => a x (WithLp.ofLp (U.grad x)) - Gℒ x
  have hG : MemLp Gℒ q μ := hGℒ
  have hg : MemLp g q μ := hflux.sub hG
  have hdot (v : SobolevSpace Ω p) :
      Integrable (fun x => dot (g x) (WithLp.ofLp (v.grad x))) μ :=
    integrable_dot hg (memLp_gradField v)
  -- The energy equation identifies α with the distributional negative divergence of g.
  have hdiff : ∀ S : Set ↥(Problem.dirichlet.carrier Ω),
      MeasurableSet S → IsPolar p (Subtype.val '' S) → α.totalVariation S = 0 := by
    obtain ⟨L, hL, hE⟩ := hU
    refine DMOP.diffuse_of_representsLoad hn Ω hΩb p hp1 (f := fun _ => 0) (g := g)
      (integrable_zero _ _ _) hg ?_
    intro ψ hψ hψc hψΩ
    obtain ⟨v, hv, hψint, hLψ⟩ := hL ψ ⟨hψ, hψc, hψΩ⟩
    obtain ⟨w, hw, hDψ⟩ := exists_sobolev_of_smooth_compactSupport (Ω := Ω) (r := p) hψ hψc
    have hgrad := (sobolev_ofLp_grad_ae_eq (hv.trans hw.symm)).trans hDψ
    have hdotEq : (fun x => dot (g x) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x)))
        =ᵐ[μ] (fun x => dot (g x) (fun i => fderiv ℝ ψ x (Pi.single i 1))) :=
      hgrad.mono fun x hx => congrArg (dot (g x)) hx
    refine ⟨hψint, by simp, (hdot v).congr hdotEq, ?_⟩
    simp only [zero_mul, integral_zero, zero_add]
    rw [← hLψ, ← integral_congr_ae hdotEq]
    simp only [g, dot_sub_left]
    have hGdot :
        Integrable (fun x => dot (Gℒ x) (WithLp.ofLp ((v : SobolevSpace Ω p).grad x))) μ :=
      integrable_dot hG (memLp_gradField (v : SobolevSpace Ω p))
    rw [integral_sub (hE v).1 hGdot, (hE v).2, ← hGℒeq v, add_sub_cancel_right]
  obtain ⟨f, hfm, hf⟩ := exists_measurable_dirichlet_quasiRep (by omega) Ω hΩb hΩL hp1 φ
  have hdiffVar : ∀ S : Set ↥(Problem.dirichlet.carrier Ω),
      MeasurableSet S → IsPolar p (Subtype.val '' S) → α.variation S = 0 := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    exact hdiff
  have : IsFiniteMeasure α.variation := by
    rw [← SignedMeasure.totalVariation_eq_variation]
    infer_instance
  have hfBound := DMOP.DR1_qe_bound hp1 (lpNorm_nonneg (f := ⇑φ.value) (p := ⊤) (μ := μ))
    hf.1 hf.2.1 (by simpa only [Real.norm_eq_abs] using ae_le_lpNorm_exponent_top hφ)
  have hfInt : α.Integrable (fun x => f (x : Fin n → ℝ)) :=
    Integrable.of_bound (hfm.comp measurable_subtype_coe).aestronglyMeasurable _
      ((DMOP.DR1_ae_of_qe hp1 hdiffVar hfBound).mono fun _ hx => by
        simpa only [Real.norm_eq_abs] using hx)
  refine ⟨(∫ x, dot (g x) (WithLp.ofLp (φ.grad x)) ∂μ) -
      ∫ᵛ x, f (x : Fin n → ℝ) ∂<•α, hdot φ, ⟨f, hf⟩, ?_⟩
  intro φt hφt
  have heq := DMOP.DR1_ae_of_qe hp1 hdiffVar
    (Capacity.qe_eq_of_ae_eq hp1 Ω hf.1 hφt.1 (hf.2.1.trans hφt.2.1.symm))
  exact ⟨hfInt.congr heq, by rw [VectorMeasure.integral_congr_ae heq]⟩

end PLaplace.Paper

end
