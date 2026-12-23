/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsLiftedSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsDMOPRenormalizedSolution
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
import LeanPool.SolaUnique.Library.Common.Sobolev.SmoothTests
import LeanPool.SolaUnique.Paper.Intro.Thm1.ClassEquality
import LeanPool.SolaUnique.Paper.Prelim.Energylem.Dirichlet

/-!
# Zero data: lifted solutions are the DMOP renormalized solutions (`thm1#homogeneous-dmop`)

In the paper: "When `a(x,0) = 0`, `g = 0` and `ℒ = 0`, the function `u₀` in (lift)
vanishes, `a₀ ≡ a`, and the lifted solutions are exactly the renormalized solutions of [DMOP].
Theorem `thm1` therefore gives the uniqueness of the renormalized solution of the homogeneous
Dirichlet problem for every finite signed measure, for the vector fields satisfying
(growth)–(rate)."

* The setting is that of `thm1` (the frozen `absoluteRenormalized_dirichlet_wellPosed`): `Ω`
  bounded, connected, with Lipschitz boundary, `2 < p < n`, `0 < ν < Λ`, `a` Carathéodory with
  (growth), the principal field `A` Carathéodory with (hom), (rate); in addition `a(x,0) = 0` for
  a.e. `x ∈ Ω`. The data are `g = 0` and `ℒ = 0`; the measure `μ` is any finite signed measure on
  `Ω`.
* "`u₀` vanishes, `a₀ ≡ a`": every `u₀ ∈ W^{1,p}(Ω)` with trace `0` solving (lift) with `ℒ = 0` is
  `0`, and the shifted field `a₀(x,z) = a(x, Du₀(x) + z) - a(x, Du₀(x))` equals `a(x,z)` for a.e.
  `x` and all `z` (`Du₀` read through the coercion of its `Lᵖ` class, as in `IsLiftedSolution`).
* "The lifted solutions are exactly the renormalized solutions of [DMOP]": `IsLiftedSolution`
  with data `(0, 0, μ)` is equivalent to `IsDMOPRenormalizedSolution` for `a` and `μ`; by `thm1`
  both are equivalent to `IsAbsoluteRenormalizedDirichletSolution` with data `(μ, 0, 0)`.
* "Uniqueness of the renormalized solution": there is a DMOP renormalized solution, unique a.e.
-/

@[expose] public section

open MeasureTheory

namespace PLaplace.Paper

private theorem dmop_congr_ae {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {a b : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)} {v w : (Fin n → ℝ) → ℝ}
    (h : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v)
    (hfield : a =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] b)
    (hvalue : v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w) :
    IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn b μ w := by
  obtain ⟨⟨hmeas, hcontinuous⟩, ⟨ν₀, Λ₀, κ₀, hν₀, hνΛ₀, hκ₀, hbounds⟩, hv,
    G, μd, μp, μm, hdecomp, htrunc, hgrad, hid⟩ := h
  refine ⟨⟨?_, ?_⟩, ⟨ν₀, Λ₀, κ₀, hν₀, hνΛ₀, hκ₀, ?_⟩,
    hv.congr hvalue, G, μd, μp, μm, hdecomp, ?_, hgrad, ?_⟩
  · intro z
    exact (hmeas z).congr (hfield.mono fun _ hx => congrFun hx z)
  · filter_upwards [hfield, hcontinuous] with x hx h
    simpa only [← hx] using h
  · filter_upwards [hfield, hbounds] with x hx h
    simpa only [← hx] using h
  · intro k hk
    obtain ⟨T, hT, hTv, hTG⟩ := htrunc k hk
    refine ⟨T, hT, hTv.trans (hvalue.mono fun _ hx => congrArg (trunc k hk) hx), hTG.trans ?_⟩
    filter_upwards [hvalue] with x hx
    simp only [Set.indicator, Set.mem_ofPred_eq, hx]
  · intro T hT hbound k r wp wm hk hr hwp hwm hwpBound hwmBound hwpCont hwmCont hpos hneg wt hwt
    have hpos' : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), k < v x → T.value x = wp x := by
      filter_upwards [hvalue, hpos] with x hx h
      simpa only [hx] using h
    have hneg' : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), v x < -k → T.value x = wm x := by
      filter_upwards [hvalue, hneg] with x hx h
      simpa only [hx] using h
    obtain ⟨hflux, hd, hp, hm, heq⟩ := hid T hT hbound k r wp wm hk hr hwp hwm hwpBound
      hwmBound hwpCont hwmCont hpos' hneg' wt hwt
    have hfluxEq :
        (fun x => dot (a x (G x)) (WithLp.ofLp (T.grad x))) =ᵐ[volume.restrict (Ω : Set (Fin n →
            ℝ))]
          (fun x => dot (b x (G x)) (WithLp.ofLp (T.grad x))) :=
      hfield.mono fun x hx => congrArg (fun F => dot (F (G x)) (WithLp.ofLp (T.grad x))) hx
    exact ⟨hflux.congr hfluxEq, hd, hp, hm, (integral_congr_ae hfluxEq).symm.trans heq⟩

/-- `thm1#homogeneous-dmop`: for `a(x,0) = 0`, `g = 0`, `ℒ = 0`, the lift
`u₀` vanishes, `a₀ = a`, the lifted, absolute renormalized and DMOP renormalized solutions coincide,
and the DMOP renormalized solution exists and is unique a.e. -/
theorem thm1.homogeneous_dmop {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (ha0 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), a x 0 = 0) :
    -- `u₀ = 0` and `a₀ = a`
    (∀ u₀ : SobolevSpace Ω p, Submodule.Quotient.mk u₀ = (0 : TraceSpace Ω hΩb hΩL p) →
      (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          (0 : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) φ) →
      u₀ = 0 ∧
        ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
          a x (WithLp.ofLp (u₀.grad x) + z) - a x (WithLp.ofLp (u₀.grad x)) = a x z) ∧
    ∀ μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω),
      -- lifted solutions are the DMOP renormalized solutions
      (∀ v : (Fin n → ℝ) → ℝ,
        IsLiftedSolution Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth 0 0 μ v ↔
          IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v) ∧
      -- absolute renormalized solutions are the DMOP renormalized solutions
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 v ↔
          IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v) ∧
      -- existence and a.e. uniqueness of the DMOP renormalized solution
      ∃ v : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v ∧
        ∀ v' : (Fin n → ℝ) → ℝ, IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v' →
          v' =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v := by
  have hgrad₀ : (fun x => WithLp.ofLp ((0 : SobolevSpace Ω p).grad x))
      =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun _ => 0) := by
    rw [sobolev_grad_zero]
    exact (Lp.coeFn_zero (E := EuclideanSpace ℝ (Fin n)) (p := ENNReal.ofReal p)
      (μ := volume.restrict (Ω : Set (Fin n → ℝ)))).mono
      (fun _ hx => congrArg WithLp.ofLp hx)
  have hshift₀ : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x) + z) -
        a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)) = a x z := by
    filter_upwards [hgrad₀, ha0] with x hgrad hx z
    simp only [hgrad, zero_add, hx, sub_zero]
  have htrace₀ : Submodule.Quotient.mk (0 : SobolevSpace Ω p) = (0 : TraceSpace Ω hΩb hΩL p) :=
    Submodule.Quotient.mk_zero _
  have henergy₀ (φ : ↥(Problem.dirichlet.testSubmodule Ω p)) :
      Integrable (fun x => dot (a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      ∫ x in (Ω : Set (Fin n → ℝ)),
          dot (a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
        (0 : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) φ := by
    have heq : (fun x => dot (a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)))
          (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun _ => 0) := by
      filter_upwards [hgrad₀, ha0] with x hgrad hx
      simp only [hgrad, hx, dot, Pi.zero_apply, zero_mul, Finset.sum_const_zero]
    exact ⟨(integrable_zero _ _ _).congr heq.symm,
      (integral_congr_ae heq).trans (by simp)⟩
  have hLift :=
    (energylem.dirichlet Ω p hΩb hΩc hΩL hp hpn ν Λ hν hνΛ a ha hgrowth 0 0).2
  have hvanishes := fun u hu => hLift.unique (y₁ := u) hu ⟨htrace₀, henergy₀⟩
  refine ⟨?_, ?_⟩
  · intro u htrace henergy
    have hzero := hvanishes u ⟨htrace, henergy⟩
    exact ⟨hzero, hzero.symm ▸ hshift₀⟩
  · intro μ
    have hvalue₀ : (fun x => (0 : SobolevSpace Ω p).value x)
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] (fun _ => 0) := by
      rw [sobolev_value_zero]
      exact Lp.coeFn_zero ℝ (ENNReal.ofReal p) (volume.restrict (Ω : Set (Fin n → ℝ)))
    have hfield₀ :
        (fun x z => a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x) + z) -
          a x (WithLp.ofLp ((0 : SobolevSpace Ω p).grad x)))
        =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] a :=
      hshift₀.mono fun _ hx => funext hx
    have hlifted (v : (Fin n → ℝ) → ℝ) :
        IsLiftedSolution Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth 0 0 μ v ↔
          IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v := by
      have hsubtract : (fun x => v x - (0 : SobolevSpace Ω p).value x)
          =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v := by
        filter_upwards [hvalue₀] with x hx
        simp only [hx, sub_zero]
      constructor
      · rintro ⟨u, htrace, henergy, hdmop⟩
        rw [hvanishes u ⟨htrace, henergy⟩] at hdmop
        exact dmop_congr_ae hdmop hfield₀ hsubtract
      · intro hdmop
        exact ⟨0, htrace₀, henergy₀, dmop_congr_ae hdmop hfield₀.symm hsubtract.symm⟩
    have habsolute (v : (Fin n → ℝ) → ℝ) :
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 v ↔
          IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v :=
      (thm1.class_equality Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ 0 0
          v).trans (hlifted v)
    obtain ⟨u, hu, _⟩ := thm1.existence Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom
        hrate μ 0 0
    obtain ⟨uStar, _, hunique⟩ := thm1.uniqueness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha
        hgrowth hA hhom hrate μ 0 0
    refine ⟨hlifted, habsolute, u, (habsolute u).mp hu, ?_⟩
    intro v hv
    exact (hunique v ((habsolute v).mpr hv)).trans (hunique u hu).symm

end PLaplace.Paper

end
