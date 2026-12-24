/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Intro.Thm1.Existence
public import LeanPool.SolaUnique.Paper.Intro.Thm1.Uniqueness

/-! # Thm1: Class Equality -/

public section

open MeasureTheory

namespace PLaplace.Paper

private theorem dmop_congr_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ))}
    {hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ))}
    {p : ℝ} [Fact (1 ≤ p)] {hp : 2 < p} {hpn : p < n}
    {a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)}
    {μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)} {v v' : (Fin n → ℝ) → ℝ}
    (h : IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v)
    (heq : v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] v') :
    IsDMOPRenormalizedSolution Ω hΩb hΩL p hp hpn a μ v' := by
  obtain ⟨hcar, hstructure, hmeas, G, μd, μp, μm, hdecomp, htrunc, hgrad, hid⟩ := h
  refine ⟨hcar, hstructure, hmeas.congr heq, G, μd, μp, μm, hdecomp, ?_, hgrad, ?_⟩
  · intro k hk
    obtain ⟨w, hw, hvalue, hgradient⟩ := htrunc k hk
    refine ⟨w, hw, hvalue.trans (heq.mono fun _ hx => congrArg (trunc k hk) hx),
      hgradient.trans ?_⟩
    filter_upwards [heq] with x hx
    simp only [Set.indicator, Set.mem_ofPred_eq, hx]
  · intro w hw hbounded k r wp wm hk hr hwp hwm hwpBound hwmBound hwpCont hwmCont hpos hneg wt hwt
    refine hid w hw hbounded k r wp wm hk hr hwp hwm hwpBound hwmBound hwpCont hwmCont
      ?_ ?_ wt hwt
    · filter_upwards [heq, hpos] with x hx h
      simpa only [hx] using h
    · filter_upwards [heq, hneg] with x hx h
      simpa only [hx] using h

/-- `thm1#class-equality`: the absolute
renormalized Dirichlet solutions with trace `g` are exactly the lifted solutions. -/
theorem thm1.class_equality {n : ℕ}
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
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (g : TraceSpace Ω hΩb hΩL p)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) :
    ∀ v : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v ↔
      IsLiftedSolution Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth g ℒ μ v := by
  intro v
  constructor
  · intro hv
    obtain ⟨u, hu, u₀, htrace, henergy, hdmop⟩ :=
      thm1.existence Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ g ℒ
    obtain ⟨uStar, _, hunique⟩ :=
      thm1.uniqueness Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate μ g ℒ
    have heq := (hunique u hu).trans (hunique v hv).symm
    exact ⟨u₀, htrace, henergy,
      dmop_congr_value hdmop (heq.mono fun x hx => congrArg (· - u₀.value x) hx)⟩
  · rintro ⟨u₀, htrace, henergy, hdmop⟩
    let a₀ := fun x z => a x (WithLp.ofLp (u₀.grad x) + z) - a x (WithLp.ofLp (u₀.grad x))
    have hshift : IsEnergyLiftShift a u₀ a₀ := by
      intro D₀ hD₀
      filter_upwards [hD₀] with x hx z
      simp only [a₀, hx]
    have h := ((prop_lift Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth g ℒ μ).2
      u₀ htrace henergy a₀ hshift (fun x => v x - u₀.value x) hdmop).1
    simpa only [add_sub_cancel] using h

end PLaplace.Paper

end
