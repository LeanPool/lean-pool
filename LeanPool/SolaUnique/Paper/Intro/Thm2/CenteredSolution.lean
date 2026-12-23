/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Paper.Existence.Neumann
public import LeanPool.SolaUnique.Paper.Intro.Assec.Exponents.Spec
public import LeanPool.SolaUnique.Paper.Intro.Defsol.NeumannNormalized
public import LeanPool.SolaUnique.Paper.Uniqueness.Mainprop
public import LeanPool.SolaUnique.Paper.Uniqueness.Pu

/-! # Thm2: Centered Solution -/

public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `thm2#centered-solution`: for the fixed decomposition
`a = b + Pf`, the selection `uStar` of Proposition `mainprop` is the normalized absolute
renormalized solution for the balanced centered data `(b, μ, ℒ + Pu)`. The functional
`Pu` is given by (eq:Pu) with the weak gradient of that same selection. -/
theorem thm2.centered_solution {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (b Pf : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₁ Λ₁ C_P : ℝ)
    (hsc1 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x z = b x z + Pf x z)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC_P : 1 ≤ C_P)
    (hPfbd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, len (Pf x z) ≤ C_P)
    (hbrate : IsCenteredFieldWithRecessionRate Ω p hp hpn b)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (hbal : IsNeumannBalanced Ω hΩb p μ ℒ):
    ∃ (uStar : (Fin n → ℝ) → ℝ) (G : (Fin n → ℝ) → (Fin n → ℝ))
      (Pu : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
      IsNeumannLoadSelection Ω hΩb hΩL p hp hpn a μ ℒ uStar ∧
      MemSobolev Ω 1 le_rfl uStar G ∧
      (∀ φ : ↥(Problem.neumann.testSubmodule Ω p),
        Integrable (fun x => dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        Pu φ = -∫ x in (Ω : Set (Fin n → ℝ)),
          dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) ∧
      IsNeumannBalanced Ω hΩb p μ (ℒ + Pu) ∧
      IsNormalizedAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn b μ (ℒ + Pu) uStar := by
  obtain ⟨uStar, hselect, happrox, hcenter, _⟩ :=
    (mainprop Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
      b Pf ν₁ Λ₁ C_P hsc1 hb hPf hC_P hPfbd hbrate).2 μ ℒ hbal

  let h (j : ℕ) : ℝ := 1 / (1 + (j : ℝ))
  have hh (j : ℕ) : 0 < h j := by dsimp [h]; positivity
  have hh0 : Tendsto h atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop)
  obtain ⟨⟨U, hU⟩, hstrict⟩ := happrox h hh hh0
  obtain ⟨G, hSob, _⟩ := hselect _ _ U (hstrict U hU)
  have hs : (1 : ℝ) < (n : ℝ) * (p - 1) / ((n : ℝ) - 1) :=
    (show (1 : ℝ) < p - 1 by linarith).trans (sStar_spec n p hp hpn).1
  have hG := (hSob 1 le_rfl hs).1
  obtain ⟨load, hload, _, hload_one⟩ := (eq_Pu Ω hΩb hΩc hΩL p hp hpn ν Λ hν hνΛ a A ha hgrowth
      hA hhom hrate
    b Pf ν₁ Λ₁ C_P hsc1 hb hPf hC_P hPfbd hbrate).1 uStar G hG
  let Pu := load.comp (Problem.neumann.testSubmodule Ω p).subtypeL
  have hPu (φ : ↥(Problem.neumann.testSubmodule Ω p)) :
      Integrable (fun x => dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
        (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
      Pu φ = -∫ x in (Ω : Set (Fin n → ℝ)),
        dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) :=
    hload φ
  have : IsFiniteMeasure (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    isFiniteMeasure_restrict.2 hΩb.measure_lt_top.ne
  have hone : ⇑(oneSobolev Ω hΩb p).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun _ => (1 : ℝ) :=
    (memLp_const (1 : ℝ)).coeFn_toLp
  have hbal_center : IsNeumannBalanced Ω hΩb p μ (ℒ + Pu) := by
    unfold IsNeumannBalanced at hbal ⊢
    rw [add_apply]
    change μ Set.univ + (ℒ _ + load (oneSobolev Ω hΩb p)) = 0
    rw [hload_one _ hone, add_zero]
    exact hbal
  have hs_center : IsNeumannLoadSelection Ω hΩb hΩL p hp hpn b μ (ℒ + Pu) uStar :=
    hcenter.1 G hG Pu fun φ => (hPu φ).2
  exact ⟨uStar, G, Pu, hselect, hG, hPu, hbal_center,
    prop_neumann Ω hΩb hΩc hΩL p hp hpn b hbrate μ (ℒ + Pu) hbal_center uStar hs_center,
    hcenter.2⟩

end PLaplace.Paper

end
