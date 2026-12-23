/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedDirichletSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsAbsoluteRenormalizedNeumannSolution
public import LeanPool.SolaUnique.Frozen.Solution.IsNeumannBalanced
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationDirichlet
public import LeanPool.SolaUnique.Frozen.Solution.IsStrictEnergyApproximationNeumann
public import LeanPool.SolaUnique.Frozen.Solution.Selects
public import LeanPool.SolaUnique.Frozen.Structure.IsCaratheodory
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesGrowth
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesHomogeneity
public import LeanPool.SolaUnique.Frozen.Structure.SatisfiesRate
public import LeanPool.SolaUnique.Paper.Prelim.Centered
public import LeanPool.SolaUnique.Paper.Pure.EqJh
public import LeanPool.SolaUnique.Paper.Uniqueness.Mainprop.Step3
public import Mathlib.MeasureTheory.VectorMeasure.WithDensity

/-!
# Selection and uniqueness (`mainprop`)

With the standing assumptions of Section 9.2: `a` and `A` satisfy
(growth)–(rate), and `a = b + P` is the decomposition of Lemma `centerlem` with `ξ ≡ 0`, `H ≡ 1`
(the same binders as `PLaplace.Paper.transferlem`; the bounded field `P` is `Pf`, since `P`
names the problem). The standing assumptions on `Ω` and `p` are binders.

* (m1) The witness `u*` is chosen before the strict energy approximations. "Such approximations
  exist" is stated as in the proof (Step 3): for every sequence of scales
  `h_j > 0`, `h_j → 0`, energy solutions for `(a, J_{h_j} λ dx, ℒ)` with trace `g` (respectively
  with zero mean) exist, and every such sequence is a strict energy approximation with `ℒ` and `g`
  fixed. `J_h` is the fixed discretization of `eq:Jh`, `smoothMeasureDiscretization`.
* (m2) `𝒫_{u*}(φ) = -∫_Ω P(x, Du*) · Dφ dx` (eq:Pu) for the weak gradient of `u*`, which is in
  `W^{1,1}(Ω)` by (m1); `𝒫_{u*}` enters as a functional characterized by its values. "The selection
  for `(b, λ, ℒ + 𝒫_{u*})` given by Proposition `prop:loads`" is its defining property (lo1): every
  strict energy approximation of `(λ, ℒ + 𝒫_{u*})` for the field `b` selects `u*`, in the sense of
  (eq:loads-conv), which is `Selects` for the field `b`. In the Neumann problem the selection has
  zero mean (lo1).
* (m3) "Coincides" is equality a.e. in `Ω`.
-/

@[expose] public section

open MeasureTheory Filter Topology

namespace PLaplace.Paper

/-- `mainprop`. For data `(λ, ℒ)` with `g` (Dirichlet), respectively with
`λ(closure Ω) + ℒ(1) = 0` (Neumann), there is one function `u*` such that (m1) every strict energy
approximation of `(λ, ℒ)` for `a` selects `u*`, and such approximations exist (energy solutions for
`(a, J_h λ dx, ℒ)`, `h → 0`); (m2) `u*` is the selection for the centered data
`(b, λ, ℒ + 𝒫_{u*})`; (m3) every absolute renormalized solution for `(a, λ, ℒ)` with trace `g`,
respectively with zero mean, coincides with `u*`. -/
theorem mainprop {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (hA : IsCaratheodory Ω A) (hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    -- the decomposition `a = b + P` of Lemma `centerlem`
    (b Pf : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (ν₁ Λ₁ C_P : ℝ)
    (hsc1 : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ,
      a x z = b x z + Pf x z)
    (hb : SatisfiesCenteredStructure Ω p hp hpn ν₁ Λ₁ b)
    (hPf : IsCaratheodory Ω Pf) (hC_P : 1 ≤ C_P)
    (hPfbd : ∀ᵐ x ∂volume.restrict (Ω : Set (Fin n → ℝ)), ∀ z : Fin n → ℝ, len (Pf x z) ≤ C_P)
    (hbrate : IsCenteredFieldWithRecessionRate Ω p hp hpn b) :
    -- Dirichlet problem
    (∀ (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
      (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p),
      ∃ uStar : (Fin n → ℝ) → ℝ,
        -- (m1)
        (∀ (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
          (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
          (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p),
          IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs gs U →
          Selects Ω hΩb p hp hpn a U uStar) ∧
        (∀ (h : ℕ → ℝ) (hh : ∀ j, 0 < h j), Tendsto h atTop (𝓝 0) →
          let μh : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω) := fun j =>
            (volume.comap (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => (smoothMeasureDiscretization Ω hΩb (h j) (hh j)).1
                Problem.dirichlet μ (x : Fin n → ℝ))
          (∃ U : ℕ → SobolevSpace Ω p,
            ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a (μh j) ℒ g (U j)) ∧
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a (μh j) ℒ g (U j)) →
            IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μh (fun _ => ℒ)
              (fun _ => g) U) ∧
        -- (m2)
        (∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl uStar G →
          ∀ Pu : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ,
            (∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p), Pu φ =
              -∫ x in (Ω : Set (Fin n → ℝ)),
                dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) →
            ∀ (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
              (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
              (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p),
              IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p b μ (ℒ + Pu) g μs ℒs gs U →
              Selects Ω hΩb p hp hpn b U uStar) ∧
        -- (m3)
        ∀ u : (Fin n → ℝ) → ℝ,
          IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u →
          u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] uStar) ∧
    -- Neumann problem
    (∀ (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
      (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
      IsNeumannBalanced Ω hΩb p μ ℒ →
      ∃ uStar : (Fin n → ℝ) → ℝ,
        -- (m1)
        (∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
          (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
          (U : ℕ → SobolevSpace Ω p),
          IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ μs ℒs U →
          Selects Ω hΩb p hp hpn a U uStar) ∧
        (∀ (h : ℕ → ℝ) (hh : ∀ j, 0 < h j), Tendsto h atTop (𝓝 0) →
          let μh : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω) := fun j =>
            (volume.comap (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => (smoothMeasureDiscretization Ω hΩb (h j) (hh j)).1
                Problem.neumann μ (x : Fin n → ℝ))
          (∃ U : ℕ → SobolevSpace Ω p,
            ∀ j, IsEnergyNeumannSolution Ω hΩb hΩL p a (μh j) ℒ (U j) ∧
              ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) ∧
          ∀ U : ℕ → SobolevSpace Ω p,
            (∀ j, IsEnergyNeumannSolution Ω hΩb hΩL p a (μh j) ℒ (U j) ∧
              ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0) →
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ μh (fun _ => ℒ) U) ∧
        -- (m2)
        ((∀ G : (Fin n → ℝ) → (Fin n → ℝ), MemSobolev Ω 1 le_rfl uStar G →
          ∀ Pu : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ,
            (∀ φ : ↥(Problem.neumann.testSubmodule Ω p), Pu φ =
              -∫ x in (Ω : Set (Fin n → ℝ)),
                dot (Pf x (G x)) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x))) →
            ∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
              (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
              (U : ℕ → SobolevSpace Ω p),
              IsStrictEnergyApproximationNeumann Ω hΩb hΩL p b μ (ℒ + Pu) μs ℒs U →
              Selects Ω hΩb p hp hpn b U uStar) ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), uStar x = 0) ∧
        -- (m3)
        ∀ u : (Fin n → ℝ) → ℝ,
          IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u →
          ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0 →
          u =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] uStar) := by
  have h := mainprop.step3 Ω hΩb hΩL p hΩc hp hpn ν Λ hν hνΛ a A ha hgrowth hA hhom hrate
    b Pf ν₁ Λ₁ C_P hsc1 hb hPf hC_P hPfbd hbrate
  constructor
  · intro μ ℒ g
    obtain ⟨u, hselect, hsmooth, hcenter, habs, _⟩ :=
      h Problem.dirichlet μ ℒ g True.intro
    exact ⟨u, hselect, hsmooth, hcenter.1, habs⟩
  · intro μ ℒ hbal
    obtain ⟨u, hselect, hsmooth, hcenter, habs, _⟩ :=
      h Problem.neumann μ ℒ PUnit.unit hbal
    refine ⟨u, fun μs ℒs U => hselect μs ℒs (fun _ => PUnit.unit) U, hsmooth,
      ⟨?_, hcenter.2⟩, fun v hv hmean => habs v ⟨hv, hmean⟩⟩
    intro G hG Pu hPu μs ℒs U
    exact hcenter.1 G hG Pu hPu μs ℒs (fun _ => PUnit.unit) U

end PLaplace.Paper

end
