/-
Copyright (c) 2026 Lean Pool contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lean Pool contributors
-/

module

public import LeanPool.SolaUnique
meta import LeanPoolLinters.Challenge

/-! # Well-posedness and stability of renormalized solutions -/

open PLaplace MeasureTheory Filter Topology
open scoped ContDiff CompactlySupported

challenge_pair

/-- Theorem `thm1` (signed Dirichlet problem). -/
public theorem problem_absoluteRenormalized_dirichlet_wellPosed :
    ∀ {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (ha : IsCaratheodory Ω a) (hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω)) (g : TraceSpace Ω hΩb hΩL p)
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ),
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v ↔
        IsLiftedSolution Ω hΩb hΩL p hp hpn ν Λ hν hνΛ a ha hgrowth g ℒ μ v) ∧
      (∀ (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
        (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
        (gs : ℕ → TraceSpace Ω hΩb hΩL p) (U : ℕ → SobolevSpace Ω p),
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g μs ℒs gs U →
        Selects Ω hΩb p hp hpn a U u) ∧
      ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → SobolevSpace Ω p),
        (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
          tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
        IsStrictEnergyApproximationDirichlet Ω hΩb hΩL p a μ ℒ g
          (fun j => (volume.comap
            (Subtype.val : ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
              (fun x => f j x))
          (fun _ => ℒ) (fun _ => g) U :=
  PLaplace.absoluteRenormalized_dirichlet_wellPosed

/-- Theorem `thm2` (signed Neumann problem). -/
public theorem problem_absoluteRenormalized_neumann_wellPosed :
    ∀ {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ),
    ((∃ u : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u) ↔
        IsNeumannBalanced Ω hΩb p μ ℒ) ∧
      (IsNeumannBalanced Ω hΩb p μ ℒ →
        ∃ u : (Fin n → ℝ) → ℝ,
          (IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) ∧
          (∀ v : (Fin n → ℝ) → ℝ,
            IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ∧
              ∫ x in (Ω : Set (Fin n → ℝ)), v x = 0 →
            v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
          (∀ v : (Fin n → ℝ) → ℝ,
            IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ↔
            ∃ c : ℝ, v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => u x + c) ∧
          (∀ (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
            (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
            (U : ℕ → SobolevSpace Ω p),
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ μs ℒs U →
            Selects Ω hΩb p hp hpn a U u) ∧
          ∃ (f : ℕ → (Fin n → ℝ) → ℝ) (U : ℕ → SobolevSpace Ω p),
            (∀ j, ContDiff ℝ ∞ (f j) ∧ HasCompactSupport (f j) ∧
              tsupport (f j) ⊆ (Ω : Set (Fin n → ℝ))) ∧
            IsStrictEnergyApproximationNeumann Ω hΩb hΩL p a μ ℒ
              (fun j => (volume.comap
                (Subtype.val : ↥(Problem.neumann.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
                  (fun x => f j x))
              (fun _ => ℒ) U) :=
  PLaplace.absoluteRenormalized_neumann_wellPosed

/-- Theorem `thm3` (SOLA for the homogeneous Dirichlet problem). -/
public theorem problem_selects_of_sola_dirichlet :
    ∀ {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (_ha0 : ∀ᵐ x ∂(volume.restrict (Ω : Set (Fin n → ℝ))), a x 0 = 0)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (f : ℕ → (Fin n → ℝ) → ℝ)
    (_hf : ∀ j, MemLp (f j) ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (_hfbd : ∃ M : NNReal, ∀ j,
      eLpNorm (f j) 1 (volume.restrict (Ω : Set (Fin n → ℝ))) ≤ (M : ENNReal))
    (_hfconv : ∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ (Ω : Set (Fin n → ℝ)) →
      Tendsto (fun j => ∫ x in (Ω : Set (Fin n → ℝ)), φ x * f j x) atTop
        (𝓝 (∫ᵛ x, φ (x : Fin n → ℝ) ∂<•μ)))
    (U : ℕ → SobolevSpace Ω p)
    (_hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a
      ((volume.comap (Subtype.val :
        ↥(Problem.dirichlet.carrier Ω) → (Fin n → ℝ))).withDensityᵥ
          (fun x => f j (x : Fin n → ℝ))) 0 0 (U j)),
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ 0 0 v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      Selects Ω hΩb p hp hpn a U u :=
  PLaplace.selects_of_sola_dirichlet

/-- Theorem `thm3.d` (arbitrary approximations: traces and loads). -/
public theorem problem_selects_of_vague_dirichlet :
    ∀ {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ) (g : TraceSpace Ω hΩb hΩL p)
    (μs : ℕ → SignedMeasure ↥(Problem.dirichlet.carrier Ω))
    (_hμs : ∀ j, IsEnergyMeasure Problem.dirichlet Ω hΩb p (μs j))
    (ℒs : ℕ → ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ)
    (gs : ℕ → TraceSpace Ω hΩb hΩL p)
    (_hμbd : ∃ M : NNReal, ∀ j, (μs j).totalVariation Set.univ ≤ (M : ENNReal))
    (_hμconv : ∀ φ : C_c(↥(Problem.dirichlet.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (_hℒ : Tendsto ℒs atTop (𝓝 ℒ)) (_hg : Tendsto gs atTop (𝓝 g))
    (U : ℕ → SobolevSpace Ω p)
    (_hU : ∀ j, IsEnergyDirichletSolution Ω hΩb hΩL p a (μs j) (ℒs j) (gs j) (U j)),
    ∃ u : (Fin n → ℝ) → ℝ,
      IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g u ∧
      (∀ v : (Fin n → ℝ) → ℝ,
        IsAbsoluteRenormalizedDirichletSolution Ω hΩb hΩL p hp hpn a μ ℒ g v →
        v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
      Selects Ω hΩb p hp hpn a U u :=
  PLaplace.selects_of_vague_dirichlet

/-- Theorem `thm3.n` (arbitrary approximations: the Neumann problem). -/
public theorem problem_selects_of_weak_neumann :
    ∀ {n : ℕ}
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a A : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ))
    (_ha : IsCaratheodory Ω a) (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (_hA : IsCaratheodory Ω A) (_hhom : SatisfiesHomogeneity Ω p hp hpn ν Λ hν hνΛ A)
    (_hrate : SatisfiesRate Ω p hp hpn ν Λ hν hνΛ a A)
    (μ : SignedMeasure ↥(Problem.neumann.carrier Ω))
    (ℒ : ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (μs : ℕ → SignedMeasure ↥(Problem.neumann.carrier Ω))
    (_hμs : ∀ j, IsEnergyMeasure Problem.neumann Ω hΩb p (μs j))
    (ℒs : ℕ → ↥(Problem.neumann.testSubmodule Ω p) →L[ℝ] ℝ)
    (_hμbd : ∃ M : NNReal, ∀ j, (μs j).totalVariation Set.univ ≤ (M : ENNReal))
    (_hμconv : ∀ φ : C(↥(Problem.neumann.carrier Ω), ℝ),
      Tendsto (fun j => ∫ᵛ x, φ x ∂<•(μs j)) atTop (𝓝 (∫ᵛ x, φ x ∂<•μ)))
    (_hℒ : Tendsto ℒs atTop (𝓝 ℒ))
    (_hbal : ∀ j, IsNeumannBalanced Ω hΩb p (μs j) (ℒs j))
    (U : ℕ → SobolevSpace Ω p)
    (_hU : ∀ j, IsEnergyNeumannSolution Ω hΩb hΩL p a (μs j) (ℒs j) (U j))
    (_hUmean : ∀ j, ∫ x in (Ω : Set (Fin n → ℝ)), (U j).value x = 0),
    IsNeumannBalanced Ω hΩb p μ ℒ ∧
      ∃ u : (Fin n → ℝ) → ℝ,
        (IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ u ∧
          ∫ x in (Ω : Set (Fin n → ℝ)), u x = 0) ∧
        (∀ v : (Fin n → ℝ) → ℝ,
          IsAbsoluteRenormalizedNeumannSolution Ω hΩb hΩL p hp hpn a μ ℒ v ∧
            ∫ x in (Ω : Set (Fin n → ℝ)), v x = 0 →
          v =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] u) ∧
        Selects Ω hΩb p hp hpn a U u :=
  PLaplace.selects_of_weak_neumann

/-- Every finite signed measure on `𝓜` has exactly one capacitary decomposition. -/
public theorem problem_existsUnique_capacitaryDecomposition :
    ∀ {n : ℕ} (P : Problem)
    (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (_hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (_hp : 2 < p) (_hpn : p < n)
    (μ : SignedMeasure ↥(P.carrier Ω)),
    ∃! d : SignedMeasure ↥(P.carrier Ω) × FiniteMeasure ↥(P.carrier Ω) ×
        FiniteMeasure ↥(P.carrier Ω),
      IsCapacitaryDecomposition p P Ω hΩb μ d.1 d.2.1 d.2.2 :=
  PLaplace.existsUnique_capacitaryDecomposition

/-- An energy measure has exactly one continuous extension `⟨μ, ·⟩ ∈ V'`. -/
public theorem problem_existsUnique_energyPairing :
    ∀ {n : ℕ} (P : Problem) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (_hp : 2 < p) (_hpn : p < n)
    (μ : SignedMeasure ↥(P.carrier Ω)) (_hμ : IsEnergyMeasure P Ω hΩb p μ),
    ∃! L : ↥(P.testSubmodule Ω p) →L[ℝ] ℝ, IsEnergyPairing P Ω hΩb hΩL p μ L :=
  PLaplace.existsUnique_energyPairing

/-- The Dirichlet energy problem with trace `g` and load `ℒ` has exactly one solution. -/
public theorem problem_existsUnique_liftEnergySolution :
    ∀ {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (hp : 2 < p) (hpn : p < n)
    (ν Λ : ℝ) (hν : 0 < ν) (hνΛ : ν < Λ)
    (a : (Fin n → ℝ) → (Fin n → ℝ) → (Fin n → ℝ)) (_ha : IsCaratheodory Ω a)
    (_hgrowth : SatisfiesGrowth Ω p hp hpn ν Λ hν hνΛ a)
    (g : TraceSpace Ω hΩb hΩL p) (ℒ : ↥(Problem.dirichlet.testSubmodule Ω p) →L[ℝ] ℝ),
    ∃! u₀ : SobolevSpace Ω p, Submodule.Quotient.mk u₀ = g ∧
      ∀ φ : ↥(Problem.dirichlet.testSubmodule Ω p),
        Integrable (fun x => dot (a x (WithLp.ofLp (u₀.grad x)))
            (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)))
          (volume.restrict (Ω : Set (Fin n → ℝ))) ∧
        ∫ x in (Ω : Set (Fin n → ℝ)),
            dot (a x (WithLp.ofLp (u₀.grad x))) (WithLp.ofLp ((φ : SobolevSpace Ω p).grad x)) =
          ℒ φ :=
  PLaplace.existsUnique_liftEnergySolution
