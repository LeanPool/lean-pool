/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

module

public import LeanPool.FiniteStateNormality.Agafonov.Algthermo.ProfileLikelihood
public import LeanPool.FiniteStateNormality.Agafonov.FiniteStateDimension
public import LeanPool.FiniteStateNormality.Agafonov.Kamae1973.BlockFamilyDefs
public import LeanPool.FiniteStateNormality.Agafonov.Target
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Pressure, cylinder laws and equilibrium sequences

The partition-function and dimension frame of *Partition functions of finite-state
energies and loss of normality*, §§2–3. Block-family entropy is in nats, and
pressure, mean energy and the dimension formulas use bits.
-/

@[expose] public section



namespace Agafonov.Algthermo
open Filter Topology
open scoped BigOperators
noncomputable section

/-- Base-two logarithm used in the partition functions. -/
def logBits (u : ℝ) : ℝ := Real.log u / Real.log 2

/-- Subadditivity and linear growth for an energy extended by zero to the empty word. -/
def IsWordEnergy {b : ℕ} (A : List (Fin b) → ℝ) : Prop :=
  A [] = 0 ∧ (∀ u v, A (u ++ v) ≤ A u + A v) ∧
    ∃ C : ℝ, ∀ w, |A w| ≤ C * w.length

/-- Unnormalized partition function at a fixed word length. -/
def wordPartition {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Fin b, (2 : ℝ) ^ (β * A (List.ofFn w))

/-- Log partition function per letter at length n. -/
def pressureAtLength {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ) (n : ℕ) : ℝ :=
  logBits (wordPartition A β n) / n

/-- Asymptotic pressure. Convergence to this value is part of the pressure theorem. -/
def wordPressure {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ) : ℝ :=
  limsup (pressureAtLength A β) atTop

/-- Mean energy per letter at length n for a uniform iid source. -/
def uniformEnergyAtLength {b : ℕ} (A : List (Fin b) → ℝ) (n : ℕ) : ℝ :=
  (∑ w : Fin n → Fin b, A (List.ofFn w)) / (b : ℝ) ^ n / n

/-- Mean energy of the uniform Bernoulli source. -/
def uniformMeanEnergy {b : ℕ} (A : List (Fin b) → ℝ) : ℝ :=
  limsup (uniformEnergyAtLength A) atTop

/-- The zero set of the pressure excess above the uniform normal line. -/
def normalTemperatures {b : ℕ} (A : List (Fin b) → ℝ) : Set ℝ :=
  {β | wordPressure A β = logBits b + β * uniformMeanEnergy A}

/-- Asymptotic mean energy under a stationary cylinder law. -/
def lawMeanEnergy {b : ℕ} (A : List (Fin b) → ℝ) (μ : BlockFamily (Fin b)) : ℝ :=
  liminf (fun n : ℕ => (∑ w : Fin n → Fin b, μ.law n w * A (List.ofFn w)) / n) atTop

/-- The stationary law attains the pressure variational bound. -/
def IsEnergyEquilibrium {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ)
    (μ : BlockFamily (Fin b)) : Prop :=
  μ.entropyRate / Real.log 2 + β * lawMeanEnergy A μ = wordPressure A β

/-- Every subsequential empirical law attains the pressure. -/
def IsEquilibriumSequence {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ)
    (x : ℕ → Fin b) : Prop :=
  ∀ S μ, IsLimitProfile x S μ → IsEnergyEquilibrium A β μ

/-- Recognition of the uniform iid law on cylinder coordinates. -/
def IsUniformCylinderLaw {b : ℕ} (μ : BlockFamily (Fin b)) : Prop :=
  ∀ n w, μ.law n w = ((b : ℝ) ^ n)⁻¹

/-- The uniform iid law is the unique maximizing measure. -/
def UniformUniqueEquilibrium {b : ℕ} (A : List (Fin b) → ℝ) (β : ℝ) : Prop :=
  ∃ μ, IsUniformCylinderLaw μ ∧ IsEnergyEquilibrium A β μ ∧
    ∀ ν, IsEnergyEquilibrium A β ν → ν = μ

/-- Existence and convexity of pressure, and the closed normal interval. -/
def EnergyPressureStatement : Prop :=
  ∀ (b : ℕ), 2 ≤ b → ∀ A : List (Fin b) → ℝ, IsWordEnergy A →
    (∀ β, Tendsto (pressureAtLength A β) atTop (𝓝 (wordPressure A β))) ∧
    Tendsto (uniformEnergyAtLength A) atTop (𝓝 (uniformMeanEnergy A)) ∧
    ConvexOn ℝ Set.univ (wordPressure A) ∧
    (∀ β, logBits b + β * uniformMeanEnergy A ≤ wordPressure A β) ∧
    0 ∈ normalTemperatures A ∧ IsClosed (normalTemperatures A) ∧
    Set.OrdConnected (normalTemperatures A)

/-- Lutz–Nandakumar–Pulari entropy formulas over all empirical limit points. -/
def EmpiricalDimensionStatement : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (x : ℕ → Fin b),
    let α := LetterDistribution.uniform b (by omega)
    let rates : Set ℝ := {r | ∃ S μ, IsLimitProfile x S μ ∧ r = μ.entropyRate / Real.log b}
    finiteStateDimension α x = sInf rates ∧ finiteStateStrongDimension α x = sSup rates

/-- Ordinary and strong rational finite-state dimension equal the
extremal alphabet-normalized entropy rates of the stationary limit profiles. -/
theorem empiricalDimension : EmpiricalDimensionStatement := by
  intro b hb x
  have lower := empiricalDimension_lower b hb x
  have ordinary := empiricalDimension_ordinary_upper b hb x
    (Agafonov.exists_isLimitProfile_subset x)
    (Agafonov.Kamae1973.finiteLawEntropy_continuous (C:=Fin b))
  have strong := empiricalDimension_strong_upper b hb x
    (Agafonov.exists_isLimitProfile_subset x)
    (Agafonov.Kamae1973.finiteLawEntropy_continuous (C:=Fin b))
    (fun μ a c => Agafonov.Kamae1973.blockEntropy_subadditive μ a c)
  exact ⟨le_antisymm ordinary lower.1, le_antisymm strong lower.2⟩

/-- Equilibrium dimension frame, including differentiable and normal-temperature cases. -/
def EquilibriumDimensionStatement : Prop :=
  ∀ (b : ℕ) (hb : 2 ≤ b) (A : List (Fin b) → ℝ), IsWordEnergy A →
    ∀ (β : ℝ) (x : ℕ → Fin b), IsEquilibriumSequence A β x →
    let P := wordPressure A
    let α := LetterDistribution.uniform b (by omega)
    let D := finiteStateDimension α x
    let U := finiteStateStrongDimension α x
    let spectrum : Set ℝ := {y | ∃ e : ℝ,
      (∀ t : ℝ, P β + (t - β) * e ≤ P t) ∧ y = P β - β * e}
    D * logBits b ∈ spectrum ∧ U * logBits b ∈ spectrum ∧
      (DifferentiableAt ℝ P β → D = (P β - β * deriv P β) / logBits b ∧ U = D) ∧
      (β ∈ interior (normalTemperatures A) → IsNormal x) ∧
      (β ∉ normalTemperatures A → ¬ IsNormal x)

end
end Agafonov.Algthermo
