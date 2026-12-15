/-
Copyright (c) 2026 Scott Armstrong, Zohar Komargodski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Zohar Komargodski
-/

/- Adapted for Lean Pool from scottnarmstrong/KAM-dev at b6af80d73f92. -/
module

public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.ActionNbhd
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.ComplexStrip
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.IsDiophantine
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.RealHamiltonian
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.FrequencyMap
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.HamiltonianVectorField
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.HamiltonianVectorFieldC
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Defs.SymplecticForm
public import LeanPool.FixedSunPlanetaryKAM.Frozen.Planetary.Defs.Phase
public import LeanPool.FixedSunPlanetaryKAM.Kepler.Basic
public import LeanPool.FixedSunPlanetaryKAM.Canonical.Setting
public import LeanPool.FixedSunPlanetaryKAM.Fourier.ExpSums
public import LeanPool.FixedSunPlanetaryKAM.Strip.Limits
public import LeanPool.FixedSunPlanetaryKAM.Measure.McShane
public import LeanPool.FixedSunPlanetaryKAM.Measure.Lipeo
public import LeanPool.FixedSunPlanetaryKAM.Measure.Lipschitz

/-! # Part 11a, weak-KAM selection data

Carriers, explicit Euclidean seminorm helpers, the standing input structure `SelectionData`
(`sel-data`) and the separate perturbation premises `SelectionPerturbation`. No construction
output and no perturbation appear in `SelectionData`.
-/

@[expose] public noncomputable section
open Set Real MeasureTheory Filter Function
open scoped BigOperators Topology
namespace KAM.Planetary
open KAM KAM.Kepler
variable {n μ : ℕ} {t C₁ : ℝ}

/-- Real vectors in the selection construction. -/
abbrev SelectionR (n : ℕ) := Fin n → ℝ
/-- Complex vectors in the selection construction. -/
abbrev SelectionC (n : ℕ) := Fin n → ℂ
/-- Complex angle and displacement variables used at a selection step. -/
abbrev SelectionPhaseC (n : ℕ) := SelectionC n × SelectionC n
/-- A complex phase point together with its action parameter. -/
abbrev SelectionPoint (n : ℕ) := SelectionPhaseC n × SelectionC n

/-- Embed real selection coordinates in the complex vector space. -/
def selectionReal (x : SelectionR n) : SelectionC n := fun i => (x i : ℂ)
/-- Take the real part of each coordinate of a complex selection vector. -/
def selectionRe (x : SelectionC n) : SelectionR n := fun i => (x i).re
/-- Euclidean length of a real selection vector. -/
def selectionLength (x : SelectionR n) : ℝ := Real.sqrt (∑ i, x i ^ 2)
/-- Closed Euclidean neighbourhood of the compact set with the specified radius. -/
def selectionThick (K : Set (SelectionR n)) (v : ℝ) : Set (SelectionR n) :=
  {x | ∃ y ∈ K, selectionLength (x - y) ≤ v}
/-- Analytic domain in phase and parameter coordinates for a selection step. -/
def selectionDomain (r s : ℝ) (B : Set (SelectionC n)) : Set (SelectionPoint n) :=
  {x | x.1.1 ∈ complexStrip n r ∧ ‖x.1.2‖ < s ∧ x.2 ∈ B}
/-- Power of the directional scalar projection of the frequency map. -/
def selectionScalar (ρ : ℕ) (ω : SelectionR n → SelectionR n)
    (c y : SelectionR n) : ℝ := (∑ i, c i * ω y i) ^ ρ
/-- Explicit Euclidean diagonal tensor seminorm; ambient Pi norm remains the max norm. -/
def selectionDG (j : ℕ) (g : SelectionR n → ℝ) (y : SelectionR n) : ℝ :=
  sSup {v | ∃ a : SelectionR n, selectionLength a = 1 ∧
    v = |iteratedFDeriv ℝ j g y (fun _ => a)|}
/-- Supremum of the lengths of diagonal derivatives over unit directions. -/
def selectionDGVector (j : ℕ) (g : SelectionR n → SelectionR n)
    (y : SelectionR n) : ℝ :=
  sSup {v | ∃ a : SelectionR n, selectionLength a = 1 ∧
    v = selectionLength (iteratedFDeriv ℝ j g y (fun _ => a))}

/-- Literal standing scalar/geometric inputs; no perturbation or construction outputs. -/
structure SelectionData (n : ℕ) where
  /-- Highest derivative order needed in the finite-type hypothesis. -/
  μ : ℕ
  /-- Power of the scalar frequency projection used in the finite-type condition. -/
  ρ : ℕ
  /-- Diophantine exponent for the selected actions. -/
  τ : ℝ
  /-- Width parameter for the action neighbourhood. -/
  ϑ : ℝ
  /-- Analytic width of the initial angle strip. -/
  strip : ℝ
  /-- Uniform upper bound for the Hessian of the integrable Hamiltonian. -/
  C₁ : ℝ
  /-- Positive lower bound in the finite-type condition. -/
  β : ℝ
  /-- Uniform upper bound on the derivatives of the scalar frequency projections. -/
  M : ℝ
  /-- Allowed measure loss in selecting the actions. -/
  loss : ℝ
  /-- Initial compact set of real action parameters. -/
  K : Set (SelectionR n)
  /-- Integrable Hamiltonian on the complex action space. -/
  h : SelectionC n → ℂ
  n_pos : 1 ≤ n
  μ_pos : 1 ≤ μ
  rho_mem : ρ = 1 ∨ ρ = 2
  tau_nonneg : 0 ≤ τ
  tau_gap : (n : ℝ) * μ / ρ - 1 < τ
  compact : IsCompact K
  positive_measure : 0 < volume K
  theta_pos : 0 < ϑ
  theta_le : ϑ ≤ 1
  strip_pos : 0 < strip
  strip_le : strip ≤ 1
  hessian_normalized : 1 ≤ C₁
  beta_pos : 0 < β
  beta_le : β ≤ M
  loss_pos : 0 < loss
  loss_lt : ENNReal.ofReal loss < volume K
  holo : DifferentiableOn ℂ h (actionNbhd K (2 * ϑ))
  real : ∀ y : SelectionR n, selectionReal y ∈ actionNbhd K (2 * ϑ) →
    (h (selectionReal y)).im = 0
  hessian : ∀ b ∈ actionNbhd K (2 * ϑ),
    ‖fderiv ℂ (fun z i => fderiv ℂ h z (Pi.single i 1)) b‖ ≤ C₁
  finite_type : ∀ c : SelectionR n, selectionLength c = 1 → ∀ y ∈ K,
    ∃ j ≤ μ, β ≤ selectionDG j (selectionScalar ρ (frequencyMap h) c) y
  top_bounds : ∀ c : SelectionR n, selectionLength c = 1 → ∀ j : ℕ,
    1 ≤ j → j ≤ μ + 1 → ∀ y ∈ selectionThick K ϑ,
    ∀ a : Fin j → SelectionR n, (∀ i, selectionLength (a i) ≤ 1) →
    |iteratedFDeriv ℝ j (selectionScalar ρ (frequencyMap h) c) y a| ≤ M

/-- Perturbation premises, kept after the constants in every source theorem. -/
structure SelectionPerturbation (d : SelectionData n)
    (f : SelectionPhaseC n → ℂ) (ε : ℝ) : Prop where
  holo : DifferentiableOn ℂ f (complexStrip n d.strip ×ˢ actionNbhd d.K (2 * d.ϑ))
  periodic : ∀ z ∈ complexStrip n d.strip ×ˢ actionNbhd d.K (2 * d.ϑ),
    ∀ k : Fin n → ℤ, f (z.1 + (fun i => (k i : ℂ)), z.2) = f z
  real : ∀ z : Phase n, phaseToC z ∈
    complexStrip n d.strip ×ˢ actionNbhd d.K (2 * d.ϑ) → (f (phaseToC z)).im = 0
  bound : ∀ z ∈ complexStrip n d.strip ×ˢ actionNbhd d.K (2 * d.ϑ), ‖f z‖ ≤ ε

/-- The selection data indexed by their phase dimension. -/
def selData (d : SelectionData n) := d

end KAM.Planetary
