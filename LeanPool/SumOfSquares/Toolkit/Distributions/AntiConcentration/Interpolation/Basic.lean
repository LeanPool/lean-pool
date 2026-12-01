/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Conditioning
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Stein pairs and the interpolation

The definitions of the Stein interpolation (`…AntiConcentration.Interpolation`). Let `Y` be a
random vector in `ℝ^ι` on a probability space `(Ω, P)`, and `G` a standard Gaussian independent
of `Y` (an inner integral against `gaussianReal 0 1`).

* A **Stein pair** `(H, r)` of order `m` (`SoS.AntiConcentration.SteinPair`): `Y` is isotropic
  with moments through order `2m`, `H` and `r` are square integrable, and
  `E [Yᵢ f(Y)] = E [(H ∇f(Y))ᵢ] + E [rᵢ f(Y)]` for polynomials `f` of degree at most `m - 1`.
* Its **bounds** (`SoS.AntiConcentration.SteinBounds`): `E S² ≤ K_s² I` for `S = (H + Hᵀ)/2`,
  `E Hᵀ H ≤ K_h² I`, `E r rᵀ ≤ η² I`, and `Var Tr (B H) ≤ J ζ^α` for `B ≥ 0`, `Tr B ≤ 1`,
  `B ≤ ζ I`.
* The **interpolation** `W_{ρ,μ}(v) = ⟨ρ v + (1 - ρ) μ, x⟩ + √(1 - ρ²) √(1 - ‖μ‖²) g`, a
  polynomial of degree at most one in `v` (`SoS.AntiConcentration.interpPoly`), and the centering
  `v ↦ v - μ` (`SoS.AntiConcentration.centerSubst`).
* The **endpoint bound** `E q(⟨μ, Y⟩ + √(1 - ‖μ‖²) G) ≤ b` for `‖μ‖ ≤ 1`
  (`SoS.AntiConcentration.EndpointBound`), the **derivative bound** `E L' p(W_{ρ,μ}(v))² ≤ B²`
  for `‖μ‖ ≤ 1`, `ρ ∈ [0, 1]`, and sphere pseudo-expectations `L'` of degree `2m`
  (`SoS.AntiConcentration.DerivBound`), and the interpolated value
  `F(ρ) = E L q(W_{ρ,μ}(v))` (`SoS.AntiConcentration.interpValue`).
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset Matrix MeasureTheory ProbabilityTheory

namespace AntiConcentration

open Conditioning

variable {ι : Type*} [Fintype ι] {Ω : Type*} [MeasurableSpace Ω]

section Hypotheses

variable [DecidableEq ι]

/-- A **Stein pair** `(H, r)` of order `m` for a random vector `Y`: `Y` is isotropic with moments
through order `2m`, `H` and `r` have square-integrable entries, and
`E [Yᵢ f(Y)] = E [∑ⱼ Hᵢⱼ ∂ⱼ f(Y)] + E [rᵢ f(Y)]` for every polynomial `f` of degree at most
`m - 1`. -/
structure SteinPair (P : Measure Ω) (Y : Ω → ι → ℝ) (H : Ω → Matrix ι ι ℝ) (r : Ω → ι → ℝ)
    (m : ℕ) : Prop where
  /-- `Y` is measurable. -/
  aemeasurable : AEMeasurable Y P
  /-- `E ‖Y‖^{2m} < ∞`. -/
  integrable_pow : Integrable (fun ω ↦ (∑ i, Y ω i ^ 2) ^ m) P
  /-- The entries of `H` are square integrable. -/
  memLp_H : ∀ i j, MemLp (fun ω ↦ H ω i j) 2 P
  /-- The entries of `r` are square integrable. -/
  memLp_r : ∀ i, MemLp (fun ω ↦ r ω i) 2 P
  /-- `E Y Yᵀ = I`. -/
  isotropic : ∀ i j, ∫ ω, Y ω i * Y ω j ∂P = if i = j then 1 else 0
  /-- The Stein identity for test polynomials of degree at most `m - 1`. -/
  stein : ∀ f : MvPolynomial ι ℝ, f.totalDegree + 1 ≤ m → ∀ i,
    ∫ ω, Y ω i * eval (Y ω) f ∂P =
      ∫ ω, ∑ j, H ω i j * eval (Y ω) (pderiv j f) ∂P + ∫ ω, r ω i * eval (Y ω) f ∂P

/-- The **bounds** of a Stein pair: `E S² ≤ K_s² I` for `S = (H + Hᵀ)/2`, `E Hᵀ H ≤ K_h² I`,
`E r rᵀ ≤ η² I`, and `Var Tr (B H) ≤ J ζ^α` for every `B ≥ 0` with `Tr B ≤ 1` and `B ≤ ζ I`, with
`K_s, K_h, η ≥ 0` and `0 < α ≤ 1`. -/
structure SteinBounds (P : Measure Ω) (H : Ω → Matrix ι ι ℝ) (r : Ω → ι → ℝ)
    (Ks Kh η J α : ℝ) : Prop where
  /-- `K_s ≥ 0`. -/
  Ks_nonneg : 0 ≤ Ks
  /-- `K_h ≥ 0`. -/
  Kh_nonneg : 0 ≤ Kh
  /-- `η ≥ 0`. -/
  η_nonneg : 0 ≤ η
  /-- `α > 0`. -/
  α_pos : 0 < α
  /-- `α ≤ 1`. -/
  α_le_one : α ≤ 1
  /-- `E S² ≤ K_s² I`. -/
  sqMeanLE_symmPart : SqMeanLE (fun ω ↦ symmPart (H ω)) P Ks
  /-- `E Hᵀ H ≤ K_h² I`. -/
  sqMeanLE : SqMeanLE H P Kh
  /-- `E r rᵀ ≤ η² I`. -/
  residual_le : ∀ c : ι → ℝ, ∫ ω, (r ω ⬝ᵥ c) ^ 2 ∂P ≤ η ^ 2 * ∑ i, c i ^ 2
  /-- `Var Tr (B H) ≤ J ζ^α` for `B ≥ 0`, `Tr B ≤ 1`, `0 ≤ ζ`, and `B ≤ ζ I`. -/
  variance_trace_le : ∀ (B : Matrix ι ι ℝ) (ζ : ℝ), B.PosSemidef → B.trace ≤ 1 → 0 ≤ ζ →
    (ζ • (1 : Matrix ι ι ℝ) - B).PosSemidef → variance (fun ω ↦ (B * H ω).trace) P ≤ J * ζ ^ α

end Hypotheses

/-- The interpolation `W_{ρ,μ}(v) = ⟨ρ v + (1 - ρ) μ, x⟩ + √(1 - ρ²) √(1 - ‖μ‖²) g`, a polynomial
of degree at most one in `v`. -/
noncomputable def interpPoly (ρ : ℝ) (μ x : ι → ℝ) (g : ℝ) : MvPolynomial ι ℝ :=
  ∑ i, C (x i) * (C ρ * X i + C ((1 - ρ) * μ i)) +
    C (√(1 - ρ ^ 2) * √(1 - ∑ i, μ i ^ 2) * g)

/-- The centering `v ↦ v - μ`, as a substitution. -/
noncomputable def centerSubst (μ : ι → ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ :=
  aeval fun a ↦ X a - C (μ a)

/-- The **endpoint bound** `E q(⟨μ, Y⟩ + √(1 - ‖μ‖²) G) ≤ b` for every `‖μ‖ ≤ 1`, with `G` a
standard Gaussian independent of `Y`. -/
def EndpointBound (P : Measure Ω) (Y : Ω → ι → ℝ) (q : MvPolynomial (Fin 1) ℝ) (b : ℝ) : Prop :=
  ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 →
    ∫ ω, ∫ g, eval (fun _ ↦ ∑ i, μ i * Y ω i + √(1 - ∑ i, μ i ^ 2) * g) q
      ∂gaussianReal 0 1 ∂P ≤ b

/-- The **derivative bound** `E L' p(W_{ρ,μ}(v))² ≤ B²` for every `‖μ‖ ≤ 1`, `ρ ∈ [0, 1]`, and
pseudo-expectation `L'` of degree `2m` on the sphere. -/
def DerivBound (P : Measure Ω) (Y : Ω → ι → ℝ) (p : MvPolynomial (Fin 1) ℝ) (m : ℕ) (B : ℝ) :
    Prop :=
  ∀ μ : ι → ℝ, ∑ i, μ i ^ 2 ≤ 1 → ∀ ρ : ℝ, 0 ≤ ρ → ρ ≤ 1 →
    ∀ L' : PseudoExpectation ι (2 * m), L'.Satisfies (sphereSystem ι) →
      ∫ ω, ∫ g, L' (aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) p ^ 2) ∂gaussianReal 0 1 ∂P ≤ B ^ 2

/-- The interpolated value `F(ρ) = E L q(W_{ρ,μ}(v))`. -/
noncomputable def interpValue {ℓ : ℕ} (P : Measure Ω) (Y : Ω → ι → ℝ)
    (q : MvPolynomial (Fin 1) ℝ) (L : PseudoExpectation ι ℓ) (μ : ι → ℝ) (ρ : ℝ) : ℝ :=
  ∫ ω, ∫ g, L (aeval (fun _ ↦ interpPoly ρ μ (Y ω) g) q) ∂gaussianReal 0 1 ∂P

end AntiConcentration

end SoS
