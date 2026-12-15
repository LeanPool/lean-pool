/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.ArcCofactorReduction
public import LeanPool.Hilbert16.Proof.Geometry.EndpointPowerLimits
public import LeanPool.Hilbert16.Proof.Geometry.QuadraticForcingIntegrable
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovArcDensity
public import LeanPool.Hilbert16.Proof.Geometry.TimeFactorIntegrability
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import LeanPool.Hilbert16.Proof.Geometry.MelnikovMeasure
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Endpoint powers and integrability of the Melnikov measure

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 243–250,
especially the endpoint estimates in the proof of `lem:melnikov` at line 249.
DAG node: `G06B_EndpointWeights`; route: `coord/PROOF_ROUTE.md`, Section 2, item 3.

All clocks below are those of the supplied complete `X0` orbit. The two endpoint
exponents use the corresponding, potentially different, saddle rates. Smoothness of
the positive measure density refers to its one-dimensional arc coordinate. Its exact
Euclidean gradient square is the sum of coordinate squares used in `melnikovMeasure`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Asymptotics
open scoped Topology ContDiff
open Hilbert16Target (Plane)

namespace Hilbert16.Melnikov.ConnectionData

variable {I : Type*} [Fintype I]

/-- Endpoint estimates for one reference saddle connection and its actual Melnikov measure.

Source: §2.3, lines 243–250 of `Hilbert16_PowerLowerBound_Proof.tex`, expanded by the
ten-step proof of DAG node `G06B_EndpointWeights`.

The witnesses `θ` and `τ` are inverse arc/time coordinates: `γ(t) = c(θ(t))` and
`γ(τ(s)) = c(s)`. The outgoing inward coordinate is `s`, and the incoming one is `1-s`.
The arbitrary coordinate change `ψ` is smooth at zero, fixes zero, and has positive
derivative there. Thus `ψ(r)` is positive and has a smooth inverse for small positive
`r`. It may be arbitrary away from that neighborhood. Limits expressed using `ψ(r)`
as `r → 0+` are exactly the corresponding limits in the new endpoint coordinate.
The time-derivative limits below imply comparison with `1 / ψ(r)`; the incoming
derivative retains its negative sign until the absolute value is taken.

The forcing `G` may have either sign or be zero. Only its pullback by `c` must be
smooth near the closed interval and vanish with its first derivative at both ends.
The separate measure clause requires simple endpoint zeros of `Q ∘ c` and interior
nonvanishing. It imposes no sign on `Q`. Its witness `h` is the explicitly identified
arc-coordinate density of the existing `melnikovMeasure`, with no replacement measure
or finiteness assumption. The `IsTheta` comparisons mean two-sided positive power
bounds: `h`, the powers, and the coordinate Jacobian are positive near each endpoint.
There is no assertion of density relative to planar area, and no uniform constants
across all positive saddle ratios. Empty perturbation index types are allowed.

Proof (the analytic obligations remain to be formalized):

1. Apply `G06B_ArcCofactorReduction` to the actual reference curve and orbit. It gives
   a smooth speed `a`, positive on `(0,1)`, with `X0(c(s)) = a(s)c'(s)`, the inverse
   coordinates `θ, τ`, and `τ' = 1/a`. The endpoint values are `a(0)=a(1)=0`,
   `a'(0)=λ₋`, `a'(1)=-μ₊`, `K(c(0))=-μ₋`, and `K(c(1))=λ₊`. The cofactor identities
   follow by differentiating `dF(X0)=KF` at a saddle: the kernel of the nonzero `dF`
   is the tangent eigenline, so `K` equals the other eigenvalue. The coordinates are
   those of the supplied `γ`, with its original normalization, and tend to the stated
   endpoints and infinities.

2. The fundamental theorem of calculus applied on finite oriented intervals and the
   chain rule give `E'=-kE`, `E>0` and `E(0)=1` from the actual definition of `E`.
   Consequently `w(s)=E(τ(s))` satisfies `w'=-K(c(s))w/a(s)`. All these functions are
   smooth on their specified domains; no improper integral is differentiated.

3. Apply `G06B_RegularSingularWeight` at the outgoing end to `a(r), K(c(r)), w(r)`.
   At the incoming end apply it to `-a(1-r), K(c(1-r)), w(1-r)`. The signed velocity
   derivatives are `λ₋` and `-μ₊`, so the exponents are `β₋=μ₋/λ₋` and `β₊=λ₊/μ₊`.
   The lemma subtracts `β log r` from `log w`; Taylor estimates make the derivative
   of the remainder bounded. The mean value inequality gives a finite remainder
   limit, whose exponential is strictly positive. It also gives
   `r |dt/dr| → 1/λ₋` or `1/μ₊`. Both exponents are positive.

4. Write `d=ψ'(0)>0`. Smooth endpoint regularity gives `ψ(r)/r → d` and `ψ'(r) → d`.
   Thus `E/ψ(r)^β → L/d^β > 0`. Multiplying the time-derivative formula by `ψ(r)`
   gives the same reciprocal-rate limit, because `(ψ(r)/r)/|ψ'(r)| → 1`. These are
   limits in a genuine regular coordinate, using its local smooth inverse. Mere
   interior smoothness and distance comparability would not suffice.

5. Put `g=G ∘ c`. Its zero value and derivative give quadratic endpoint bounds.
   Therefore `|w g/a|` is bounded by a constant times `s^(β₋+1)` near zero and
   `(1-s)^(β₊+1)` near one. Both powers are integrable by
   `intervalIntegral.integrableOn_Ioo_rpow_iff`. On a compact middle interval all
   factors are bounded and `a` is bounded away from zero. Domination gives
   integrability on `(0,1)`. Apply
   `MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul` to `τ`, whose
   image of `(0,1)` is all of `ℝ`, to obtain absolute time integrability.

6. Along `γ`, the source time factor is `1+TZ ≥ 1` for every fixed `T ≥ 0`.
   Its reciprocal is continuous and at most one, so the same absolute integrable
   majorant proves the divided forcing assertion. Zeros of `Z` cause no singularity.

7. Put `q=Q ∘ c` and `J(s)=Σᵢ(dF(c(s))(eᵢ))²`. Define
   `h(s)=w(s)q(s)²J(s)|τ'(s)|`. On each Borel plane set, unfold the existing measure's
   `map` and `withDensity`, then use
   `MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul` for `τ` on `(0,1)`.
   The inverse identity `γ(τ(s))=c(s)` proves the displayed equality of measures.
   The map `c` is measurable for the restricted weighted measure because it is
   continuous on the interval; no global regularity of its total extension is needed.

8. A simple endpoint zero gives `q(r)/r → q'(0) ≠ 0` and
   `q(1-r)/r → -q'(1) ≠ 0`. The coordinate-square sum `J` is smooth and strictly
   positive on the closed arc: a nonzero covector has a nonzero coordinate value.
   Hence `q²` is comparable to the inward coordinate squared, and `J` is bounded
   above and away from zero near both ends. Step 3 yields the density powers
   `β₋+1` and `β₊+1`. A change to `ψ(r)` divides the density by `|ψ'(r)|`, giving
   exactly the two `IsTheta` statements below.

9. Integrate these two endpoint power bounds and the bounded middle density to get
   `IntegrableOn h (0,1)`. The equality of measures then gives finite total mass.
   On the open arc the factors defining `h` are smooth, `w,J,τ'` are positive and
   `q` is nonzero, proving smooth strict positivity, including on every compact
   interior subarc. Division by the positive Euclidean speed of `c` gives the
   equivalent arclength density if needed.

10. If `z=O(ψ(r(t))²)` at either end, step 4 bounds `|Ez|` by a constant times
    `ψ(r(t))^(β+2)`. The coordinate tends to zero, and `β+2>0`, so this expression
    tends to zero. Squeezing gives the boundary limit without any regularity
    assumption on `z`.
-/
theorem endpointWeights (D : Hilbert16.Melnikov.ConnectionData I) :
    let βMinus := D.muMinus / D.lambdaMinus
    let βPlus := D.lambdaPlus / D.muPlus
    ∃ (θ τ : ℝ → ℝ),
      ContDiff ℝ ∞ θ ∧ ContDiffOn ℝ ∞ τ (Ioo 0 1) ∧
      StrictMono θ ∧ StrictMonoOn τ (Ioo 0 1) ∧
      range θ = Ioo 0 1 ∧
      (∀ t, D.gamma t = D.curve (θ t)) ∧
      (∀ t, τ (θ t) = t) ∧
      (∀ s ∈ Ioo 0 1, θ (τ s) = s ∧ D.gamma (τ s) = D.curve s) ∧
      (∀ s ∈ Ioo 0 1, 0 < deriv τ s) ∧
      Tendsto θ atBot (𝓝 0) ∧ Tendsto θ atTop (𝓝 1) ∧
      Tendsto τ (𝓝[>] 0) atBot ∧ Tendsto τ (𝓝[<] 1) atTop ∧
      (∀ (ψ : ℝ → ℝ), ContDiffAt ℝ ∞ ψ 0 → ψ 0 = 0 → 0 < deriv ψ 0 →
        (∃ LMinus LPlus : ℝ, 0 < LMinus ∧ 0 < LPlus ∧
          Tendsto (fun r ↦ D.integratingFactor (τ r) / (ψ r) ^ βMinus) (𝓝[>] 0) (𝓝 LMinus) ∧
          Tendsto (fun r ↦ D.integratingFactor (τ (1 - r)) / (ψ r) ^ βPlus)
            (𝓝[>] 0) (𝓝 LPlus)) ∧
        Tendsto (fun r ↦ ψ r * |deriv τ r / deriv ψ r|)
          (𝓝[>] 0) (𝓝 (D.lambdaMinus⁻¹)) ∧
        Tendsto (fun r ↦ ψ r * |deriv (fun s ↦ τ (1 - s)) r / deriv ψ r|)
          (𝓝[>] 0) (𝓝 (D.muPlus⁻¹)) ∧
        (∀ z : ℝ → ℝ, z =O[atBot] (fun t ↦ (ψ (θ t)) ^ 2) →
          Tendsto (fun t ↦ D.integratingFactor t * z t) atBot (𝓝 0)) ∧
        (∀ z : ℝ → ℝ, z =O[atTop] (fun t ↦ (ψ (1 - θ t)) ^ 2) →
          Tendsto (fun t ↦ D.integratingFactor t * z t) atTop (𝓝 0))) ∧
      (∀ G : Plane → ℝ,
        (∃ U : Set ℝ, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧
          ContDiffOn ℝ ∞ (fun s ↦ G (D.curve s)) U) →
        G (D.curve 0) = 0 → deriv (fun s ↦ G (D.curve s)) 0 = 0 →
        G (D.curve 1) = 0 → deriv (fun s ↦ G (D.curve s)) 1 = 0 →
        Integrable (fun t ↦ D.integratingFactor t * G (D.gamma t)) ∧
        ∀ T : ℝ, 0 ≤ T → Integrable (fun t ↦
          D.integratingFactor t * G (D.gamma t) / D.timeFactor T (D.gamma t))) ∧
      (∀ Q : Plane → ℝ,
        (∃ U : Set ℝ, IsOpen U ∧ Icc (0 : ℝ) 1 ⊆ U ∧
          ContDiffOn ℝ ∞ (fun s ↦ Q (D.curve s)) U) →
        Q (D.curve 0) = 0 → deriv (fun s ↦ Q (D.curve s)) 0 ≠ 0 →
        Q (D.curve 1) = 0 → deriv (fun s ↦ Q (D.curve s)) 1 ≠ 0 →
        (∀ s ∈ Ioo 0 1, Q (D.curve s) ≠ 0) →
        IsFiniteMeasure (D.melnikovMeasure Q) ∧
        ∃ h : ℝ → ℝ,
          ContDiffOn ℝ ∞ h (Ioo 0 1) ∧
          (∀ s ∈ Ioo 0 1, 0 < h s) ∧ IntegrableOn h (Ioo 0 1) ∧
          (∀ s ∈ Ioo 0 1, h s =
            D.integratingFactor (τ s) * Q (D.curve s) ^ 2 *
              (∑ j : Fin 2, (fderiv ℝ D.F (D.curve s) (Pi.single j 1)) ^ 2) *
              |deriv τ s|) ∧
          D.melnikovMeasure Q = Measure.map D.curve
            ((volume.restrict (Ioo (0 : ℝ) 1)).withDensity (fun s ↦ ENNReal.ofReal (h s))) ∧
          ∀ (ψ : ℝ → ℝ), ContDiffAt ℝ ∞ ψ 0 → ψ 0 = 0 → 0 < deriv ψ 0 →
            ((fun r ↦ h r / |deriv ψ r|) =Θ[𝓝[>] 0] (fun r ↦ (ψ r) ^ (βMinus + 1))) ∧
            ((fun r ↦ h (1 - r) / |deriv ψ r|) =Θ[𝓝[>] 0]
              (fun r ↦ (ψ r) ^ (βPlus + 1)))) := by
  obtain ⟨N, a, θ, τ, hreg, _, hspeed, hclock, hK, _, _⟩ := D.arcCofactorReduction
  have hend := D.endpointPowerLimits N a θ τ hreg hspeed.1 hspeed.2.2.1
    hspeed.2.2.2.1 hspeed.2.2.2.2.1 hspeed.2.2.2.2.2 hclock hK
  obtain ⟨hθ, hτ, hθmono, hτmono, hθrange, hτrange, hγ, hτθ, hθτ,
    hθder, hτder, _, hθbot, hθtop, hτbot, hτtop⟩ := hclock
  have hτpos (s : ℝ) (hs : s ∈ Ioo 0 1) : 0 < deriv τ s := by
    rw [(hτder s hs).deriv]
    exact inv_pos.mpr (hspeed.1 s hs)
  have hγsmooth : ContDiff ℝ ∞ D.gamma := by
    have hc := D.curve_smooth.comp_contDiff hθ (fun t ↦
      D.interval_subset_arcDomain (Ioo_subset_Icc_self
        (hθrange ▸ mem_range_self t)))
    have heq : D.gamma = D.curve ∘ θ := funext hγ
    rw [heq]
    exact hc
  have hcanonical := hend (fun r : ℝ ↦ r) contDiffAt_id rfl (by simp)
  simp only [deriv_id'', div_one] at hcanonical
  obtain ⟨hweight, hspeedMinus, hspeedPlus, _, _⟩ := hcanonical
  refine ⟨θ, τ, hθ, hτ, hθmono, hτmono, hθrange, hγ, hτθ, hθτ, hτpos,
    hθbot, hθtop, hτbot, hτtop, hend, ?_, ?_⟩
  · intro G hG hG0 hdG0 hG1 hdG1
    have hi := D.quadraticForcingIntegrable τ hτ hτmono.injOn hτrange
      (fun s hs ↦ (hθτ s hs).2) hτpos hweight hspeedMinus hspeedPlus
      G hG hG0 hdG0 hG1 hdG1
    exact ⟨hi, fun T hT ↦ D.integrableDivTimeFactor _ hi T hT⟩
  · exact D.melnikovArcDensity τ hτ hτmono.injOn hτrange
      (fun s hs ↦ (hθτ s hs).2) hτpos hγsmooth hweight hspeedMinus hspeedPlus

end Hilbert16.Melnikov.ConnectionData
