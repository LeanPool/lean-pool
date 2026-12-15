/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.SourceEdgeSpeedJet
public import LeanPool.Hilbert16.Proof.Analysis.RegularArcNormalizedOrbit
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceFamily
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.ChebyshevGeometry
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceSmoothness
public import LeanPool.Hilbert16.Proof.Geometry.HostSourceAlgebra
public import LeanPool.Hilbert16.Proof.Geometry.HostSaddleConnections
public import LeanPool.Hilbert16.Proof.Geometry.RegularArcOrbit
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import LeanPool.Hilbert16.Analysis.Calculus.ClosedIntervalSmoothExtension

/-!
# Fixed edge rays and varying saddle rates of the specified source family

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.2, lines 205–213,
§2.3, lines 232–250, and §2.4, lines 265–280; `coord/PROOF_ROUTE.md`, Section 2, items 3–5.
DAG node: `G11D_SourceEdgeSaddleData`.

All fields below concern the existing `HostSourceFamily.parameterField` and the existing
`HostSectionGaps.edgePoint`. The structure records witnesses supplied by the existence
theorem; it is not a hypothesis on the final host. The rays are fixed normalized edge
tangents in the frozen target's norm. Only the rates and orbit time parametrizations
vary with τ. No section, gap, or alternative polynomial field is defined here.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.SourceEdgeSaddleData

open Set Filter HostSourceFamily HostSectionGaps
open Hilbert16Target (Plane)
open scoped Topology ContDiff

/-- The fixed unit outgoing tangent, source §2.2, lines 209–213.
Nonvanishing and unit length are proved in `sourceEdgeSaddleData`. -/
def outgoingRay {s : ℕ} (d : HostSourceFamily.Data s) (e : Edge s) : Plane :=
  ‖deriv (edgePoint d e) 0‖⁻¹ • deriv (edgePoint d e) 0

/-- The fixed incoming ray points from the saddle back into its incident edge.
Source: §2.2, lines 209–213. Its eigenvalue is negative for forward time. -/
def incomingRay {s : ℕ} (d : HostSourceFamily.Data s) (e : Edge s) : Plane :=
  ‖deriv (edgePoint d e) 1‖⁻¹ • (-deriv (edgePoint d e) 1)

/-- The source edge, scalar speed, endpoint eigenpairs, and actual complete orbits.

Source: §§2.2–2.4, with the analytic interface expanded in the node's proof.
`speedDomain` is fixed independently of τ. `speed` may use a smooth extension of the
edge outside [0,1]; its tangent identity uses the ORIGINAL edge throughout [0,1].
The outgoing and incoming eigenvalues are exactly the derivatives of this same speed
at 0 and 1. The q quantifiers are unrestricted. The infinite-time trajectories are
only chosen pointwise for each τ and each interior centering point.
-/
structure Data {s : ℕ} (d : HostSourceFamily.Data s) (T δ : ℝ) where
  /-- Joint smoothness of the actual polynomial field on all parameter/state space. -/
  field_smooth :
    ContDiff ℝ ∞ (fun x : Parameters s × Plane ↦ parameterField d T x.1 x.2)
  edge_start : ∀ e, edgePoint d e 0 = vertexPoint d e
  edge_finish : ∀ e, edgePoint d e 1 = vertexPoint d (ChebyshevGeometry.next e)
  endpoints_distinct : ∀ e, edgePoint d e 0 ≠ edgePoint d e 1
  edge_injective : ∀ e, InjOn (edgePoint d e) (Icc 0 1)
  edge_smooth : ∀ e, ∀ r ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (edgePoint d e) r
  edge_regular : ∀ e, ∀ r ∈ Icc (0 : ℝ) 1, deriv (edgePoint d e) r ≠ 0
  /-- One spatial neighborhood per edge, containing both endpoints. -/
  speedDomain : Edge s → Set ℝ
  speedDomain_open : ∀ e, IsOpen (speedDomain e)
  speedDomain_contains : ∀ e, Icc (0 : ℝ) 1 ⊆ speedDomain e
  /-- Smooth scalar extension of the source tangent speed, with arguments (τ,r). -/
  speed : Edge s → ℝ → ℝ → ℝ
  speed_smooth : ∀ e,
    ContDiffOn ℝ ∞ (fun x : ℝ × ℝ ↦ speed e x.1 x.2) (univ ×ˢ speedDomain e)
  speed_zero : ∀ e τ, |τ| < δ → speed e τ 0 = 0
  speed_one : ∀ e τ, |τ| < δ → speed e τ 1 = 0
  speed_pos : ∀ e τ, |τ| < δ → ∀ r ∈ Ioo (0 : ℝ) 1, 0 < speed e τ r
  tangent_identity : ∀ e τ, |τ| < δ → ∀ r ∈ Icc (0 : ℝ) 1,
    parameterField d T (0, τ) (edgePoint d e r) = speed e τ r • deriv (edgePoint d e) r
  /-- Every corner remains fixed, even for unrestricted q. -/
  vertex_zero : ∀ (q : Edge s → ℝ) τ, |τ| < δ → ∀ k,
    parameterField d T (q, τ) (vertexPoint d k) = 0
  /-- Linearization is independent of q at fixed τ, not independent of τ. -/
  vertex_linearization : ∀ (q : Edge s → ℝ) τ, |τ| < δ → ∀ k,
    fderiv ℝ (parameterField d T (q, τ)) (vertexPoint d k) =
      fderiv ℝ (parameterField d T (0, τ)) (vertexPoint d k)
  outgoing_unit : ∀ e, ‖outgoingRay d e‖ = 1
  incoming_unit : ∀ e, ‖incomingRay d e‖ = 1
  outgoing_rate_smooth : ∀ e,
    ContDiffOn ℝ ∞ (fun τ ↦ deriv (speed e τ) 0) (Ioo (-δ) δ)
  incoming_rate_smooth : ∀ e,
    ContDiffOn ℝ ∞ (fun τ ↦ deriv (speed e τ) 1) (Ioo (-δ) δ)
  outgoing_rate_pos : ∀ e τ, |τ| < δ → 0 < deriv (speed e τ) 0
  incoming_rate_neg : ∀ e τ, |τ| < δ → deriv (speed e τ) 1 < 0
  outgoing_eigenvector : ∀ e (q : Edge s → ℝ) τ, |τ| < δ →
    fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 0) (outgoingRay d e) =
      deriv (speed e τ) 0 • outgoingRay d e
  incoming_eigenvector : ∀ e (q : Edge s → ℝ) τ, |τ| < δ →
    fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 1) (incomingRay d e) =
      deriv (speed e τ) 1 • incomingRay d e
  /-- The other direction at the outgoing endpoint is strictly stable. -/
  outgoing_opposite : ∀ e (q : Edge s → ℝ) τ, |τ| < δ →
    ∃ (κ : ℝ) (v : Plane), κ < 0 ∧ v ≠ 0 ∧
      fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 0) v = κ • v
  /-- The other direction at the incoming endpoint is strictly unstable. -/
  incoming_opposite : ∀ e (q : Edge s → ℝ) τ, |τ| < δ →
    ∃ (rate : ℝ) (v : Plane), 0 < rate ∧ v ≠ 0 ∧
      fderiv ℝ (parameterField d T (q, τ)) (edgePoint d e 1) v = rate • v
  /-- Actual complete regular trajectories with exact images and normalized tail limits. -/
  orbit_exists : ∀ e τ, |τ| < δ → ∀ r₀ ∈ Ioo (0 : ℝ) 1,
    ∃ γ : ℝ → Plane,
      γ 0 = edgePoint d e r₀ ∧ Function.Injective γ ∧
      range γ = edgePoint d e '' Ioo 0 1 ∧
      (∀ t, HasDerivAt γ (parameterField d T (0, τ) (γ t)) t) ∧
      (∀ t, parameterField d T (0, τ) (γ t) ≠ 0) ∧
      Tendsto γ atBot (𝓝 (edgePoint d e 0)) ∧
      Tendsto γ atTop (𝓝 (edgePoint d e 1)) ∧
      Tendsto (fun t ↦ ‖γ t - edgePoint d e 0‖⁻¹ • (γ t - edgePoint d e 0))
        atBot (𝓝 (outgoingRay d e)) ∧
      Tendsto (fun t ↦ ‖γ t - edgePoint d e 1‖⁻¹ • (γ t - edgePoint d e 1))
        atTop (𝓝 (incomingRay d e)) ∧
      (∀ t, γ t ≠ edgePoint d e 0 ∧ γ t ≠ edgePoint d e 1)

/-- The exact source family supplies fixed rays, smooth varying rates and complete edges.

Source: §2.2, lines 205–213; §2.3, lines 232–250; §2.4, lines 265–280.
DAG node: `G11D_SourceEdgeSaddleData`. Proof to be formalized:

1. Use `parameterField_contDiff`, `vertex_jet` and `hostSaddleConnections` for the
specified source weights. Transport pair coordinates to `Plane` by the continuous
linear equivalence underlying `finTwoArrowEquiv`. This transports derivatives,
the two saddle eigenvalues, and complete connections. The geometry supplies closed
edge injectivity, endpoint identities, pointwise smoothness and nonzero tangents.
In particular the endpoints are distinct. Take δ=ratioRadius d, positive by ratio_pos.

2. Extend each coordinate of the fixed edge c from [0,1] to a globally smooth function
using `closedIntervalSmoothExtension`. Write the resulting smooth curve as cHat. It equals
c on [0,1], and its derivatives there agree, including at the endpoints by uniqueness
of one-sided derivatives. Take speedDomain={r | cHat'(r)≠0}, an open neighborhood of [0,1].
Set A(τ,r)=(Σ_i V(0,τ,cHat(r))_i cHat'(r)_i)/(Σ_i cHat'(r)_i^2). The denominator is positive
on speedDomain, so A is jointly smooth there for every real τ. This coordinate sum
does not require an inner product on the supremum-norm Plane. Extending c is necessary:
pointwise `ContDiffAt ∞` alone does not give one smooth neighborhood of the original c.

3. At an interior point choose a coordinate of c with nonzero derivative. Its C1 local
inverse chart is smooth at all interior points by the smooth-inverse theorem. The closed
embedded arc is homeomorphic to [0,1]. Composing its inverse with the complete source
connection gives a continuous injective map ℝ→(0,1) onto (0,1). Endpoint limits force it
to be increasing. Locally its derivative exists by the inverse coordinate chart; thus
the derivative is nonnegative. If it vanished, the source velocity would vanish, and
local ODE uniqueness for the smooth field would make the orbit constant, contradicting
injectivity. Hence it is positive. Differentiating the parametrized orbit identifies
V(c(r)) with A(τ,r)c'(r). At the endpoints `vertex_jet` gives V=0, hence A=0 too.

4. Differentiate this identity from inside [0,1]. Smoothness of A and finite-order
neighborhood regularity of c identify these derivatives with the ordinary derivatives.
Since the endpoint speeds vanish, the terms A c'' disappear. Consequently c'(0),c'(1)
are eigenvectors with eigenvalues A_r(τ,0),A_r(τ,1). Interior positivity makes these
nonnegative and nonpositive respectively. Hyperbolicity and nonzero tangents exclude
zero. The saddle conclusion supplies the opposite-sign eigenvectors. Normalize by
the existing norm, reversing the incoming tangent; no derivative of that norm is used.
`vertex_jet` transfers all eigenpair identities to every q at the same τ. Differentiating
the jointly smooth A in r and evaluating at the endpoints proves smoothness of the rates.

5. At each allowed τ apply `regularArcOrbit` after transport to pair coordinates.
It only needs a C2 neighborhood of c, which DOES follow by taking the union of the
finite-order neighborhoods supplied by `ContDiffAt ℝ 2` along [0,1]. The speed is C1
on speedDomain. Its increasing scalar coordinate θ covers (0,1); translate time by
the unique preimage of r₀ to center the orbit. Nonzero speed and tangent prove regularity;
closed-edge injectivity excludes either endpoint at finite time.

6. At the outgoing end differentiability gives c(r)-c(0)=r(c'(0)+o(1)). Along positive
r tending to zero, normalization cancels r and continuity of z↦‖z‖⁻¹z at c'(0) gives
the outgoing ray. At the incoming end use c(r)-c(1)=(1-r)(-c'(1)+o(1)) instead. Compose
with θ's endpoint limits and retain the exact image and endpoint limits from step 5.
All choices are per fixed τ; no joint infinite-time orbit selector is asserted.

No bound uniform as T tends to infinity is claimed. No eigenvalue or full Jacobian
is assumed constant as τ varies. The extension changes no source edge on [0,1]. -/
theorem sourceEdgeSaddleData {s : ℕ} (d : HostSourceFamily.Data s) (T : ℝ) (hT : 0 < T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ratioRadius d ∧ Nonempty (Data d T δ) := by
  classical
  let C : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hsmooth (e : Edge s) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      ContDiffAt ℝ ∞ (edgePoint d e) r :=
    C.contDiff.contDiffAt.comp r (d.labeling.geometry.edge_smooth e r hr)
  have hderiv (e : Edge s) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv (edgePoint d e) r = C (deriv (d.labeling.geometry.edge e) r) :=
    (C.hasFDerivAt.comp_hasDerivAt r
      ((d.labeling.geometry.edge_smooth e r hr).differentiableAt (by simp)).hasDerivAt).deriv
  have hregular (e : Edge s) (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      deriv (edgePoint d e) r ≠ 0 := by
    rw [hderiv e r hr]
    intro h
    exact d.labeling.geometry.edge_regular e r hr
      (C.injective (h.trans (map_zero C).symm))
  have hinjective (e : Edge s) : InjOn (edgePoint d e) (Icc 0 1) := by
    intro r hr t ht h
    exact d.labeling.geometry.edge_injective e hr ht (C.injective h)
  choose O A hO hOc hA hA0 hA1 hpos htan hsm0 hsm1 hspec using
    fun e : Edge s ↦ sourceEdgeSpeedJet d T hT e
  refine ⟨ratioRadius d, half_pos (d.ratio_pos (last s)), le_rfl, ⟨{
    field_smooth := parameterField_contDiff d T
    edge_start := ?_
    edge_finish := ?_
    endpoints_distinct := ?_
    edge_injective := hinjective
    edge_smooth := hsmooth
    edge_regular := hregular
    speedDomain := O
    speedDomain_open := hO
    speedDomain_contains := hOc
    speed := A
    speed_smooth := hA
    speed_zero := hA0
    speed_one := hA1
    speed_pos := hpos
    tangent_identity := htan
    vertex_zero := ?_
    vertex_linearization := ?_
    outgoing_unit := ?_
    incoming_unit := ?_
    outgoing_rate_smooth := hsm0
    incoming_rate_smooth := hsm1
    outgoing_rate_pos := fun e τ hτ ↦ (hspec e 0 τ hτ).1
    incoming_rate_neg := fun e τ hτ ↦ (hspec e 0 τ hτ).2.1
    outgoing_eigenvector := ?_
    incoming_eigenvector := ?_
    outgoing_opposite := fun e q τ hτ ↦ (hspec e q τ hτ).2.2.2.2.1
    incoming_opposite := fun e q τ hτ ↦ (hspec e q τ hτ).2.2.2.2.2
    orbit_exists := ?_ }⟩⟩
  · intro e
    change C (d.labeling.geometry.edge e 0) = C (d.labeling.geometry.vertex e)
    rw [d.labeling.geometry.edge_start]
  · intro e
    change C (d.labeling.geometry.edge e 1) =
      C (d.labeling.geometry.vertex (ChebyshevGeometry.next e))
    rw [d.labeling.geometry.edge_finish]
  · intro e h
    have := hinjective e (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
      (show (1 : ℝ) ∈ Icc 0 1 by norm_num) h
    norm_num at this
  · intro q τ _ k
    exact (vertex_jet d T τ q k).1
  · intro q τ _ k
    exact (vertex_jet d T τ q k).2.trans (vertex_jet d T τ 0 k).2.symm
  · intro e
    exact norm_smul_inv_norm (𝕜 := ℝ) (hregular e 0 (by norm_num))
  · intro e
    simpa [incomingRay] using
      norm_smul_inv_norm (𝕜 := ℝ) (neg_ne_zero.mpr (hregular e 1 (by norm_num)))
  · intro e q τ hτ
    unfold outgoingRay
    rw [map_smul, (hspec e q τ hτ).2.2.1, smul_comm]
  · intro e q τ hτ
    unfold incomingRay
    rw [map_smul, map_neg, (hspec e q τ hτ).2.2.2.1, ← smul_neg, smul_comm]
  · intro e τ hτ r₀ hr₀
    have ha : ContDiffOn ℝ 1 (A e τ) (O e) :=
      ((hA e).comp (contDiffOn_const.prodMk contDiffOn_id)
        (fun r hr ↦ ⟨mem_univ τ, hr⟩)).of_le (by simp)
    exact regularArcNormalizedOrbit (edgePoint d e) (A e τ) (parameterField d T (0, τ))
      (O e) (hO e) (hOc e) (hsmooth e) (hinjective e) (hregular e) ha
      (hA0 e τ hτ) (hA1 e τ hτ) (hpos e τ hτ) (htan e τ hτ) r₀ hr₀

end Hilbert16.SourceEdgeSaddleData
