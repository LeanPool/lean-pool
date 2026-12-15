/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import LeanPool.Hilbert16.Target
public import Mathlib.Analysis.ODE.Basic

/-!
# Geometric separatrix gaps on signed transverse sections

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 239–250,
and §2.4, lines 269–274; the explicit geometric interpretation is specified in DAG node
`G05D_SeparatrixGap` and `coord/PROOF_ROUTE.md`, Section 2, items 3–4.

The data certify actual unstable and stable trajectories, their labeled asymptotic rays,
and finite transport through fixed regular corridors. Their signed section coordinates
define the gap by subtraction. No existence, parameter differentiability, Melnikov
identity, or rank assertion is built into the definition of the gap.
-/

@[expose] public section

noncomputable section

open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap

open Hilbert16Target (Plane)

/-- A smooth signed section with a smooth inverse coordinate extended to an open
neighborhood of its image. The left-inverse identity makes the parametrization an
embedding of the open interval. No orientation of this coordinate is prescribed.
Source: G05D and the transverse sections used in §2.3, lines 239–250. -/
structure SignedSection where
  /-- Positive coordinate radius of the local chart or passage. -/
  radius : ℝ
  radius_pos : 0 < radius
  /-- Parameterization of the physical section or arc. -/
  parametrization : ℝ → Plane
  parametrization_smooth : ContDiffOn ℝ ∞ parametrization (Ioo (-radius) radius)
  /-- Domain on which the scalar coordinate is valid. -/
  coordinateDomain : Set Plane
  coordinateDomain_open : IsOpen coordinateDomain
  /-- Scalar coordinate of a physical point on the section. -/
  coordinate : Plane → ℝ
  coordinate_smooth : ContDiffOn ℝ ∞ coordinate coordinateDomain
  image_in_domain : ∀ s ∈ Ioo (-radius) radius, parametrization s ∈ coordinateDomain
  left_inverse : ∀ s ∈ Ioo (-radius) radius, coordinate (parametrization s) = s
  regular : ∀ s ∈ Ioo (-radius) radius, deriv parametrization s ≠ 0

/-- The image of the chosen open section interval, not the image of an arbitrary
extension of its parametrization. Source: the local crossing convention of G05D. -/
def SignedSection.image (S : SignedSection) : Set Plane :=
  S.parametrization '' Ioo (-S.radius) S.radius

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

/-- One labeled saddle half-branch and its fixed finite transport choices. The unit
eigenvector `ray` selects one of the two halves; its continuous parameter dependence
prevents arbitrary exchanges of those halves. The second eigenvalue has the opposite
sign, so the equilibrium is a hyperbolic saddle in the existing two-dimensional `Plane`.
The sign of `rate` is specified by the unstable/stable role in `LocalData`.

The local ball is disjoint from the central section. The compact corridor is regular
for all allowed parameters, and its travel-time window has strictly positive endpoints.
All these are choices to be constructed by G09A/G09E, not a theorem asserting their
existence. Source: the branch/corridor specification in G05D, expanding §2.3. -/
structure BranchRoute (U : Set Q) (V : Q → Plane → Plane)
    (Ω : Set (Q × Plane)) (S : SignedSection) where
  /-- Saddle equilibrium as a function of the parameter. -/
  equilibrium : Q → Plane
  equilibrium_smooth : ContDiffOn ℝ ∞ equilibrium U
  equilibrium_zero : ∀ q ∈ U, V q (equilibrium q) = 0
  /-- Positive coordinate radius of the local chart or passage. -/
  radius : ℝ
  radius_pos : 0 < radius
  ball_in_domain : ∀ q ∈ U, ∀ z ∈ Metric.ball (equilibrium q) radius, (q, z) ∈ Ω
  ball_avoids_section : ∀ q ∈ U, Disjoint (Metric.ball (equilibrium q) radius) S.image
  /-- Oriented unit eigenvector for the incident branch. -/
  ray : Q → Plane
  ray_continuous : ContinuousOn ray U
  ray_unit : ∀ q ∈ U, ‖ray q‖ = 1
  /-- Eigenvalue associated with the branch ray at the equilibrium. -/
  rate : Q → ℝ
  rate_continuous : ContinuousOn rate U
  eigenvector : ∀ q ∈ U, fderiv ℝ (V q) (equilibrium q) (ray q) = rate q • ray q
  opposite_eigenvalue : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
    rate q * r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (V q) (equilibrium q) w = r • w
  /-- Set containing the interior of the tracked trajectory segment. -/
  corridor : Set Plane
  corridor_compact : IsCompact corridor
  corridor_in_domain : ∀ q ∈ U, ∀ z ∈ corridor, (q, z) ∈ Ω
  corridor_regular : ∀ q ∈ U, ∀ z ∈ corridor, V q z ≠ 0
  /-- Lower travel-time bound for the branch route. -/
  timeMin : ℝ
  /-- Upper travel-time bound for the branch route. -/
  timeMax : ℝ
  timeMin_pos : 0 < timeMin
  timeMin_lt_max : timeMin < timeMax

/-- An actual unstable hit at signed coordinate `s`. Time zero is the central hit;
the orbit solves the original field on the entire backward half-line, tends to the
chosen saddle along its labeled unit ray, and stays in its local ball until time `-T`.
It then follows the fixed regular corridor for a travel time in the chosen window.
The no-earlier-hit clause excludes a later return masquerading as the local crossing.
Source: G05D definition notes and the splitting in §2.3, lines 239–250. -/
def IsUnstableHit {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)}
    {S : SignedSection} (B : BranchRoute U V Ω S) (q : Q) (s : ℝ) : Prop :=
  s ∈ Ioo (-S.radius) S.radius ∧ ∃ (T : ℝ) (γ : ℝ → Plane),
    T ∈ Ioo B.timeMin B.timeMax ∧
    IsIntegralCurveOn γ (fun _ ↦ V q) (Iic 0) ∧
    γ 0 = S.parametrization s ∧
    Tendsto γ atBot (𝓝 (B.equilibrium q)) ∧
    Tendsto (fun t ↦ ‖γ t - B.equilibrium q‖⁻¹ • (γ t - B.equilibrium q))
      atBot (𝓝 (B.ray q)) ∧
    (∀ t ≤ -T, γ t ∈ Metric.ball (B.equilibrium q) B.radius ∧
      γ t ≠ B.equilibrium q) ∧
    (∀ t ∈ Icc (-T) 0, γ t ∈ B.corridor) ∧
    (∀ t < 0, γ t ∉ S.image)

/-- The forward-time stable counterpart of `IsUnstableHit`. The physical ODE is
unchanged: the trajectory runs from the section at zero to the stable saddle at
positive infinity. The finite initial segment lies in the selected corridor, and
there is no further section crossing along this half-orbit.
Source: G05D definition notes and §2.3, lines 239–250. -/
def IsStableHit {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)}
    {S : SignedSection} (B : BranchRoute U V Ω S) (q : Q) (s : ℝ) : Prop :=
  s ∈ Ioo (-S.radius) S.radius ∧ ∃ (T : ℝ) (γ : ℝ → Plane),
    T ∈ Ioo B.timeMin B.timeMax ∧
    IsIntegralCurveOn γ (fun _ ↦ V q) (Ici 0) ∧
    γ 0 = S.parametrization s ∧
    Tendsto γ atTop (𝓝 (B.equilibrium q)) ∧
    Tendsto (fun t ↦ ‖γ t - B.equilibrium q‖⁻¹ • (γ t - B.equilibrium q))
      atTop (𝓝 (B.ray q)) ∧
    (∀ t, T ≤ t → γ t ∈ Metric.ball (B.equilibrium q) B.radius ∧
      γ t ≠ B.equilibrium q) ∧
    (∀ t ∈ Icc 0 T, γ t ∈ B.corridor) ∧
    (∀ t > 0, γ t ∉ S.image)

/-- Certified local geometric gap data for one smooth field family on a neighborhood
of parameter zero. At zero the two actual branches meet at the section origin.
Transversality is a nonzero determinant, allowing either sign of section orientation.
The coordinate maps have actual ODE witnesses at every allowed parameter; their
smoothness is a subsequent theorem, not assumed here. Distinct endpoints are not
required, so the definition also accommodates homoclinic connections.
Source: G05D and §2.3, lines 239–250; section offsets at §2.4, lines 269–274. -/
structure LocalData (U : Set Q) (V : Q → Plane → Plane) where
  parameters_open : IsOpen U
  zero_mem : (0 : Q) ∈ U
  /-- State or product domain used by the local construction. -/
  domain : Set (Q × Plane)
  domain_open : IsOpen domain
  field_smooth : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) domain
  /-- Physical cross-section transverse to the reference flow. -/
  crossSection : SignedSection
  section_in_domain : ∀ q ∈ U, ∀ s ∈ Ioo (-crossSection.radius) crossSection.radius,
    (q, crossSection.parametrization s) ∈ domain
  transverse : ∀ q ∈ U, ∀ s ∈ Ioo (-crossSection.radius) crossSection.radius,
    (deriv crossSection.parametrization s) 0 * V q (crossSection.parametrization s) 1 -
      (deriv crossSection.parametrization s) 1 * V q (crossSection.parametrization s) 0 ≠ 0
  /-- Data for the section or branch where the trajectory exits. -/
  outgoing : BranchRoute U V domain crossSection
  /-- Data for the section or branch where the trajectory enters. -/
  incoming : BranchRoute U V domain crossSection
  outgoing_rate_pos : ∀ q ∈ U, 0 < outgoing.rate q
  incoming_rate_neg : ∀ q ∈ U, incoming.rate q < 0
  /-- Coordinate of the unstable branch hit on the section. -/
  unstableCoordinate : Q → ℝ
  /-- Coordinate of the stable branch hit on the section. -/
  stableCoordinate : Q → ℝ
  unstable_hit : ∀ q ∈ U, IsUnstableHit outgoing q (unstableCoordinate q)
  stable_hit : ∀ q ∈ U, IsStableHit incoming q (stableCoordinate q)
  unstable_zero : unstableCoordinate 0 = 0
  stable_zero : stableCoordinate 0 = 0

/-- The actual outgoing unstable intersection with the section. Its physical ODE
witness is `LocalData.unstable_hit`. Source: G05D, unstable intersection `u(q)`. -/
def LocalData.unstableIntersection {U : Set Q} {V : Q → Plane → Plane}
    (D : LocalData U V) (q : Q) : Plane :=
  D.crossSection.parametrization (D.unstableCoordinate q)

/-- The actual incoming stable intersection with the section. Its physical ODE
witness is `LocalData.stable_hit`. Source: G05D, stable intersection `v(q)`. -/
def LocalData.stableIntersection {U : Set Q} {V : Q → Plane → Plane}
    (D : LocalData U V) (q : Q) : Plane :=
  D.crossSection.parametrization (D.stableCoordinate q)

/-- The unstable-minus-stable signed separatrix displacement on `U`. Outside `U`
the supplied total coordinate functions merely extend this local datum; no geometric
claim is made there. On `U`, the section's left inverse identifies this difference
with `κ(u(q)) - κ(v(q))`. Source: §2.3, lines 239–250, and §2.4, lines 269–274. -/
def LocalData.gap {U : Set Q} {V : Q → Plane → Plane}
    (D : LocalData U V) (q : Q) : ℝ :=
  D.unstableCoordinate q - D.stableCoordinate q

/-- The componentwise geometric splitting vector for finitely many sections of the
same field family on the same parameter neighborhood. The empty index set is allowed.
Source: the connection gap vector in §2.3, Lemma `lem:melnikov`, lines 239–250. -/
def vectorGap {E : Type*} {U : Set Q} {V : Q → Plane → Plane}
    (D : E → LocalData U V) (q : Q) : E → ℝ :=
  fun e ↦ (D e).gap q

end Hilbert16.SeparatrixGap
