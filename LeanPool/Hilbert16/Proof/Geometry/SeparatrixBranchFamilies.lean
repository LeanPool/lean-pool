/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixChoiceCompatibility
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchExistence
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionDecoupling
public import LeanPool.Hilbert16.Proof.Analysis.PositiveTimeChange
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Paper.RegularSectionTransport

/-!
# Smooth anchored families of the actual separatrix branches

Source: §2.3, lines 232–249, of `Hilbert16_PowerLowerBound_Proof.tex`.
This isolates the geometric existence and uniqueness step of G06A. The record is a
predicate on actual trajectories and actual gap choices; it contains no normal
variational equation, endpoint variation estimate, or Melnikov formula.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- The geometric and smoothness conclusions needed before differentiating a connection.
Source: G06A proof steps 2–5 and 10, expanding §2.3, lines 239–249. The given
families solve the divided field, while the hit predicates use the physical field.
Joint smoothness is local at each finite time, including a short extension across
zero. Compatibility compares actual selected hits with continuous selectors. -/
structure SeparatrixBranchFamily {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane) : Prop where
  unstable_unique : ∀ q ∈ C.parameters, ∀ s : ℝ,
    SeparatrixGap.IsUnstableHit C.outgoing q s ↔ s = C.unstableCoordinate q
  stable_unique : ∀ q ∈ C.parameters, ∀ s : ℝ,
    SeparatrixGap.IsStableHit C.incoming q s ↔ s = C.stableCoordinate q
  unstable_smooth : ContDiffOn ℝ ∞ C.unstableCoordinate C.parameters
  stable_smooth : ContDiffOn ℝ ∞ C.stableCoordinate C.parameters
  unstable_orbit : ∀ q ∈ C.parameters,
    IsIntegralCurveOn (etaU q) (fun _ ↦ D.dividedField T q) (Iic 0) ∧
    etaU q 0 = C.crossSection.parametrization (C.unstableCoordinate q) ∧
    (∀ t ≤ 0, etaU q t ∈ D.domain) ∧
    Tendsto (etaU q) atBot (𝓝 D.pointMinus)
  stable_orbit : ∀ q ∈ C.parameters,
    IsIntegralCurveOn (etaS q) (fun _ ↦ D.dividedField T q) (Ici 0) ∧
    etaS q 0 = C.crossSection.parametrization (C.stableCoordinate q) ∧
    (∀ t, 0 ≤ t → etaS q t ∈ D.domain) ∧
    Tendsto (etaS q) atTop (𝓝 D.pointPlus)
  unstable_reference : ∀ t ≤ 0, etaU 0 t = D.gamma t
  stable_reference : ∀ t, 0 ≤ t → etaS 0 t = D.gamma t
  unstable_joint : ∀ q ∈ C.parameters, ∀ t ≤ 0,
    ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaU p.1 p.2) (q, t)
  stable_joint : ∀ q ∈ C.parameters, ∀ t, 0 ≤ t →
    ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaS p.1 p.2) (q, t)
  compatible : ∀ C' : GapChoices D T,
    ContinuousAt C'.unstableCoordinate 0 → ContinuousAt C'.stableCoordinate 0 →
    (∀ᶠ q in 𝓝 (0 : I → ℝ),
      SeparatrixGap.IsUnstableHit C'.outgoing q (C'.unstableCoordinate q) ∧
      SeparatrixGap.IsStableHit C'.incoming q (C'.stableCoordinate q)) →
    C'.unstableCoordinate =ᶠ[𝓝 0] C.unstableCoordinate ∧
    C'.stableCoordinate =ᶠ[𝓝 0] C.stableCoordinate ∧ C'.gap =ᶠ[𝓝 0] C.gap

/-- Construct smooth actual half-orbit families through the physical section hits.
Source: §2.3, lines 232–249; G06A proof steps 1–5 and 10.

Proof: On the open domain, `h = 1 + T Z ≥ 1`. Division therefore produces a
jointly smooth family. The zero value and first derivative of every perturbation
at each saddle imply that division preserves the unperturbed first jet. Apply
`connectionDecoupling` with preserving subspace `{0}`, using the supplied complete
reference orbit and its distinct endpoints. Its shortened section and local routes
give smooth hit coordinates. The reference arc tangents identify its constant
eigenrays: the outgoing ray is the normalized derivative at zero and the incoming
ray is the negative normalized derivative at one.

Use the local invariant-manifold characterization of the saddle charts to identify
every confined tail on the chosen ray. On a punctured branch the scalar velocity
is nonzero, so integrating reciprocal velocity identifies any two tails after a
time shift. Finite-time ODE uniqueness continues that equality to the section.
The no-other-hit clause rules out two distinct hitting times, and the section's
left inverse then identifies the coordinates. Thus the unique-hit selectors agree
with the constructed smooth coordinates.

Enclose the tails and finite passages in compact subsets of the field domain.
For fixed T, h has a finite upper bound and a positive lower bound there.
`positiveTimeChange` transfers each divided orbit to the physical field with
clock `t(s) = integral_0^s 1/h(eta(u)) du`, preserving rays, limits, and spatial
hits. Choose physical time windows around the transformed reference durations;
finite-time continuity keeps nearby durations in these windows. Converse time
change identifies all hits. The resulting routes, reference hits and unchanged
signed section parametrization give `GapChoices D T`.

Anchor the divided half-orbits at these hits. ODE uniqueness identifies their
zero-parameter restrictions with gamma. On every finite orbit segment,
`smoothODEDependence` gives local joint smoothness from the smooth initial section
point. Uniqueness glues these local representatives on the open solution domain,
including a short extension across time zero. Extend arbitrarily outside that
domain; no assertion concerns the opposite infinite half-line.

Finally any other compatible choices have zero reference selectors: if the hit is
unique use its reference certificate, and otherwise use the explicit zero fallback.
Continuity puts their nearby hits in the intersection of the two section intervals.
The labeled-tail and no-other-hit uniqueness argument above identifies the hits
even with different corridors and travel windows. Subtraction gives the gap germ.
All parameter shrinkings are for this fixed finite T, including T=0. -/
theorem separatrixBranchFamilies {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (C : GapChoices D T) (etaU etaS : (I → ℝ) → ℝ → Plane),
      SeparatrixBranchFamily D T C etaU etaS := by
  obtain ⟨C, etaU, etaS, hhu, hhs, hsu, hss, hou, hos, hru, hrs, hju, hjs⟩ :=
    separatrixBranchExistence D T hT
  have hu : ∀ q ∈ C.parameters, ∀ s : ℝ,
      SeparatrixGap.IsUnstableHit C.outgoing q s ↔ s = C.unstableCoordinate q := by
    intro q hq s
    constructor
    · intro hh
      exact (C.unstableCoordinate_eq_of_hit hq hh).symm
    · rintro rfl
      exact hhu q hq
  have hs : ∀ q ∈ C.parameters, ∀ s : ℝ,
      SeparatrixGap.IsStableHit C.incoming q s ↔ s = C.stableCoordinate q := by
    intro q hq s
    constructor
    · intro hh
      exact (C.stableCoordinate_eq_of_hit hq hh).symm
    · rintro rfl
      exact hhs q hq
  refine ⟨C, etaU, etaS, ⟨hu, hs, hsu, hss, hou, hos, hru, hrs, hju, hjs, ?_⟩⟩
  intro C' hu' hs' hhit'
  have hnh := C.parameters_open.mem_nhds C.zero_mem
  apply C.coordinate_germs_eq C' (hsu.continuousOn.continuousAt hnh)
    (hss.continuousOn.continuousAt hnh) hu' hs' _ hhit'
  filter_upwards [hnh] with q hq
  exact ⟨(hu q hq _).mpr rfl, (hs q hq _).mpr rfl⟩

end Hilbert16.Melnikov
