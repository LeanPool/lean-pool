/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchRealization
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionLocalData

/-!
# Existence of smooth physical hits and anchored divided half-orbits

Source: §2.3 lines 232–249. This is the remaining geometric construction in
G06A_SeparatrixBranchFamilies. Choice independence is a separate proved result.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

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

All parameter shrinkings are for this fixed finite T, including T=0. This theorem
isolates the remaining construction obligation; independence of auxiliary choices
is proved separately in `GapChoices.coordinate_germs_eq`. -/
theorem separatrixBranchExistence {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T) :
    ∃ (C : GapChoices D T) (etaU etaS : (I → ℝ) → ℝ → Plane),
      (∀ q ∈ C.parameters,
        SeparatrixGap.IsUnstableHit C.outgoing q (C.unstableCoordinate q)) ∧
      (∀ q ∈ C.parameters,
        SeparatrixGap.IsStableHit C.incoming q (C.stableCoordinate q)) ∧
      (ContDiffOn ℝ ∞ C.unstableCoordinate C.parameters) ∧
      (ContDiffOn ℝ ∞ C.stableCoordinate C.parameters) ∧
      (∀ q ∈ C.parameters,
        IsIntegralCurveOn (etaU q) (fun _ ↦ D.dividedField T q) (Iic 0) ∧
        etaU q 0 = C.crossSection.parametrization (C.unstableCoordinate q) ∧
        (∀ t ≤ 0, etaU q t ∈ D.domain) ∧
        Tendsto (etaU q) atBot (𝓝 D.pointMinus)) ∧
      (∀ q ∈ C.parameters,
        IsIntegralCurveOn (etaS q) (fun _ ↦ D.dividedField T q) (Ici 0) ∧
        etaS q 0 = C.crossSection.parametrization (C.stableCoordinate q) ∧
        (∀ t, 0 ≤ t → etaS q t ∈ D.domain) ∧
        Tendsto (etaS q) atTop (𝓝 D.pointPlus)) ∧
      (∀ t ≤ 0, etaU 0 t = D.gamma t) ∧
      (∀ t, 0 ≤ t → etaS 0 t = D.gamma t) ∧
      (∀ q ∈ C.parameters, ∀ t ≤ 0,
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaU p.1 p.2) (q, t)) ∧
      (∀ q ∈ C.parameters, ∀ t, 0 ≤ t →
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ etaS p.1 p.2) (q, t)) := by
  obtain ⟨W, L, hlocal⟩ := dividedConnectionLocalData D T hT
  exact separatrixBranchRealization D T hT W L hlocal

end Hilbert16.Melnikov
