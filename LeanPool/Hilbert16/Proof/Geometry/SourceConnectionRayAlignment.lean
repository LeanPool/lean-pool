/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionData
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Separation.Hausdorff
public import LeanPool.Hilbert16.Proof.Analysis.RegularArcEndpointTangent

/-!
# Endpoint ray alignment for two parametrizations of a source connection

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.3, lines 217–250;
`coord/PROOF_ROUTE.md`, Section 2, item 3. DAG node: `G08_SourceConnectionRayAlignment`.

This geometric bridge identifies the endpoint directions of arbitrary reference connection
data with those of the fixed source edge. It uses the common open image and the ordered
endpoint identities. Normalization uses the existing norm on `Hilbert16Target.Plane`.
-/

@[expose] public section

noncomputable section

namespace Hilbert16.HostSectionGaps

open Set HostSourceFamily

/-- Two regular parametrizations of the same source edge, with matching labeled endpoints,
have equal normalized endpoint derivatives.

Source: §2.3, lines 217–250; this expands the identification of the incident half-branches
implicit in the source Melnikov argument. DAG: `G08_SourceConnectionRayAlignment`.

Proof: write `c = edgePoint d e` and `g = D.curve`. The source geometry gives smoothness,
injectivity on `[0,1]`, nonzero endpoint derivatives and the two labeled endpoint values
for `c`; transport these properties through `(ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm`.
The corresponding properties of `g` follow from `ConnectionData`, using its open arc
domain to obtain differentiability at the endpoints. In particular both curves are
continuous on `[0,1]` and each has distinct endpoint values.

For either curve, its closed image is the closure of its open image: compactness makes
the closed image closed, and continuity together with density of `(0,1)` in `[0,1]`
puts every point of the closed image in that closure. Thus `harc` identifies the closed
images as well. Restricting the two curves to `[0,1]`, the compact-to-Hausdorff closed
embedding theorem makes each a homeomorphism onto this common image. Composing with
the inverse for `g` gives a homeomorphism `phi` of `[0,1]` with `c(r) = g(phi(r))`.
The endpoint hypotheses and injectivity imply `phi(0) = 0` and `phi(1) = 1`.
Bijectivity then maps the interior into itself. Hence `phi(r)` tends to 0 through
positive interior parameters as `r` tends to 0 from the right, and tends to 1 through
interior parameters less than 1 as `r` tends to 1 from the left.

At 0, the derivative-as-slope limit for either curve `f` says that
`r⁻¹ • (f(r) - f(0))` tends to `deriv f 0`. The latter is nonzero, so continuity
of `v ↦ ‖v‖⁻¹ • v` at this vector gives the normalized slope limit. Since `r > 0`,
normalizing the slope equals normalizing the displacement. Apply this first to `g`,
compose with `phi`, and use the curve identity and the common initial endpoint.
It is the same displacement as for `c`. Uniqueness of limits along the nontrivial
right neighborhood gives the first equality.

At 1, use the positive denominator `1-r`. The vector
`(1-r)⁻¹ • (f(r) - f(1))` tends to `-deriv f 1`, so its normalized displacement
tends to `-(‖deriv f 1‖⁻¹ • deriv f 1)`. Compose with `phi` as above and use
uniqueness along the left neighborhood. Negation is injective, giving the second
equality. No endpoint differentiability of `phi` is required.

The first equality identifies the outgoing unit rays. Applying negation to the second
identifies the incoming unit rays, in the convention of `ConnectionData.GapChoices`.
Any unit ray that is a positive multiple `a • v` of a nonzero tangent has
`a = ‖v‖⁻¹`, by taking norms, so the conclusion also applies to the ray convention
in `HostSectionGaps.Data`. No perturbed-hit data or continuity is an input.
-/
theorem source_connection_ray_alignment {s : ℕ} (d : HostSourceFamily.Data s)
    (e : Edge s) (D : Melnikov.ConnectionData (Edge s))
    (harc : D.openArc = edgePoint d e '' Ioo (0 : ℝ) 1)
    (hminus : D.pointMinus = vertexPoint d e)
    (hplus : D.pointPlus = vertexPoint d (ChebyshevGeometry.next e)) :
    (‖deriv D.curve 0‖⁻¹ • deriv D.curve 0 =
      ‖deriv (edgePoint d e) 0‖⁻¹ • deriv (edgePoint d e) 0) ∧
    (‖deriv D.curve 1‖⁻¹ • deriv D.curve 1 =
      ‖deriv (edgePoint d e) 1‖⁻¹ • deriv (edgePoint d e) 1) := by
  let C := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm
  have hc (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (edgePoint d e) (C (deriv (d.labeling.geometry.edge e) r)) r :=
    C.hasFDerivAt.comp_hasDerivAt r
      ((d.labeling.geometry.edge_smooth e r hr).differentiableAt (by simp)).hasDerivAt
  have hcr (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) : deriv (edgePoint d e) r ≠ 0 := by
    rw [(hc r hr).deriv]
    exact C.map_ne_zero_iff.mpr (d.labeling.geometry.edge_regular e r hr)
  have hd (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      HasDerivAt D.curve (deriv D.curve r) r :=
    ((D.curve_smooth.contDiffAt (D.arcDomain_open.mem_nhds
      (D.interval_subset_arcDomain hr))).differentiableAt (by simp)).hasDerivAt
  have hDc : ContinuousOn D.curve (Icc (0 : ℝ) 1) :=
    fun r hr ↦ (hd r hr).continuousAt.continuousWithinAt
  have himage : edgePoint d e '' Ioo (0 : ℝ) 1 ⊆ D.curve '' Ioo (0 : ℝ) 1 :=
    harc.symm.subset
  have h0 : edgePoint d e 0 = D.curve 0 := by
    simpa only [Melnikov.ConnectionData.pointMinus, edgePoint, vertexPoint,
      d.labeling.geometry.edge_start] using hminus.symm
  have h1 : edgePoint d e 1 = D.curve 1 := by
    simpa only [Melnikov.ConnectionData.pointPlus, edgePoint, vertexPoint,
      d.labeling.geometry.edge_finish] using hplus.symm
  constructor
  · exact (regular_arc_endpoint_tangent (Or.inl rfl) hDc D.curve_injective himage h0
      ((hc 0 (by norm_num)).differentiableAt.hasDerivAt) (hd 0 (by norm_num))
      (hcr 0 (by norm_num)) (D.curve_regular 0 (by norm_num))).symm
  · exact (regular_arc_endpoint_tangent (Or.inr rfl) hDc D.curve_injective himage h1
      ((hc 1 (by norm_num)).differentiableAt.hasDerivAt) (hd 1 (by norm_num))
      (hcr 1 (by norm_num)) (D.curve_regular 1 (by norm_num))).symm

end Hilbert16.HostSectionGaps
