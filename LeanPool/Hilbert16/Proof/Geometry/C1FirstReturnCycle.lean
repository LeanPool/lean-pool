/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.FloquetOrbitBridge
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Geometry.PolynomialJacobian
public import LeanPool.Hilbert16.Proof.Analysis.SmoothFlightReconstruction
public import LeanPool.Hilbert16.Proof.Geometry.SmoothTransverseHit

/-!
# A cycle from a C¹ family of actual first returns

Source: `literature/source/Hilbert16_PowerLowerBound_Proof.tex`, §2.4, line 280;
`coord/PROOF_ROUTE.md`, Section 2, item 5. Node: `G13_C1FirstReturnCycle`.
This local regularity bridge expands the source's final passage from return fixed points
to cycles. It does not assume joint smoothness of the supplied paths outside their flights.
-/

@[expose] public section

namespace Hilbert16

/-- A hyperbolic fixed point of a C¹ family of genuine first returns is a cycle in the
frozen sense, including isolation and the nonzero physical divergence integral.

Source: §2.4, line 280 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex` and
`coord/PROOF_ROUTE.md`, Section 2, item 5. This is the agent-expanded local regularity
step needed between G11 and G14, node `G13_C1FirstReturnCycle`.

Proof: Fix `a`. Put `i(x)=S.parametrization(center+scale*x)` and let I be the preimage
of the signed section interval under this affine map. It is an open interval; the
positive scale makes the map an affine diffeomorphism. The smooth coordinate of S
composed with `(s-center)/scale` is a continuous left inverse on the section, so i
is a smooth embedding on I. Its determinant with the field is nonzero: the tangent
is multiplied by scale, and reversing the determinant order only changes the sign.
The hypotheses give U subset I and P(U) subset I.

The reference arc at a is a solution on the compact interval [0,tau a], with positive
length and nonzero starting velocity by transversality. Uniqueness against the constant
solution at an equilibrium excludes zeros of the field anywhere on this arc. Polynomial
  smoothness and
G09D supply a smooth local flow on an open neighborhood of this whole compact arc,
including both time endpoints, with smoothly varying initial points i(x). ODE uniqueness
identifies this flow with every supplied arc on the intersection of their flight
intervals. Continuity of tau allows one fixed slightly enlarged time interval around
[0,tau a] to contain all nearby flights. Thus the identification holds on each entire
closed nearby flight, without making any assertion about the supplied extensions.

At the return point i(a), use a local smooth defining function for the embedded section.
Its derivative in the flow direction is nonzero by transversality. To use G09E literally,
identify the frozen plane with the real coordinate pair, use zero parameter dimension,
and center both section coordinates at a; the regular reference arc is unchanged. The smooth
  implicit
function theorem, equivalently the local hitting construction of G09E, supplies a unique
smooth nearby hitting time. Continuity of the supplied tau and P, their endpoint equations,
and ODE uniqueness identify that time with tau(x) and its signed coordinate with P(x).
Consequently P and tau are smooth on a sufficiently small open interval V around a
contained in U. The reconstructed flow is jointly smooth on an open time/input domain
containing all the closed flight strips over V. Its endpoints are i(x), i(P(x)); its
avoidance of the entire section follows by its agreement with the supplied arcs.
No compact separation from the ends of the original open section is needed here:
avoidance is already an assumption for every nearby supplied arc.

Apply G14_FloquetOrbitBridge with I, V, i, P, tau and this reconstructed smooth flow.
The derivative of P at a is unchanged on this neighborhood. It gives a nonconstant
periodic extension, an open isolating neighborhood and the nonzero divergence integral
for the original polynomial field. Agreement on the full closed flight interval makes
its orbit set exactly `path a '' Icc 0 (tau a)`, proving the stated frozen predicate.
No common period, global flow, invariant input interval, or parameter differentiability
of the original path assignment is required. Empty U is vacuous; at any selected a the
strictly positive flight time prevents a collapsed arc.
-/
theorem c1FirstReturnCycle
    (X : Hilbert16Target.PolynomialVectorField) (S : SeparatrixGap.SignedSection)
    (center scale : ℝ) (hscale : 0 < scale)
    (htransverse : ∀ v ∈ Set.Ioo (-S.radius) S.radius,
      deriv S.parametrization v 0 * Hilbert16Target.fieldValue X (S.parametrization v) 1 -
        deriv S.parametrization v 1 * Hilbert16Target.fieldValue X (S.parametrization v) 0 ≠ 0)
    (U : Set ℝ) (hU : IsOpen U) (P τ : ℝ → ℝ)
    (hP : ContDiffOn ℝ 1 P U) (hτ : ContDiffOn ℝ 1 τ U)
    (path : ℝ → ℝ → Hilbert16Target.Plane)
    (hinput : ∀ x ∈ U, center + scale * x ∈ Set.Ioo (-S.radius) S.radius)
    (houtput : ∀ x ∈ U, center + scale * P x ∈ Set.Ioo (-S.radius) S.radius)
    (htime : ∀ x ∈ U, 0 < τ x)
    (hode : ∀ x ∈ U, IsIntegralCurveOn (path x)
      (fun _ ↦ Hilbert16Target.fieldValue X) (Set.Icc 0 (τ x)))
    (hstart : ∀ x ∈ U, path x 0 = S.parametrization (center + scale * x))
    (hend : ∀ x ∈ U, path x (τ x) = S.parametrization (center + scale * P x))
    (havoid : ∀ x ∈ U, ∀ t ∈ Set.Ioo 0 (τ x), path x t ∉ S.image)
    (a : ℝ) (ha : a ∈ U) (hfixed : P a = a) (hhyper : deriv P a ≠ 1) :
    Hilbert16Target.HyperbolicLimitCycle X (path a '' Set.Icc 0 (τ a)) := by
  let I : Set ℝ := (fun x ↦ center + scale * x) ⁻¹' Set.Ioo (-S.radius) S.radius
  let ι : ℝ → Hilbert16Target.Plane := fun x ↦ S.parametrization (center + scale * x)
  have hI : IsOpen I := isOpen_Ioo.preimage (by fun_prop)
  have hIconn : Set.OrdConnected I :=
    (inferInstance : Set.OrdConnected (Set.Ioo (-S.radius) S.radius)).preimage_mono
      (fun x y hxy ↦ by linarith [mul_le_mul_of_nonneg_left hxy hscale.le])
  have hι : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ι I :=
    S.parametrization_smooth.comp (by fun_prop) (fun _ hx ↦ hx)
  have hιembedding : Topology.IsEmbedding (fun x : I ↦ ι x) := by
    let j : I → S.coordinateDomain := fun x ↦
      ⟨ι x, S.image_in_domain _ x.property⟩
    let k : S.coordinateDomain → ℝ := fun z ↦ (S.coordinate z - center) / scale
    have hj : Continuous j := hι.continuousOn.domRestrict.subtype_mk _
    have hk : Continuous k :=
      (S.coordinate_smooth.continuousOn.domRestrict.sub continuous_const).div_const scale
    have hjemb : Topology.IsEmbedding j := by
      apply Topology.IsEmbedding.of_comp hj hk
      have heq : k ∘ j = (fun x : I ↦ (x : ℝ)) := by
        funext x
        dsimp [k, j, ι]
        rw [S.left_inverse _ x.property]
        field_simp
        ring
      rw [heq]
      exact Topology.IsEmbedding.subtypeVal
    exact Topology.IsEmbedding.subtypeVal.comp hjemb
  have htrans : ∀ x ∈ I,
      Hilbert16Target.fieldValue X (ι x) 0 * deriv ι x 1 -
        Hilbert16Target.fieldValue X (ι x) 1 * deriv ι x 0 ≠ 0 := by
    intro x hx
    have hs := (S.parametrization_smooth.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
      (by simp)
    have hd : deriv ι x = scale • deriv S.parametrization (center + scale * x) := by
      simpa [ι, Function.comp_def] using
        (hs.hasDerivAt.scomp x ((hasDerivAt_id x).const_mul scale |>.const_add center)).deriv
    rw [hd]
    have ht := mul_ne_zero (ne_of_gt hscale) (htransverse _ hx)
    intro hz
    apply ht
    dsimp [ι] at hz
    nlinarith [hz]
  have hUI : U ⊆ I := fun x hx ↦ hinput x hx
  obtain ⟨V, η, Ω, hV, hVconn, haV, hVU, hΩ, hstrip, hη, hηode, hagree⟩ :=
    smoothFlightReconstruction (Hilbert16Target.fieldValue X) (polynomialJacobian X).1
      U hU ι (hι.mono hUI) τ hτ.continuousOn htime path hode hstart a ha
  have hstart' : ∀ x ∈ V, η 0 x = ι x := by
    intro x hx
    rw [hagree x hx 0 ⟨le_rfl, (htime x (hVU hx)).le⟩]
    exact hstart x (hVU hx)
  have hend' : ∀ x ∈ V, η (τ x) x = ι (P x) := by
    intro x hx
    rw [hagree x hx (τ x) ⟨(htime x (hVU hx)).le, le_rfl⟩]
    exact hend x (hVU hx)
  have hPI : ∀ x ∈ V, P x ∈ I := fun x hx ↦ houtput x (hVU hx)
  -- The implicit endpoint equation upgrades the given C¹ data directly, without G09E.
  obtain ⟨hPsmooth, hτsmooth⟩ := smoothTransverseHit V I hV hI ι hι P τ
    (hP.continuousOn.mono hVU) (hτ.continuousOn.mono hVU) hPI η Ω hΩ hη
    (fun x hx ↦ hstrip x hx (τ x) ⟨(htime x (hVU hx)).le, le_rfl⟩) hend'
    (fun x ↦ Hilbert16Target.fieldValue X (ι (P x)))
    (fun x hx ↦ by
      simpa only [hend' x hx] using
        hηode (τ x, x) (hstrip x hx (τ x) ⟨(htime x (hVU hx)).le, le_rfl⟩))
    (fun x hx ↦ htrans (P x) (hPI x hx))
  have havoid' : ∀ x ∈ V, ∀ t ∈ Set.Ioo 0 (τ x), η t x ∉ ι '' I := by
    intro x hx t ht hm
    rw [hagree x hx t ⟨ht.1.le, ht.2.le⟩] at hm
    obtain ⟨y, hy, heq⟩ := hm
    exact havoid x (hVU hx) t ht ⟨center + scale * y, hy, heq⟩
  obtain ⟨γ, _, _, _, _, _, _, _, hcycle, _⟩ :=
    (floquetOrbitBridge X I V hI hIconn hV hVconn (hVU.trans hUI) ι hι hιembedding
      htrans P τ hPsmooth hτsmooth hPI (fun x hx ↦ htime x (hVU hx))
      η Ω hΩ hstrip hη hηode hstart' hend' havoid').1 a haV hfixed hhyper
  have himage : (fun t ↦ η t a) '' Set.Icc 0 (τ a) = path a '' Set.Icc 0 (τ a) :=
    Set.image_congr (fun t ht ↦ hagree a haV t ht)
  change Hilbert16Target.HyperbolicLimitCycle X ((fun t ↦ η t a) '' Set.Icc 0 (τ a)) at hcycle
  rwa [himage] at hcycle

end Hilbert16
