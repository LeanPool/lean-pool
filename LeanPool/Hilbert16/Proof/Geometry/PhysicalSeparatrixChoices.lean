/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.MelnikovSeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.BranchRouteTimeChange
public import LeanPool.Hilbert16.Proof.Geometry.ConnectionEndpointRays
public import LeanPool.Hilbert16.Proof.Geometry.DividedConnectionField

/-! # Physical routes through the divided-field section hits

Source: §2.3, lines 232–249 of `literature/source/Hilbert16_PowerLowerBound_Proof.tex`;
PROOF_ROUTE Section 2, items 3–4. This is the remaining geometric time-change
obligation of G06A_SeparatrixBranchRealization. It asserts no smooth half-orbit family.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Realize the divided local section hits as physical hits on any prescribed smaller
open parameter neighborhood of zero. Source: §2.3, lines 232–249; the positive change
of speed used at line 243 and PROOF_ROUTE Section 2, items 3–4.

Proof: The compact embedded reference arc has a continuous inverse. Its parameters
along gamma tend to 0 and 1 at the two infinite ends. The one-sided derivative-as-slope
limits, normalized at the nonzero endpoint derivatives, identify the supplied reference
ray limits with the outgoing tangent and the negative incoming tangent.

Apply the parameter saddle charts to each endpoint, selecting the rays prescribed by
L. Choose smaller closed saddle balls inside D.domain and away from a shortened
section. On the selected chart axis the scalar equation has one sign, and its
exponential estimate confines the small-parameter tails to these fixed balls.
Finite-time smooth transport continues them to the section. Enclose these finite
passages in compact regular corridors; take the union with any needed original
corridor pieces. Transversality and compact separation from the rest of the reference
orbit preserve the single crossing after shortening the section and shrinking
parameters. Smoothness and the zero values of both L coordinates keep them in the
shortened section. Compare each continued divided branch with L's hit witness by
saddleHalfOrbitComparison in the common domain W × D.domain. The identical endpoint
and ray give equality up to a time shift; absence of other hits on the common section
patch forces equality at the section. Thus the continued coordinates are exactly
L.unstableCoordinate and L.stableCoordinate, even if their new corridors or windows
differ from L's. Intersect every parameter neighborhood with the given U.

For fixed T, the positive factor h=1+TZ is at least one and bounded above on the common
compact union of the closed tail balls and regular corridors. Anchor divided witnesses
at their section points and apply positiveTimeChange with clock integral_0^s 1/h.
The increasing inverse preserves spatial images, endpoint limits, rays, and absence
of other hits. Choose windows around the transformed positive reference travel times;
finite-time continuity keeps the nearby travel times in these windows. The shortened
balls and enlarged corridors are now physical BranchRoutes. At an equilibrium the
product derivative has no derivative-of-h term because the divided vector field
vanishes. Thus multiply both eigenvalues by the positive endpoint value of h, keeping
the normalized eigenrays and opposite signs. The resulting routes and zero-parameter
hits assemble GapChoices. Every continued physical hit has exactly its divided
coordinate, giving the conclusion. All shrinkings are finite and allow T=0 and an
empty finite parameter index. No uniformity as T tends to infinity is asserted. -/
theorem physicalSeparatrixChoices {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (hT : 0 ≤ T)
    (W : Set (I → ℝ)) (L : SeparatrixGap.LocalData W (D.dividedField T))
    (hlocal : L.domain ⊆ (univ ×ˢ D.domain) ∧
      L.crossSection.radius ≤ D.crossSection.radius ∧
      L.crossSection.parametrization = D.crossSection.parametrization ∧
      L.crossSection.coordinate = D.crossSection.coordinate ∧
      (∀ q ∈ W, L.outgoing.equilibrium q = D.pointMinus ∧
        L.incoming.equilibrium q = D.pointPlus) ∧
      (∀ q ∈ W,
        L.outgoing.ray q = L.outgoing.ray 0 ∧ L.incoming.ray q = L.incoming.ray 0) ∧
      Tendsto (fun t ↦ ‖D.gamma t - D.pointMinus‖⁻¹ • (D.gamma t - D.pointMinus))
        atBot (𝓝 (L.outgoing.ray 0)) ∧
      Tendsto (fun t ↦ ‖D.gamma t - D.pointPlus‖⁻¹ • (D.gamma t - D.pointPlus))
        atTop (𝓝 (L.incoming.ray 0)) ∧
      (∃ Tminus Tplus : ℝ,
        Tminus ∈ Ioo L.outgoing.timeMin L.outgoing.timeMax ∧
        Tplus ∈ Ioo L.incoming.timeMin L.incoming.timeMax ∧
        (∀ t ≤ -Tminus, D.gamma t ∈ Metric.ball D.pointMinus L.outgoing.radius) ∧
        (∀ t, Tplus ≤ t → D.gamma t ∈ Metric.ball D.pointPlus L.incoming.radius) ∧
        (∀ t ∈ Icc (-Tminus) 0, D.gamma t ∈ L.outgoing.corridor) ∧
        (∀ t ∈ Icc 0 Tplus, D.gamma t ∈ L.incoming.corridor)) ∧
      (∀ t : ℝ, D.gamma t ∈ L.crossSection.image → t = 0) ∧
      ContDiffOn ℝ ∞ L.unstableCoordinate W ∧
      ContDiffOn ℝ ∞ L.stableCoordinate W ∧
      (∀ q ∈ W, ∀ s : ℝ, SeparatrixGap.IsUnstableHit L.outgoing q s →
        s = L.unstableCoordinate q) ∧
      (∀ q ∈ W, ∀ s : ℝ, SeparatrixGap.IsStableHit L.incoming q s →
        s = L.stableCoordinate q))
    (U : Set (I → ℝ)) (hU : IsOpen U) (hUzero : (0 : I → ℝ) ∈ U) (hUW : U ⊆ W) :
    ∃ C : GapChoices D T, C.parameters ⊆ U ∧
      (∀ q ∈ C.parameters,
        SeparatrixGap.IsUnstableHit C.outgoing q (L.unstableCoordinate q)) ∧
      (∀ q ∈ C.parameters,
        SeparatrixGap.IsStableHit C.incoming q (L.stableCoordinate q)) := by
  have hdom := hlocal.1
  have hrad := hlocal.2.1
  have hparam := hlocal.2.2.1
  have hcoord := hlocal.2.2.2.1
  have heq := hlocal.2.2.2.2.1
  have hray := hlocal.2.2.2.2.2.1
  have hlimU := hlocal.2.2.2.2.2.2.1
  have hlimS := hlocal.2.2.2.2.2.2.2.1
  have hrayU : L.outgoing.ray 0 = ‖deriv D.curve 0‖⁻¹ • deriv D.curve 0 :=
    tendsto_nhds_unique hlimU (by
      simpa only [pointMinus, ite_true] using
        D.gamma_endpoint_ray (Or.inl rfl) D.gamma_atBot)
  have hrayS : L.incoming.ray 0 = -(‖deriv D.curve 1‖⁻¹ • deriv D.curve 1) :=
    tendsto_nhds_unique hlimS (by
      simpa only [pointPlus, one_ne_zero, ite_false] using
        D.gamma_endpoint_ray (Or.inr rfl) D.gamma_atTop)
  have hh : ContDiffOn ℝ ∞ (D.timeFactor T) D.domain :=
    contDiffOn_const.add (contDiffOn_const.mul D.Z_smooth)
  have hf (q : I → ℝ) (z : Plane) (hz : z ∈ D.domain) :
      D.field T q z = D.timeFactor T z • D.dividedField T q z := by
    simp only [dividedField, smul_smul,
      mul_inv_cancel₀ (D.timeFactor_pos T hT hz).ne', one_smul]
  have jet (B : SeparatrixGap.BranchRoute W (D.dividedField T) L.domain L.crossSection)
      (q : I → ℝ) (hq : q ∈ U) :
      fderiv ℝ (D.field T q) (B.equilibrium q) =
        D.timeFactor T (B.equilibrium q) •
          fderiv ℝ (D.dividedField T q) (B.equilibrium q) := by
    have hz : B.equilibrium q ∈ D.domain :=
      (hdom (B.ball_in_domain q (hUW hq) _ (Metric.mem_ball_self B.radius_pos))).2
    have hnhds := D.domain_open.mem_nhds hz
    have hd := (hh.contDiffAt hnhds).differentiableAt (by simp)
    have hv : DifferentiableAt ℝ (D.dividedField T q) (B.equilibrium q) :=
      (((D.dividedField_joint_smooth T hT univ).comp
        (contDiff_const.prodMk contDiff_id).contDiffOn
        (fun z hz ↦ ⟨mem_univ q, hz⟩)).contDiffAt hnhds).differentiableAt (by simp)
    have hprod := hd.hasFDerivAt.smul hv.hasFDerivAt
    have hident : D.field T q =ᶠ[𝓝 (B.equilibrium q)]
        (fun z ↦ D.timeFactor T z • D.dividedField T q z) :=
      Filter.eventually_of_mem hnhds (fun z hz ↦ hf q z hz)
    simpa only [B.equilibrium_zero q (hUW hq), ContinuousLinearMap.smulRight_zero,
      add_zero] using (hprod.congr_of_eventuallyEq hident).fderiv
  obtain ⟨Bu, heu, hru, hrateu, hhitU, _⟩ :=
    SeparatrixGap.branchRoutePositiveTimeChange L.outgoing U hUW D.domain hdom
      (D.timeFactor T) hh.continuousOn (fun z hz ↦ D.timeFactor_one_le T hT hz)
      (fun q _ z hz ↦ hf q z hz) (jet L.outgoing)
  obtain ⟨Bs, hes, hrs, hrates, _, hhitS⟩ :=
    SeparatrixGap.branchRoutePositiveTimeChange L.incoming U hUW D.domain hdom
      (D.timeFactor T) hh.continuousOn (fun z hz ↦ D.timeFactor_one_le T hT hz)
      (fun q _ z hz ↦ hf q z hz) (jet L.incoming)
  let C : GapChoices D T := {
    time_nonneg := hT
    parameters := U
    parameters_open := hU
    zero_mem := hUzero
    crossSection := L.crossSection
    section_radius_le := hrad
    section_parametrization := hparam
    section_coordinate := hcoord
    outgoing := Bu
    incoming := Bs
    outgoing_equilibrium := fun q hq ↦ by rw [heu]; exact (heq q (hUW hq)).1
    incoming_equilibrium := fun q hq ↦ by rw [hes]; exact (heq q (hUW hq)).2
    outgoing_ray := fun q hq ↦ by rw [hru, (hray q (hUW hq)).1, hrayU]
    incoming_ray := fun q hq ↦ by rw [hrs, (hray q (hUW hq)).2, hrayS]
    outgoing_rate_pos := fun q hq ↦ by
      rw [hrateu]
      apply mul_pos _ (L.outgoing_rate_pos q (hUW hq))
      exact D.timeFactor_pos T hT
        (hdom (L.outgoing.ball_in_domain q (hUW hq) _
          (Metric.mem_ball_self L.outgoing.radius_pos))).2
    incoming_rate_neg := fun q hq ↦ by
      rw [hrates]
      apply mul_neg_of_pos_of_neg _ (L.incoming_rate_neg q (hUW hq))
      exact D.timeFactor_pos T hT
        (hdom (L.incoming.ball_in_domain q (hUW hq) _
          (Metric.mem_ball_self L.incoming.radius_pos))).2
    reference_unstable_hit := hhitU 0 hUzero 0 (by
      simpa only [L.unstable_zero] using L.unstable_hit 0 (hUW hUzero))
    reference_stable_hit := hhitS 0 hUzero 0 (by
      simpa only [L.stable_zero] using L.stable_hit 0 (hUW hUzero)) }
  exact ⟨C, Subset.rfl,
    fun q hq ↦ hhitU q hq _ (L.unstable_hit q (hUW hq)),
    fun q hq ↦ hhitS q hq _ (L.stable_hit q (hUW hq))⟩

end Hilbert16.Melnikov
