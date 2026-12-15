/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassage
public import LeanPool.Hilbert16.Proof.Geometry.VaryingRateSeedPassages
public import LeanPool.Hilbert16.Proof.Geometry.SaddleUnstableEigenray

/-! # Connection Branch Seed Passages -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Construct the local saddle tails and finite regular passages separately for the
connection on an isolated section. The clocks on both pieces are centered at the
prospective hit, with reversed physical time on the stable side. No concatenated
half-orbit is part of this conclusion.

Source: §2.3 lines 232–250 of literature/source/Hilbert16_PowerLowerBound_Proof.tex
and PROOF_ROUTE Section 2 items 3–4. Agent expansion of the source's implicit
continuation construction. DAG node: G05_ConnectionBranchSeedPassages.

Proof: identify the finite-dimensional parameter space with Fin m → ℝ and Plane
with ℝ×ℝ by continuous linear equivalences. Opposite-sign saddle eigenvalues have
independent eigenvectors, giving a diagonalizing frame. Apply G09A at the two fixed
equilibria. Its confinement characterization puts sufficiently long reference tails
on the appropriate axes. The chart derivative at zero gives the signed unit tangent
and hence the reference normalized-ray limits. Fixed physical linearizations permit
constant physical rates and rays, even while the nonlinear branch moves.

Choose small endpoint balls in the original field domain. Since the regular point
γ(0) differs from either equilibrium, shrink the central section to a compact patch
avoiding these balls, retaining a smaller open subinterval for the output section.
Uniform chart continuity permits nonzero axis seeds small enough that their whole
asymptotic half-orbits stay in these balls. G09A's exponential estimates ensure this
confinement and convergence. Scalar uniqueness ensures that a nonzero axis seed never
reaches zero in finite time. Differentiability of the physical charts gives the
normalized-ray limit for each parameter. Select reference seeds at times -Tminus and
Tplus. Take transverse seed sections through them. G09A's implicit-section clause
continues the seed points smoothly in the parameter, on the same labeled half-axis.

The finite reference arcs are compact and regular. Choose compact neighborhoods of
them within the original field domain and away from field zeros; continuity keeps
these corridors admissible on a common parameter neighborhood. G09E applied to V
and -V gives the finite passages, smooth hit functions, and flight times in positive
open windows. Reference uniqueness identifies the hits with γ(0). Its conditional
no-earlier-hit clause applies because the closed central patch is contained in the
original section and hnoCross excludes its intersection with the reference arcs
before their endpoint. Shrink parameters so the continued hits lie in the smaller
open output section. Retain the original parametrization and coordinate functions.

For each parameter, let T be the flight time, let ζ be the G09A half-orbit with
ζ(0) equal to the moving seed, and let η be the G09E passage starting at that seed.
Set tail(t)=ζ(t+T) for t≤-T and passage(t)=η(t+T) for -T≤t≤0. On the stable side
both curves solve -V, using the stable G09A trajectory with reversed time. Translation
and the chain rule prove the two IsIntegralCurveOn clauses. Both pieces equal the
seed at -T; the passage ends at the continued section hit at zero. Translation
preserves the two tail limits. The chosen balls and corridors give confinement and
the G09E avoidance property gives the finite passage's avoidance of the output
section. The same choices retain the stated reference tail and corridor witnesses.

Intersect all parameter neighborhoods. Package equilibria, constant signed unit rays,
constant rates, positive balls, compact regular corridors and flight windows into
the two BranchRoute records. Package the separate curves into BranchSeedPassage.
This leaves no infinite-time smoothness obligation hidden in finite-time transport:
the former is supplied by G09A. No global completeness or coordinate extension past
the original domain is used; parameter dimension zero is allowed.
-/
theorem connectionBranchSeedPassages
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (V : Q → Plane → Plane)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (a b : Plane) (hab : a ≠ b)
    (hends : ∀ q ∈ U, (q, a) ∈ Ω ∧ (q, b) ∈ Ω)
    (hequilibria : ∀ q ∈ U, V q a = 0 ∧ V q b = 0)
    (hlinearization : ∀ q ∈ U,
      fderiv ℝ (V q) a = fderiv ℝ (V 0) a ∧
      fderiv ℝ (V q) b = fderiv ℝ (V 0) b)
    (hsaddles : ∀ p ∈ ({a, b} : Set Plane), ∃ mu lam : ℝ,
      mu < 0 ∧ 0 < lam ∧
      Module.End.HasEigenvalue (fderiv ℝ (V 0) p).toLinearMap mu ∧
      Module.End.HasEigenvalue (fderiv ℝ (V 0) p).toLinearMap lam)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ ↦ V 0))
    (hγdomain : ∀ t : ℝ, (0, γ t) ∈ Ω)
    (hγregular : ∀ t : ℝ, V 0 (γ t) ≠ 0)
    (hbackward : Tendsto γ atBot (𝓝 a)) (hforward : Tendsto γ atTop (𝓝 b))
    (S : SignedSection) (hcenter : S.parametrization 0 = γ 0)
    (hsection : ∀ q ∈ U, ∀ s ∈ Ioo (-S.radius) S.radius,
      (q, S.parametrization s) ∈ Ω)
    (htransverse : ∀ q ∈ U, ∀ s ∈ Ioo (-S.radius) S.radius,
      (deriv S.parametrization s) 0 * V q (S.parametrization s) 1 -
        (deriv S.parametrization s) 1 * V q (S.parametrization s) 0 ≠ 0)
    (hnoCross : ∀ t : ℝ, γ t ∈ S.image → t = 0) :
    ∃ (W : Set Q) (R : SignedSection) (outgoing incoming : BranchRoute W V Ω R)
      (u v : Q → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧
      R.radius ≤ S.radius ∧ R.parametrization = S.parametrization ∧
      R.coordinate = S.coordinate ∧
      (∀ q ∈ W, 0 < outgoing.rate q) ∧ (∀ q ∈ W, incoming.rate q < 0) ∧
      (∀ q ∈ W, outgoing.equilibrium q = a ∧ incoming.equilibrium q = b) ∧
      (∀ q ∈ W, outgoing.ray q = outgoing.ray 0 ∧ incoming.ray q = incoming.ray 0) ∧
      Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 (outgoing.ray 0)) ∧
      Tendsto (fun t ↦ ‖γ t - b‖⁻¹ • (γ t - b)) atTop (𝓝 (incoming.ray 0)) ∧
      (∃ Tminus Tplus : ℝ,
        Tminus ∈ Ioo outgoing.timeMin outgoing.timeMax ∧
        Tplus ∈ Ioo incoming.timeMin incoming.timeMax ∧
        (∀ t ≤ -Tminus, γ t ∈ Metric.ball a outgoing.radius) ∧
        (∀ t, Tplus ≤ t → γ t ∈ Metric.ball b incoming.radius) ∧
        (∀ t ∈ Icc (-Tminus) 0, γ t ∈ outgoing.corridor) ∧
        (∀ t ∈ Icc 0 Tplus, γ t ∈ incoming.corridor)) ∧
      ContDiffOn ℝ ∞ u W ∧ ContDiffOn ℝ ∞ v W ∧
      u 0 = γ 0 ∧ v 0 = γ 0 ∧
      (∀ q ∈ W, ∃ s : ℝ, Nonempty (BranchSeedPassage outgoing q s 1) ∧ u q = R.parametrization s) ∧
      (∀ q ∈ W, ∃ s : ℝ, Nonempty (BranchSeedPassage incoming q s (-1)) ∧ v q =
        R.parametrization s) := by
  let D : Set Plane := {z | (0, z) ∈ Ω}
  have hD : IsOpen D := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hV0 : ContDiffOn ℝ ∞ (V 0) D :=
    hV.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ hz)
  obtain ⟨muA, lamA, hmuA, hlamA, heMuA, heLamA⟩ := hsaddles a (by simp)
  obtain ⟨muB, lamB, hmuB, hlamB, heMuB, heLamB⟩ := hsaddles b (by simp)
  obtain ⟨ra, hra, heRa, hbackRay⟩ := saddleUnstableEigenray hD hV0 a
    (hends 0 hzero).1 (hequilibria 0 hzero).1 muA lamA hmuA hlamA heMuA heLamA
    γ hγ hγregular hbackward
  have negEigen (r : ℝ)
      (hr : Module.End.HasEigenvalue (fderiv ℝ (V 0) b).toLinearMap r) :
      Module.End.HasEigenvalue (fderiv ℝ (fun z ↦ -V 0 z) b).toLinearMap (-r) := by
    obtain ⟨w, hw⟩ := hr.exists_hasEigenvector
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := w)
    refine ⟨Module.End.mem_eigenspace_iff.mpr ?_, hw.2⟩
    change fderiv ℝ (fun z ↦ -V 0 z) b w = (-r) • w
    rw [fderiv_fun_neg, neg_apply]
    have hew : fderiv ℝ (V 0) b w = r • w := hw.apply_eq_smul
    rw [hew, neg_smul]
  have hreverse : IsIntegralCurve (fun t ↦ γ (-t)) (fun _ z ↦ -V 0 z) := by
    intro t
    simpa only [Function.comp_def, neg_one_smul] using
      (hγ (-t)).scomp t (hasDerivAt_id t).neg
  obtain ⟨rb, hrb, heRbNeg, hforwardRayNeg⟩ := saddleUnstableEigenray hD hV0.neg b
    (hends 0 hzero).2 (by rw [(hequilibria 0 hzero).2, neg_zero])
    (-lamB) (-muB) (neg_neg_of_pos hlamB) (neg_pos.mpr hmuB)
    (negEigen lamB heLamB) (negEigen muB heMuB) (fun t ↦ γ (-t)) hreverse
    (fun t ↦ neg_ne_zero.mpr (hγregular (-t))) (hforward.comp tendsto_neg_atBot_atTop)
  have heRb : fderiv ℝ (V 0) b rb = muB • rb := by
    rw [fderiv_fun_neg, neg_apply, neg_smul] at heRbNeg
    exact neg_injective heRbNeg
  have hforwardRay : Tendsto (fun t ↦ ‖γ t - b‖⁻¹ • (γ t - b)) atTop (𝓝 rb) := by
    simpa only [Function.comp_def, neg_neg] using
      hforwardRayNeg.comp tendsto_neg_atTop_atBot
  obtain ⟨wa, hwa⟩ := heMuA.exists_hasEigenvector
  obtain ⟨wb, hwb⟩ := heLamB.exists_hasEigenvector
  have hewa : fderiv ℝ (V 0) a wa = muA • wa := hwa.apply_eq_smul
  have hewb : fderiv ℝ (V 0) b wb = lamB • wb := hwb.apply_eq_smul
  obtain ⟨W, R, outgoing, incoming, u, v, hW, hzW, hWU, hrR, hpR, _, hcR,
      hendsR, hrays, hrates, href, hu, hv, hu0, hv0, huPieces, hvPieces⟩ :=
    varyingRateSeedPassages U hU hzero Ω hΩ V hV a b hab hends hequilibria
      ra rb ⟨hra, hrb⟩ (fun _ ↦ lamA) (fun _ ↦ muB)
      continuousOn_const continuousOn_const (fun _ _ ↦ ⟨hlamA, hmuB⟩)
      (by
        intro q hq
        rw [(hlinearization q hq).1, (hlinearization q hq).2]
        exact ⟨heRa, heRb⟩)
      (by
        intro q hq
        refine ⟨⟨muA, wa, mul_neg_of_pos_of_neg hlamA hmuA, hwa.2, ?_⟩,
          ⟨lamB, wb, mul_neg_of_neg_of_pos hmuB hlamB, hwb.2, ?_⟩⟩
        · rw [(hlinearization q hq).1]
          exact hewa
        · rw [(hlinearization q hq).2]
          exact hewb)
      γ hγ hγdomain hγregular hbackward hforward hbackRay hforwardRay
      S hcenter hsection htransverse hnoCross
  refine ⟨W, R, outgoing, incoming, u, v, hW, hzW, hWU, hrR, hpR, hcR,
    ?_, ?_, hendsR, ?_, ?_, ?_, href, hu, hv, hu0, hv0, huPieces, hvPieces⟩
  · intro q hq
    rw [(hrates q hq).1]
    exact hlamA
  · intro q hq
    rw [(hrates q hq).2]
    exact hmuB
  · intro q hq
    exact ⟨(hrays q hq).1.trans (hrays 0 hzW).1.symm,
      (hrays q hq).2.trans (hrays 0 hzW).2.symm⟩
  · rwa [(hrays 0 hzW).1]
  · rwa [(hrays 0 hzW).2]

end Hilbert16.SeparatrixGap
