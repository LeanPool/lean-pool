/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedPassage
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts
public import LeanPool.Hilbert16.Proof.Analysis.TransverseSeparatrixSections
public import LeanPool.Hilbert16.Proof.Analysis.SmoothODEDependence
public import LeanPool.Hilbert16.Proof.Analysis.LocalPassage
public import LeanPool.Hilbert16.Proof.Geometry.SignedSaddleLocalSeeds
public import LeanPool.Hilbert16.Proof.Geometry.MovingSeedSectionPassage
public import LeanPool.Hilbert16.Proof.Geometry.BranchSeedTimeTranslation
public import LeanPool.Hilbert16.Proof.Geometry.SignedSectionRestriction

/-!
# One signed saddle branch transported to an isolated section

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.2 lines 205–213,
§2.3 lines 232–250, §2.4 lines 265–280; PROOF_ROUTE Section 2 items 3–4.
DAG node: G11D_SignedSaddleSeedPassage.
This is the one-endpoint analytic obligation. The sign changes the trajectory clock,
while the BranchRoute still records the eigenvalues of the original physical field.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Continue one selected saddle half-branch and its finite passage, with either
physical time direction and a continuously varying selected eigenvalue.

Source: §2.2 lines 205–213, §2.3 lines 232–250, §2.4 lines 265–280 of
literature/source/Hilbert16_PowerLowerBound_Proof.tex; PROOF_ROUTE Section 2 items 3–4.
This is an agent expansion of the source's omitted parameter construction.

Proof: Work with the signed field X(q,z)=ε • V(q,z), so its selected eigenvalue
ε*rate(q) is positive. Identify the finite-dimensional parameter space with Fin m → ℝ
and Plane with ℝ×ℝ by continuous linear equivalences. The unit selected eigenvector
and an opposite-sign eigenvector are independent; they form a diagonalizing frame at
zero. Apply parameter_saddle_charts at the fixed equilibrium a to obtain smooth charts
on a common parameter neighborhood. Restrict to a parameter ball with compact closure
inside U and the chart parameter domain. In dimension two the positive eigenspace is
simple, so its chart rate is ε*rate. Orient the physical unstable axis at zero toward
ray. The normalized tangent varies continuously in the two-point set {ray,-ray}; a
connected parameter ball fixes its sign. Differentiability at the equilibrium now
identifies the normalized displacement limit on the positive half-axis with ray.

The regular center γ(0) is different from a. Choose a small positive ball about a
uniformly inside the Ω slices, disjoint from a short CLOSED section patch about zero.
Uniform continuity of the charts on a compact parameter ball puts sufficiently short
axis segments inside this physical ball. The chart scalar growth lower bound gives
backward contraction and global negative-time existence for all such unstable seeds.
Uniqueness prevents a nonzero seed from reaching the equilibrium in finite time.
The reference limit puts a sufficiently long reference tail in the smaller chart
image. Its confinement characterization puts this tail on the unstable axis, and its
normalized-ray limit selects the positive half. Choose a large T>0 so γ(-T) is a
nonzero seed strictly inside the uniform axis segment. Take a small fixed transverse
seed section through it. TransverseSeparatrixSections, or the corresponding final
clause of parameter_saddle_charts, yields a smooth nearby seed on that same half-axis.
The scalar solutions give its confined backward tail, equilibrium and ray limits.

Apply localPassage to X, the reference finite arc t↦γ(t-T), the seed section, and S.
Regularity and compactness thicken this arc into a compact corridor in Ω, regular for
all nearby parameters. Transversality for X follows from ε=±1. The finite-time ODE
and implicit crossing give a smooth hit endpoint u, and a smooth positive flight time
near T in fixed positive bounds. Compose the passage with the smooth moving seed
coordinate. The reference endpoint is γ(0) by uniqueness. Choose the closed central
patch strictly inside S's original interval; the assumed negative-time avoidance
excludes every reference hit to that whole patch before the endpoint. Apply the
entire-closed-patch avoidance conclusion of localPassage, then choose a smaller open
output interval and shrink parameters to keep the endpoint in it. This supplies
avoidance beyond just the local implicit crossing chart. Restrict all choices to one
open neighborhood W of zero. Keep the reference tail and finite-arc confinement
certificates, and retain the fixed T in the chosen open flight-time window.

For actual flight time θ, write ζ for the seed's backward half-orbit and η for its
finite passage, both solving X and both starting at the same seed. Put tail(t)=ζ(t+θ)
for t≤-θ and passage(t)=η(t+θ) on [-θ,0]. The derivative chain rule gives the signed
ODE fields; both pieces equal the seed at -θ. Translation preserves the limits and
confinement, and first-hit avoidance gives the finite-passage avoidance field.
No concatenation or smooth dependence of entire infinite-time paths is claimed.

Let R=S.shorten at the chosen radius, preserving all coordinate functions and the
coordinate domain. Package the original field V, equilibrium a, selected ray and
rate (without changing their signs) into B. The hypotheses give their smoothness,
continuity, eigenvector and opposite-eigenvalue clauses. Ball and corridor data and
the positive time window give all remaining route fields. The translated pieces give
BranchSeedPassage B q s ε at each smooth physical endpoint. This construction works
for either ε, either section orientation, and parameter dimension zero; it makes no
assumption about a second endpoint or a connection for nonzero parameters.
-/
theorem signedSaddleSeedPassage
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    (U : Set Q) (hU : IsOpen U) (hzero : (0 : Q) ∈ U)
    (Ω : Set (Q × Plane)) (hΩ : IsOpen Ω)
    (V : Q → Plane → Plane)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (a : Plane) (hend : ∀ q ∈ U, (q, a) ∈ Ω)
    (hequilibrium : ∀ q ∈ U, V q a = 0)
    (ray : Plane) (hunit : ‖ray‖ = 1)
    (rate : Q → ℝ) (hrate : ContinuousOn rate U)
    (hpositive : ∀ q ∈ U, 0 < ε * rate q)
    (heigenvector : ∀ q ∈ U, fderiv ℝ (V q) a ray = rate q • ray)
    (hopposite : ∀ q ∈ U, ∃ (r : ℝ) (w : Plane),
      rate q * r < 0 ∧ w ≠ 0 ∧ fderiv ℝ (V q) a w = r • w)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ z ↦ ε • V 0 z))
    (hγdomain : ∀ t : ℝ, (0, γ t) ∈ Ω)
    (hγregular : ∀ t : ℝ, V 0 (γ t) ≠ 0)
    (hlimit : Tendsto γ atBot (𝓝 a))
    (hray : Tendsto (fun t ↦ ‖γ t - a‖⁻¹ • (γ t - a)) atBot (𝓝 ray))
    (S : SignedSection) (hcenter : S.parametrization 0 = γ 0)
    (hsection : ∀ q ∈ U, ∀ s ∈ Ioo (-S.radius) S.radius,
      (q, S.parametrization s) ∈ Ω)
    (htransverse : ∀ q ∈ U, ∀ s ∈ Ioo (-S.radius) S.radius,
      (deriv S.parametrization s) 0 * V q (S.parametrization s) 1 -
        (deriv S.parametrization s) 1 * V q (S.parametrization s) 0 ≠ 0)
    (hnoCross : ∀ t < 0, γ t ∉ S.image) :
    ∃ (W : Set Q) (R : SignedSection) (B : BranchRoute W V Ω R) (u : Q → Plane),
      IsOpen W ∧ (0 : Q) ∈ W ∧ W ⊆ U ∧
      R.radius ≤ S.radius ∧ R.parametrization = S.parametrization ∧
      R.coordinateDomain = S.coordinateDomain ∧ R.coordinate = S.coordinate ∧
      (∀ q ∈ W, B.equilibrium q = a) ∧
      (∀ q ∈ W, B.ray q = ray) ∧
      (∀ q ∈ W, B.rate q = rate q) ∧
      (∃ T : ℝ, T ∈ Ioo B.timeMin B.timeMax ∧
        (∀ t ≤ -T, γ t ∈ Metric.ball a B.radius) ∧
        (∀ t ∈ Icc (-T) 0, γ t ∈ B.corridor)) ∧
      ContDiffOn ℝ ∞ u W ∧ u 0 = γ 0 ∧
      (∀ q ∈ W, ∃ s : ℝ, Nonempty (BranchSeedPassage B q s ε) ∧
        u q = R.parametrization s) := by
  obtain ⟨W₀, r₀, δ, T, b, ζ, hW₀, h0W₀, hW₀U, hr₀, hδ, hδS, hT,
    hballΩ, hdisjoint, hrefTail, hb, hb0, hζ⟩ :=
    signedSaddleLocalSeeds U hU hzero Ω hΩ V hV ε hε a hend hequilibrium
      ray hunit rate hrate hpositive heigenvector hopposite γ hγ hγdomain
      hγregular hlimit hray S hcenter
  have hε0 : ε ≠ 0 := by rcases hε with h | h <;> simp [h]
  let X : Q → Plane → Plane := fun q z ↦ ε • V q z
  have hX : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ X p.1 p.2) Ω :=
    ContDiffOn.const_smul ε hV
  have hXregular (t : ℝ) : X 0 (γ t) ≠ 0 :=
    smul_ne_zero hε0 (hγregular t)
  have htransX : (deriv S.parametrization 0) 0 * X 0 (S.parametrization 0) 1 -
      (deriv S.parametrization 0) 1 * X 0 (S.parametrization 0) 0 ≠ 0 := by
    have ht := htransverse 0 hzero 0 ⟨neg_neg_of_pos S.radius_pos, S.radius_pos⟩
    change _ * (ε * _) - _ * (ε * _) ≠ 0
    convert mul_ne_zero hε0 ht using 1
    ring
  obtain ⟨W, r, lo, hi, C, u, θ, s, η, hW, h0W, hWW₀, hr, hrδ, hlo, hlohi,
    hTwindow, hC, hCΩ, hrefC, hu, hu0, hη⟩ :=
    movingSeedSectionPassage W₀ hW₀ h0W₀ Ω hΩ X hX T hT γ
      (fun t _ ↦ hγ t) (fun t _ ↦ hγdomain t) (fun t _ ↦ hXregular t)
      S hcenter (fun q hq ↦ hsection q (hW₀U hq)) htransX
      (fun t ht ↦ hnoCross t ht.2) b hb hb0 δ hδ hδS
  have hWU : W ⊆ U := hWW₀.trans hW₀U
  have hrS : r ≤ S.radius := hrδ.trans hδS.le
  let R := S.shorten r hr hrS
  have hRimage : R.image ⊆ S.parametrization '' Icc (-δ) δ := by
    rintro z ⟨x, hx, rfl⟩
    exact ⟨x, ⟨(neg_le_neg hrδ).trans hx.1.le, hx.2.le.trans hrδ⟩, rfl⟩
  let B : BranchRoute W V Ω R := {
    equilibrium := fun _ ↦ a
    equilibrium_smooth := contDiffOn_const
    equilibrium_zero := fun q hq ↦ hequilibrium q (hWU hq)
    radius := r₀
    radius_pos := hr₀
    ball_in_domain := fun q hq ↦ hballΩ q (hWW₀ hq)
    ball_avoids_section := fun _ _ ↦ hdisjoint.mono_right hRimage
    ray := fun _ ↦ ray
    ray_continuous := continuousOn_const
    ray_unit := fun _ _ ↦ hunit
    rate := rate
    rate_continuous := hrate.mono hWU
    eigenvector := fun q hq ↦ heigenvector q (hWU hq)
    opposite_eigenvalue := fun q hq ↦ hopposite q (hWU hq)
    corridor := C
    corridor_compact := hC
    corridor_in_domain := fun q hq z hz ↦ (hCΩ q hq z hz).1
    corridor_regular := fun q hq z hz hv ↦
      (hCΩ q hq z hz).2 (by simp [X, hv])
    timeMin := lo
    timeMax := hi
    timeMin_pos := hlo
    timeMin_lt_max := hlohi }
  refine ⟨W, R, B, u, hW, h0W, hWU, hrS, rfl, rfl, rfl,
    (fun _ _ ↦ rfl), (fun _ _ ↦ rfl), (fun _ _ ↦ rfl),
    ⟨T, hTwindow, hrefTail, hrefC⟩, hu, hu0, ?_⟩
  intro q hq
  obtain ⟨hζ0, hζode, hζlimit, hζray, hζball⟩ := hζ q (hWW₀ hq)
  obtain ⟨hs, hθ, hus, hη0, hηhit, hηode, hηC, hηavoid⟩ := hη q hq
  exact ⟨s q, branchSeedPassage_of_seed_time B q (s q) ε (θ q) hs hθ
    (ζ q) (η q) hζode hηode (hζ0.trans hη0.symm) hηhit
    hζlimit hζray hζball hηC hηavoid, hus⟩

end Hilbert16.SeparatrixGap
