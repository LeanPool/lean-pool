/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixGap
public import LeanPool.Hilbert16.Proof.Geometry.SaddleRayTailIntersection
public import LeanPool.Hilbert16.Proof.Geometry.HalfOrbitEndpointComparison
public import Mathlib.Analysis.ODE.Transform

/-!
# Comparing two tails on the same saddle half-branch

Source: source §2.3, lines 232–250; PROOF_ROUTE Section 2 items 3–4.
This isolates the orbit-identification step from the construction of section hits.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Two half-orbits approaching the same saddle along the same unit eigenray are
ordered along a single orbit: one endpoint occurs on the other half-orbit.
The sign `ε = 1` selects backward unstable tails; `ε = -1` selects forward stable tails.

Source: §2.3 lines 232–250, expanding the branch uniqueness implicit in the definition
of the connection displacement; PROOF_ROUTE Section 2 items 3–4. DAG:
G05_SaddleHalfOrbitComparison. This is an agent expansion of the omitted argument.

Proof: Fix q and restrict the jointly smooth field to the open slice of Ω. The two
eigenvalues in BranchRoute have opposite signs, and the unit ray is nonzero. Their
eigenvectors are independent in dimension two and hence give a diagonalizing frame.
Apply G09A with a zero-dimensional parameter space, translating the equilibrium and
identifying Plane with ℝ×ℝ. If ε=-1 apply the construction to -V q; its positive
eigenvalue is -B.rate q. Reparametrizing each curve by t↦ε*t makes both backward
solutions of this field. The equilibrium limits put their sufficiently far backward
tails inside the chart. At every time in these tails, apply the confinement
characterization to the shifted backward solution. Its stable coordinate is zero.
The derivative of the chart at zero is invertible; the normalized limits therefore
put both tails on the same sign of the unstable axis. Neither tail can be the zero
solution: its normalized limit would be zero, contrary to the unit ray.

The scalar speed on either nonzero half-axis has constant sign and is nonzero. Pick
one nonzero coordinate on each tail. The compact interval between them avoids zero,
so the integral of the reciprocal scalar speed is finite. The scalar separation of
variables formula, or scalar ODE uniqueness applied to that time coordinate, aligns
the two curves by a finite shift. Extend this equality to the intersection of their
shifted half-time intervals by local ODE uniqueness. Indeed the equality set there
is closed by continuity and relatively open by local uniqueness; the intersection
is an interval and all compared points belong to the open smooth field domain.
The endpoint of this intersection is one of the two shifted zero times. Equality
at that endpoint says precisely that one curve's endpoint is a point of the other
half-orbit. Translate time back by ε. Only one-sided derivatives at zero are needed:
use interior uniqueness and continuity to include that endpoint.

No first-hit condition, section transversality, fixed parameter linearization, global
completeness, or equality of the two time parametrizations is assumed here.
-/
theorem saddleHalfOrbitComparison
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    {U : Set Q} {V : Q → Plane → Plane} {Ω : Set (Q × Plane)} {S : SignedSection}
    (hΩ : IsOpen Ω)
    (hV : ContDiffOn ℝ ∞ (fun p : Q × Plane ↦ V p.1 p.2) Ω)
    (B : BranchRoute U V Ω S) (q : Q) (hq : q ∈ U)
    (ε : ℝ) (hε : ε = 1 ∨ ε = -1) (hrate : 0 < ε * B.rate q)
    (γ η : ℝ → Plane)
    (hγ : IsIntegralCurveOn γ (fun _ ↦ V q) {t | ε * t ≤ 0})
    (hη : IsIntegralCurveOn η (fun _ ↦ V q) {t | ε * t ≤ 0})
    (hγdomain : ∀ t, ε * t ≤ 0 → (q, γ t) ∈ Ω)
    (hηdomain : ∀ t, ε * t ≤ 0 → (q, η t) ∈ Ω)
    (hγlimit : Tendsto (fun t ↦ γ (ε * t)) atBot (𝓝 (B.equilibrium q)))
    (hηlimit : Tendsto (fun t ↦ η (ε * t)) atBot (𝓝 (B.equilibrium q)))
    (hγray : Tendsto
      (fun t ↦ ‖γ (ε * t) - B.equilibrium q‖⁻¹ • (γ (ε * t) - B.equilibrium q))
      atBot (𝓝 (B.ray q)))
    (hηray : Tendsto
      (fun t ↦ ‖η (ε * t) - B.equilibrium q‖⁻¹ • (η (ε * t) - B.equilibrium q))
      atBot (𝓝 (B.ray q))) :
    (∃ t, ε * t ≤ 0 ∧ γ t = η 0) ∨ (∃ t, ε * t ≤ 0 ∧ η t = γ 0) := by
  let D : Set Plane := {z | (q, z) ∈ Ω}
  have hD : IsOpen D := hΩ.preimage (continuous_const.prodMk continuous_id)
  have hVq : ContDiffOn ℝ ∞ (V q) D :=
    hV.comp (contDiff_const.prodMk contDiff_id).contDiffOn (fun _ hz ↦ hz)
  have he : B.equilibrium q ∈ D :=
    B.ball_in_domain q hq _ (Metric.mem_ball_self B.radius_pos)
  have hd : DifferentiableAt ℝ (V q) (B.equilibrium q) :=
    (hVq.contDiffAt (hD.mem_nhds he)).differentiableAt (by simp)
  have hεsq : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hcancel (t : ℝ) : ε * (ε * t) = t := by rw [← mul_assoc, hεsq, one_mul]
  obtain ⟨r, w, hr, hw, heigen⟩ := B.opposite_eigenvalue q hq
  have hrneg : ε * r < 0 := by
    have hprod : (ε * B.rate q) * (ε * r) < 0 := by
      calc
        (ε * B.rate q) * (ε * r) = (ε * ε) * (B.rate q * r) := by ring
        _ < 0 := by simpa only [hεsq, one_mul] using hr
    nlinarith
  have reparam (δ : ℝ → Plane)
      (hδ : IsIntegralCurveOn δ (fun _ ↦ V q) {t | ε * t ≤ 0}) :
      IsIntegralCurveOn (fun t ↦ δ (ε * t)) (fun _ z ↦ ε • V q z) (Iic 0) := by
    rcases hε with rfl | rfl
    · simpa [IsIntegralCurveOn, Function.comp_def, Set.Iic, Pi.neg_apply] using hδ.comp_mul 1
    · simpa [IsIntegralCurveOn, Function.comp_def, Set.Iic, Pi.neg_apply] using hδ.comp_mul (-1)
  have hγD : ∀ t ≤ 0, γ (ε * t) ∈ D := by
    intro t ht
    exact hγdomain _ (by simpa only [hcancel] using ht)
  have hηD : ∀ t ≤ 0, η (ε * t) ∈ D := by
    intro t ht
    exact hηdomain _ (by simpa only [hcancel] using ht)
  have hRayEigen : fderiv ℝ (fun z ↦ ε • V q z) (B.equilibrium q) (B.ray q) =
      (ε * B.rate q) • B.ray q := by
    rw [fderiv_fun_const_smul hd]
    simp only [smul_apply, B.eigenvector q hq, smul_smul]
  have hOtherEigen : fderiv ℝ (fun z ↦ ε • V q z) (B.equilibrium q) w =
      (ε * r) • w := by
    rw [fderiv_fun_const_smul hd]
    simp only [smul_apply, heigen, smul_smul]
  obtain ⟨a, b, ha, hb, hab⟩ := saddleRayTailIntersection hD (hVq.const_smul ε)
    (B.equilibrium q) he (by simp only [B.equilibrium_zero q hq, smul_zero])
    (B.ray q) w (ε * B.rate q) (ε * r) (B.ray_unit q hq) hw hrate hrneg
    hRayEigen hOtherEigen (fun t ↦ γ (ε * t)) (fun t ↦ η (ε * t))
    (reparam γ hγ) (reparam η hη) hγD hηD hγlimit hηlimit hγray hηray
  have hc := halfOrbitEndpointComparison_of_intersection hD
    ((hVq.const_smul ε).of_le (by simp)) 1 (by norm_num)
    (fun t ↦ γ (ε * t)) (fun t ↦ η (ε * t))
    (by simpa only [one_mul, Set.Iic] using reparam γ hγ)
    (by simpa only [one_mul, Set.Iic] using reparam η hη)
    (by simpa only [one_mul] using hγD) (by simpa only [one_mul] using hηD)
    a b (by simpa only [one_mul] using ha) (by simpa only [one_mul] using hb) hab
  rcases hc with ⟨t, ht, heq⟩ | ⟨t, ht, heq⟩
  · exact Or.inl ⟨ε * t, by simpa only [hcancel, one_mul] using ht,
      by simpa only [mul_zero] using heq⟩
  · exact Or.inr ⟨ε * t, by simpa only [hcancel, one_mul] using ht,
      by simpa only [mul_zero] using heq⟩

end Hilbert16.SeparatrixGap
