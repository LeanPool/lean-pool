/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.SeparatrixBranchFamilies
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import LeanPool.Hilbert16.Proof.Analysis.SmoothMixedVariationsWithin

/-!
# Normal variational equations on finite separatrix segments

Source: §2.3, line 243, of `Hilbert16_PowerLowerBound_Proof.tex`.
The derivatives here are of the actual orbit families, not independently chosen
solutions of a scalar equation. No improper integral is differentiated.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.Melnikov
open Hilbert16Target (Plane)
open ConnectionData

/-- Differentiate the normal equation of the actual divided-field orbits.
Source: §2.3, line 243; G06A proof step 6.

Proof: At each finite time the supplied joint smoothness and open field domain
make `H(q,t) = F(eta q t)` smooth near `(0,t)`. The chain rule and the actual ODE
give, on the relevant half-line,
`partial_t H = K(eta) H + sum_b q_b dF_(eta)(Y_b(eta))/h_T(eta)`.
The division is legitimate because h_T is at least one. Fix the time and
differentiate this identity in q in direction v. At q=0, eta equals gamma and
F(gamma)=0 by its range in the reference arc. Thus the derivative of K contributes
zero. The derivative of the finite sum is exactly the displayed forcing: all
terms containing q_b vanish and the remaining sum has coefficients v_b. This
argument includes the empty parameter type and the zero direction.

On the open half-line Schwarz symmetry of the smooth scalar H exchanges the q
and t derivatives, giving the claimed equation. The first parameter derivative
of H is smooth, hence continuous up to zero. Its time derivative is also
continuous there by joint smoothness. Pass to the one-sided limit of the equation
at time zero; uniqueness of that limit identifies the ordinary derivative of the
smooth extension with the continuous right-hand side. Restrict it to the closed
half-line to obtain the stated HasDerivWithinAt conclusion at zero. The same
restriction handles interior times. This uses only finite time neighborhoods;
no common parameter neighborhood for all infinite times is needed. -/
theorem separatrixNormalEquation {I : Type*} [Fintype I]
    (D : ConnectionData I) (T : ℝ) (C : GapChoices D T)
    (etaU etaS : (I → ℝ) → ℝ → Plane)
    (B : SeparatrixBranchFamily D T C etaU etaS) :
    let zU : (I → ℝ) → ℝ → ℝ := fun v t ↦
      fderiv ℝ (fun q ↦ D.F (etaU q t)) 0 v
    let zS : (I → ℝ) → ℝ → ℝ := fun v t ↦
      fderiv ℝ (fun q ↦ D.F (etaS q t)) 0 v
    let forcing : (I → ℝ) → ℝ → ℝ := fun v t ↦
      fderiv ℝ D.F (D.gamma t) (∑ b, v b • D.Y b (D.gamma t)) /
        D.timeFactor T (D.gamma t)
    ∀ v : I → ℝ,
      ContinuousOn (zU v) (Iic 0) ∧ ContinuousOn (zS v) (Ici 0) ∧
      (∀ t ≤ 0, HasDerivWithinAt (zU v)
        (D.cofactorAlong t * zU v t + forcing v t) (Iic 0) t) ∧
      (∀ t, 0 ≤ t → HasDerivWithinAt (zS v)
        (D.cofactorAlong t * zS v t + forcing v t) (Ici 0) t) := by
  classical
  have hhalf (eta : (I → ℝ) → ℝ → Plane) (S : Set ℝ)
      (hS : UniqueDiffOn ℝ S)
      (horbit : ∀ q ∈ C.parameters,
        IsIntegralCurveOn (eta q) (fun _ ↦ D.dividedField T q) S)
      (hmem : ∀ q ∈ C.parameters, ∀ t ∈ S, eta q t ∈ D.domain)
      (href : ∀ t ∈ S, eta 0 t = D.gamma t)
      (hjoint : ∀ q ∈ C.parameters, ∀ t ∈ S,
        ContDiffAt ℝ ∞ (fun p : (I → ℝ) × ℝ ↦ eta p.1 p.2) (q, t))
      (v : I → ℝ) :
      ∀ t ∈ S, HasDerivAt (fun u ↦ fderiv ℝ (fun q ↦ D.F (eta q u)) 0 v)
        (D.cofactorAlong t * fderiv ℝ (fun q ↦ D.F (eta q t)) 0 v +
          fderiv ℝ D.F (D.gamma t) (∑ b, v b • D.Y b (D.gamma t)) /
            D.timeFactor T (D.gamma t)) t := by
    intro t ht
    let e : (I → ℝ) → Plane := fun q ↦ eta q t
    let A : (I → ℝ) → Plane := fun q ↦ ∑ b, q b • D.Y b (e q)
    let A' : (I → ℝ) →L[ℝ] Plane :=
      ∑ b, (ContinuousLinearMap.proj b).smulRight (D.Y b (e 0))
    let H : (I → ℝ) → ℝ → ℝ := fun q u ↦ D.F (eta q u)
    let G : (I → ℝ) → ℝ := fun q ↦
      D.K (e q) * D.F (e q) +
        (D.timeFactor T (e q))⁻¹ * fderiv ℝ D.F (e q) (A q)
    have he : ContDiffAt ℝ ∞ e 0 :=
      (hjoint 0 C.zero_mem t ht).comp 0 (contDiffAt_id.prodMk contDiffAt_const)
    have hdom := hmem 0 C.zero_mem t ht
    have hF := D.F_smooth.contDiffAt (D.domain_open.mem_nhds hdom)
    have hK := D.K_smooth.contDiffAt (D.domain_open.mem_nhds hdom)
    have hZ := D.Z_smooth.contDiffAt (D.domain_open.mem_nhds hdom)
    have htime (q) (hq : q ∈ C.parameters) : D.timeFactor T (e q) ≠ 0 := by
      have hnonneg := mul_nonneg C.time_nonneg (D.Z_nonneg _ (hmem q hq t ht))
      dsimp [timeFactor]
      linarith
    have hFzero : D.F (e 0) = 0 := by
      obtain ⟨r, hr, heq⟩ : ∃ r ∈ Ioo (0 : ℝ) 1, D.curve r = D.gamma t := by
        have h := mem_range_self t (f := D.gamma)
        rw [D.gamma_range] at h
        exact h
      rw [show e 0 = D.gamma t from href t ht, ← heq]
      exact D.F_zero r ⟨hr.1.le, hr.2.le⟩
    have hA : HasFDerivAt A A' 0 := by
      have hh := HasFDerivAt.fun_sum (u := Finset.univ) (fun b _ ↦
        (hasFDerivAt_apply b (0 : I → ℝ)).smul
          (((D.Y_smooth b).contDiffAt (D.domain_open.mem_nhds hdom)).comp 0 he
            |>.differentiableAt (by simp) |>.hasFDerivAt))
      simpa [A, A'] using hh
    have hDF : DifferentiableAt ℝ (fun q ↦ fderiv ℝ D.F (e q)) 0 :=
      ((hF.fderiv_right (m := 1) (by simp)).comp 0
        (he.of_le (by simp))).differentiableAt (by simp)
    have hi : DifferentiableAt ℝ (fun q ↦ (D.timeFactor T (e q))⁻¹) 0 := by
      exact ((contDiffAt_const.add (contDiffAt_const.mul (hZ.comp 0 he))).inv
        (htime 0 C.zero_mem)).differentiableAt (by simp)
    let L : (I → ℝ) →L[ℝ] ℝ :=
      D.K (e 0) • fderiv ℝ (fun q ↦ D.F (e q)) 0 +
        (D.timeFactor T (e 0))⁻¹ • (fderiv ℝ D.F (e 0)).comp A'
    have hG : HasFDerivAt G L 0 := by
      have hprod := ((hK.comp 0 he).differentiableAt (by simp)).hasFDerivAt.fun_mul
        ((hF.comp 0 he).differentiableAt (by simp)).hasFDerivAt
      have hforce := hi.hasFDerivAt.fun_mul (hDF.hasFDerivAt.clm_apply hA)
      simpa [G, L, hFzero, A, Pi.add_apply, Pi.mul_apply, Function.comp_def]
        using hprod.fun_add hforce
    have hH : ContDiffAt ℝ 2 (fun p : (I → ℝ) × ℝ ↦ H p.1 p.2) (0, t) :=
      (hF.comp (0, t) (hjoint 0 C.zero_mem t ht)).of_le (by simp)
    have hode : ∀ᶠ q in 𝓝 (0 : I → ℝ), HasDerivWithinAt (H q) (G q) S t := by
      filter_upwards [C.parameters_open.mem_nhds C.zero_mem] with q hq
      have hdF := (D.F_smooth.contDiffAt
        (D.domain_open.mem_nhds (hmem q hq t ht))).differentiableAt (by simp)
      have hc := hdF.hasFDerivAt.comp_hasDerivWithinAt t (horbit q hq t ht)
      have heq : fderiv ℝ D.F (e q) (D.dividedField T q (e q)) = G q := by
        dsimp [dividedField, field, G, A]
        rw [map_smul, map_add, map_smul, D.cofactor_identity _ (hmem q hq t ht)]
        simp only [smul_eq_mul]
        field_simp [htime q hq]
        rfl
      exact heq ▸ hc
    have hd := smoothTimeParameterDerivativeWithin H G 0 t S (hS t ht) hH hode L hG
    have hv := hd.clm_apply (hasDerivAt_const t v)
    simpa [L, A', H, e, cofactorAlong, href t ht, div_eq_mul_inv, mul_comm] using hv
  have hU := hhalf etaU (Iic 0) (uniqueDiffOn_Iic 0)
    (fun q hq ↦ (B.unstable_orbit q hq).1)
    (fun q hq ↦ (B.unstable_orbit q hq).2.2.1)
    B.unstable_reference B.unstable_joint
  have hS := hhalf etaS (Ici 0) (uniqueDiffOn_Ici 0)
    (fun q hq ↦ (B.stable_orbit q hq).1)
    (fun q hq ↦ (B.stable_orbit q hq).2.2.1)
    B.stable_reference B.stable_joint
  dsimp only
  intro v
  exact ⟨fun t ht ↦ (hU v t ht).continuousAt.continuousWithinAt,
    fun t ht ↦ (hS v t ht).continuousAt.continuousWithinAt,
    fun t ht ↦ (hU v t ht).hasDerivWithinAt,
    fun t ht ↦ (hS v t ht).hasDerivWithinAt⟩

end Hilbert16.Melnikov
