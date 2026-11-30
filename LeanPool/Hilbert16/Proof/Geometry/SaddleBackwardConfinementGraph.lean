/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts

/-!
# Injective projection of the local backward-confined saddle set

This is the coordinate bridge from G09A_ParameterSaddleCharts needed in
G05_SaddleRayTailIntersection. Source: §2.3, lines 232–250 and the corrected
saddle-chart route in PROOF_ROUTE Section 2, items 3–4.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff

namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

/-- Near a planar saddle, any linear projection nonzero on the unstable eigendirection
distinguishes the initial points of all backward trajectories confined to a sufficiently
small neighborhood. Ordinary derivatives are required also at the initial time.

Source: §2.3 lines 232–250; PROOF_ROUTE Section 2 items 3–4. This is an agent expansion
of the local graph consequence of G09A_ParameterSaddleCharts.
DAG: G05_SaddleBackwardConfinementGraph.

Proof: The nonzero eigenvectors `ray,w` for eigenvalues of opposite signs form a
basis of Plane. Let L send real pairs to Plane using this basis, with the negative
eigenvalue in the first coordinate. Apply G09A with zero-dimensional parameter space,
constant zero equilibrium and the conjugated field Y(z)=L⁻¹(V(Lz+e)) on its open domain.
Write H for the resulting chart in real-pair coordinates, centered at zero, and E for
its invertible derivative at zero. The derivative of Y at zero is diag(mu,lam).
The chart conjugacy makes E(0,1) an eigenvector with positive eigenvalue. Comparing
first coordinates forces its first coordinate to vanish, since mu is negative. Its
second coordinate is nonzero by invertibility. Returning to Plane therefore gives
a nonzero multiple of ray. In particular, the derivative at zero of the real map
v ↦ π(L(H(0,v))) is nonzero. The scalar inverse
function theorem gives an interval around zero on which this map is injective.

Intersect the chart square with this interval in the second coordinate, obtaining an
open rectangle. Let U be its image under z ↦ L(H(z))+e; it is open, contains e, and lies
in D. Pull each original-field backward trajectory confined to U back by x ↦ L⁻¹(x-e).
The chain rule gives a Y-trajectory confined to H's original chart image.
G09A's backward-confinement clause forces the first coordinate
of its initial point to vanish. The second coordinate lies in the chosen injectivity
interval. Thus equality of projected displacements forces equality of those second
coordinates, and applying z ↦ L(H(z))+e proves equality of initial points. No convergence to e,
unit normalization, sign of either branch, or global completeness is used here.
-/
theorem saddleBackwardConfinementGraph
    {D : Set Plane} {V : Plane → Plane} (hD : IsOpen D)
    (hV : ContDiffOn ℝ ∞ V D)
    (e : Plane) (he : e ∈ D) (hVe : V e = 0)
    (ray w : Plane) (lam mu : ℝ) (hray : ray ≠ 0) (hw : w ≠ 0)
    (hlam : 0 < lam) (hmu : mu < 0)
    (hrayEigen : fderiv ℝ V e ray = lam • ray)
    (hwEigen : fderiv ℝ V e w = mu • w)
    (π : Plane →L[ℝ] ℝ) (hπ : π ray ≠ 0) :
    ∃ U : Set Plane, IsOpen U ∧ e ∈ U ∧ U ⊆ D ∧
      ∀ γ η : ℝ → Plane,
        (∀ t ≤ 0, γ t ∈ U ∧ HasDerivAt γ (V (γ t)) t) →
        (∀ t ≤ 0, η t ∈ U ∧ HasDerivAt η (V (η t)) t) →
        π (γ 0 - e) = π (η 0 - e) → γ 0 = η 0 := by
  classical
  let rates : Fin 2 → ℝ := ![mu, lam]
  let vectors : Fin 2 → Plane := ![w, ray]
  have hind : LinearIndependent ℝ vectors := by
    apply Module.End.eigenvectors_linearIndependent' (fderiv ℝ V e).toLinearMap rates
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [rates] <;> linarith
    · intro i
      fin_cases i
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hwEigen, hw⟩
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hrayEigen, hray⟩
  let basis := basisOfPiSpaceOfLinearIndependent hind
  let L : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    basis.equivFun.symm.toContinuousLinearEquiv
  have hL (z : ℝ × ℝ) : L z = z.1 • w + z.2 • ray := by
    simp [L, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, basis, vectors]
  let Y : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ L.symm (V (L z + e))
  let Ω : Set ((Fin 0 → ℝ) × (ℝ × ℝ)) := {q | L q.2 + e ∈ D}
  have hΩ : IsOpen Ω := hD.preimage (L.continuous.comp continuous_snd |>.add continuous_const)
  have hY : ContDiffOn ℝ ∞ (fun q : (Fin 0 → ℝ) × (ℝ × ℝ) ↦ Y q.2) Ω :=
    L.symm.contDiff.comp_contDiffOn (hV.comp
      ((L.contDiff.comp contDiff_snd).add contDiff_const).contDiffOn (fun _ hz ↦ hz))
  have hY0 : Y 0 = 0 := by simp [Y, hVe]
  have hdV : HasFDerivAt V (fderiv ℝ V e) e :=
    (hV.contDiffAt (hD.mem_nhds he)).differentiableAt (by simp) |>.hasFDerivAt
  have hdY : HasFDerivAt Y
      (L.symm.toContinuousLinearMap.comp ((fderiv ℝ V e).comp L.toContinuousLinearMap)) 0 := by
    have hd := L.symm.hasFDerivAt.comp 0
      ((show HasFDerivAt V (fderiv ℝ V e) (L 0 + e) by simpa using hdV).comp 0
        (L.hasFDerivAt.add_const e))
    simpa [Y, Function.comp_def] using hd
  have hdiag (z : ℝ × ℝ) : fderiv ℝ Y 0 z = (mu * z.1, lam * z.2) := by
    rw [hdY.fderiv]
    apply L.injective
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply]
    rw [hL, map_add, map_smul, map_smul, hwEigen, hrayEigen, hL]
    simp only [smul_smul]
    congr 1 <;> congr 1 <;> ring
  obtain ⟨W, r, radius, c, μ, ν, H, f, g, hchart⟩ := parameter_saddle_charts
    (m := 0) univ isOpen_univ 0 (mem_univ _) Ω hΩ (fun _ ↦ Y) hY
    (fun _ ↦ 0) contDiffOn_const (by intro p hp; simpa [Ω] using he)
    (by intro p hp; exact hY0)
    ⟨-mu, lam, by linarith, hlam, ContinuousLinearEquiv.refl ℝ (ℝ × ℝ),
      by intro z; simpa using hdiag z⟩
  dsimp only at hchart
  obtain ⟨hW, h0W, hWU, hr, hPW, hrad, hc, hμ, hν, hpos, hsource,
    hdomain, hH, hinv, hf, hg, hfg0, hbound, hconj, hframe, huniq,
    hbounds, hstable, hunstable, hforward, hbackward, hsections⟩ := hchart
  let B := Ioo (-radius) radius ×ˢ Ioo (-radius) radius
  have hB0 : (0 : ℝ × ℝ) ∈ B := ⟨⟨by simpa using hrad, hrad⟩,
    ⟨by simpa using hrad, hrad⟩⟩
  obtain ⟨E, hEder, hEdiag⟩ := hframe 0 h0W
  have hEfst : (E (0, 1)).1 = 0 := by
    have ht := congrArg Prod.fst (hEdiag (0, 1))
    rw [hdiag] at ht
    have heq : (-μ 0 * (0 : ℝ), ν 0 * 1) = (ν 0) • (0, 1) := by simp
    rw [heq, map_smul] at ht
    change mu * (E (0, 1)).1 = ν 0 * (E (0, 1)).1 at ht
    have := (hpos 0 h0W).2
    nlinarith
  have hEsnd : (E (0, 1)).2 ≠ 0 := by
    intro hs
    have hz : E (0, 1) = 0 := Prod.ext hEfst hs
    have hz' : (0, 1) = (0 : ℝ × ℝ) := E.injective (hz.trans (map_zero E).symm)
    exact one_ne_zero (congrArg Prod.snd hz')
  have hπE : π (L (E (0, 1))) ≠ 0 := by
    rw [hL, hEfst, zero_smul, zero_add, map_smul, smul_eq_mul]
    exact mul_ne_zero hEsnd hπ
  have hH0 : ContDiffAt ℝ ∞ (H 0) (0 : ℝ × ℝ) := by
    have hh : ContDiffAt ℝ ∞ (fun q : (Fin 0 → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2) (0, 0) :=
      hH.contDiffAt ((hW.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨h0W, hB0⟩)
    exact hh.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  let F : ℝ → ℝ := fun v ↦ π (L (H 0 (0, v)))
  have hF : ContDiffAt ℝ ∞ F 0 :=
    π.contDiff.contDiffAt.comp 0 (L.contDiff.contDiffAt.comp 0
      (hH0.comp 0 (contDiffAt_const.prodMk contDiffAt_id)))
  have haxis : HasDerivAt (fun v : ℝ ↦ ((0 : ℝ), v)) (0, 1) 0 :=
    (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)
  have hHd : HasFDerivAt (H 0) E.toContinuousLinearMap (0 : ℝ × ℝ) := by
    rw [← hEder]
    exact (hH0.differentiableAt (by simp)).hasFDerivAt
  have hFd : HasDerivAt F (π (L (E (0, 1)))) 0 := by
    simpa only [F, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      π.hasFDerivAt.comp_hasDerivAt 0
        (L.hasFDerivAt.comp_hasDerivAt 0 (hHd.comp_hasDerivAt 0 haxis))
  have hinverse := (hF.hasStrictDerivAt hFd (by simp)).eventually_left_inverse hπE
  obtain ⟨ε, hε, hεinv⟩ := Metric.eventually_nhds_iff.mp hinverse
  have hFinj : InjOn F (Metric.ball 0 ε) := by
    intro a ha b hb hab
    have haa := hεinv ha
    have hbb := hεinv hb
    rw [hab] at haa
    exact haa.symm.trans hbb
  let S : Set (ℝ × ℝ) := B ∩ {z | z.2 ∈ Metric.ball 0 ε}
  have hSB : S ⊆ B := inter_subset_left
  have hSsource : S ⊆ (H 0).source := hSB.trans (hsource 0 h0W).1
  have hSopen : IsOpen S :=
    (isOpen_Ioo.prod isOpen_Ioo).inter (Metric.isOpen_ball.preimage continuous_snd)
  have hS0 : (0 : ℝ × ℝ) ∈ S := ⟨hB0, Metric.mem_ball_self hε⟩
  let J : (ℝ × ℝ) ≃ₜ Plane := L.toHomeomorph.trans (Homeomorph.addRight e)
  let U := J '' (H 0 '' S)
  have hJU (z : ℝ × ℝ) : J z = L z + e := rfl
  have hUopen : IsOpen U := J.isOpenMap _
    ((H 0).isOpen_image_of_subset_source hSopen hSsource)
  have heU : e ∈ U := by
    refine ⟨H 0 0, ⟨0, hS0, rfl⟩, ?_⟩
    rw [hJU, (hsource 0 h0W).2, map_zero, zero_add]
  have hUD : U ⊆ D := by
    rintro x ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    exact hdomain 0 h0W z (hSB hz)
  refine ⟨U, hUopen, heU, hUD, ?_⟩
  intro γ η hγ hη heq
  have axis (δ : ℝ → Plane)
      (hδ : ∀ t ≤ 0, δ t ∈ U ∧ HasDerivAt δ (V (δ t)) t) :
      ∃ v ∈ Metric.ball 0 ε, δ 0 = J (H 0 (0, v)) := by
    let path : ℝ → ℝ × ℝ := fun t ↦ L.symm (δ t - e)
    have hpath : ∀ t ≤ 0, path t ∈ H 0 '' B ∧ HasDerivAt path (Y (path t)) t := by
      intro t ht
      obtain ⟨hx, hd⟩ := hδ t ht
      obtain ⟨y, ⟨z, hz, rfl⟩, hzδ⟩ := hx
      have hpathz : path t = H 0 z := by
        change L.symm (δ t - e) = H 0 z
        rw [← hzδ, hJU]
        simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
      refine ⟨⟨z, hSB hz, hpathz.symm⟩, ?_⟩
      simpa only [path, Y, Function.comp_def, ContinuousLinearEquiv.coe_coe,
        ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel] using
        L.symm.hasFDerivAt.comp_hasDerivAt t (hd.sub_const e)
    have hfirst := hbackward 0 h0W path hpath
    obtain ⟨y, ⟨z, hz, rfl⟩, hzδ⟩ := (hδ 0 le_rfl).1
    have hpathz : path 0 = H 0 z := by
      change L.symm (δ 0 - e) = H 0 z
      rw [← hzδ, hJU]
      simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    rw [hpathz, (H 0).left_inv (hSsource hz)] at hfirst
    refine ⟨z.2, hz.2, ?_⟩
    have hzaxis : z = (0, z.2) := Prod.ext hfirst rfl
    rw [← hzaxis]
    exact hzδ.symm
  obtain ⟨a, ha, hγa⟩ := axis γ hγ
  obtain ⟨b, hb, hηb⟩ := axis η hη
  have hab : F a = F b := by
    simpa only [hγa, hηb, hJU, add_sub_cancel_right, F] using heq
  rw [hγa, hηb, hFinj ha hb hab]

end Hilbert16.SeparatrixGap
