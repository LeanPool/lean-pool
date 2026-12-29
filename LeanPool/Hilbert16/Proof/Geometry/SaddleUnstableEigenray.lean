/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Target
public import LeanPool.Hilbert16.Paper.ParameterSaddleCharts

/-! # Saddle Unstable Eigenray -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.SeparatrixGap
open Hilbert16Target (Plane)

private theorem constant_nonzero_sign_on_left_ray (v : ℝ → ℝ) (T : ℝ)
    (hvcont : ContinuousOn v (Iic T)) (hvne : ∀ t ≤ T, v t ≠ 0) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ t ≤ T, 0 < ε * v t := by
  rcases lt_or_gt_of_ne (hvne T le_rfl) with hneg | hpos
  · refine ⟨-1, Or.inr rfl, ?_⟩
    intro t ht
    have htneg : v t < 0 := by
      by_contra hn
      obtain ⟨s, hs, hvs⟩ := (isPreconnected_Iic (a := T)).intermediate_value
        self_mem_Iic (show t ∈ Iic T from ht) hvcont ⟨hneg.le, le_of_not_gt hn⟩
      exact hvne s hs hvs
    simpa only [neg_one_mul, neg_pos] using htneg
  · refine ⟨1, Or.inl rfl, ?_⟩
    intro t ht
    have htpos : 0 < v t := by
      by_contra hn
      obtain ⟨s, hs, hvs⟩ := (isPreconnected_Iic (a := T)).intermediate_value
        (show t ∈ Iic T from ht) self_mem_Iic hvcont ⟨le_of_not_gt hn, hpos.le⟩
      exact hvne s hs hvs
    simpa only [one_mul] using htpos

private theorem planar_eigenvector_basis (D : Plane →L[ℝ] Plane)
    (mu lambda : ℝ) (hmu : mu < 0) (hlambda : 0 < lambda) (w ray : Plane)
    (hw : w ≠ 0) (hray : ray ≠ 0)
    (hwEigen : D w = mu • w) (hrayEigen : D ray = lambda • ray) :
    ∃ L : (ℝ × ℝ) ≃L[ℝ] Plane,
      (∀ z : ℝ × ℝ, L z = z.1 • w + z.2 • ray) ∧
      ∀ z : ℝ × ℝ, D (L z) = L (mu * z.1, lambda * z.2) := by
  classical
  let rates : Fin 2 → ℝ := ![mu, lambda]
  let vectors : Fin 2 → Plane := ![w, ray]
  have hind : LinearIndependent ℝ vectors := by
    apply Module.End.eigenvectors_linearIndependent' D.toLinearMap rates
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [rates] <;> linarith [hlambda]
    · intro i
      fin_cases i
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hwEigen, hw⟩
      · exact ⟨Module.End.mem_eigenspace_iff.mpr hrayEigen, hray⟩
  let basis := basisOfPiSpaceOfLinearIndependent hind
  let L : (ℝ × ℝ) ≃L[ℝ] Plane := (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans
    basis.equivFun.symm.toContinuousLinearEquiv
  have hL (z : ℝ × ℝ) : L z = z.1 • w + z.2 • ray := by
    simp [L, Module.Basis.equivFun_symm_apply, Fin.sum_univ_two, basis, vectors]
  refine ⟨L, hL, fun z ↦ ?_⟩
  rw [hL, map_add, map_smul, map_smul, hwEigen, hrayEigen, hL]
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- A regular orbit tending backward to a planar saddle has a unit asymptotic ray
in its positive eigenspace.

Source: literature/source/Hilbert16_PowerLowerBound_Proof.tex, §2.3 lines 232–250
and §2.4 lines 265–267; PROOF_ROUTE Section 2 items 3–4. Agent expansion of the
local saddle geometry implicit in the separatrix construction.
DAG node: G05_SaddleUnstableEigenray.

Proof: choose independent eigenvectors for the opposite-sign eigenvalues, conjugate
to real-pair coordinates, and apply parameter_saddle_charts with zero parameters.
Its derivative at zero carries the unstable coordinate into the positive eigenspace.
The reference limit puts every sufficiently negative tail in the chart image.
Apply backward confinement to each time translate to put this whole tail on the
unstable axis. The inverse chart coordinate tends to zero and is continuous. It
never vanishes, since the reference field is nonzero. The intermediate value theorem
therefore fixes its sign on the connected tail. The derivative of the physical axis
parametrization at zero is nonzero; its difference quotients converge to that vector.
After multiplying by the fixed sign their scalar multiples of the displacement are
positive, so normalization preserves the ray. Continuity of normalization away from
zero gives the asserted unit limit. Linearity gives its eigenvector identity.
No section, parameter family, future limit or global completeness is used. -/
theorem saddleUnstableEigenray
    {D : Set Plane} {V : Plane → Plane} (hD : IsOpen D)
    (hV : ContDiffOn ℝ ∞ V D)
    (e : Plane) (he : e ∈ D) (hVe : V e = 0)
    (mu lam : ℝ) (hmu : mu < 0) (hlam : 0 < lam)
    (hmuEigen : Module.End.HasEigenvalue (fderiv ℝ V e).toLinearMap mu)
    (hlamEigen : Module.End.HasEigenvalue (fderiv ℝ V e).toLinearMap lam)
    (γ : ℝ → Plane) (hγ : IsIntegralCurve γ (fun _ ↦ V))
    (hγregular : ∀ t : ℝ, V (γ t) ≠ 0)
    (hlimit : Tendsto γ atBot (𝓝 e)) :
    ∃ ray : Plane, ‖ray‖ = 1 ∧ fderiv ℝ V e ray = lam • ray ∧
      Tendsto (fun t ↦ ‖γ t - e‖⁻¹ • (γ t - e)) atBot (𝓝 ray) := by
  classical
  obtain ⟨w, hw⟩ := hmuEigen.exists_hasEigenvector
  obtain ⟨ray, hray⟩ := hlamEigen.exists_hasEigenvector
  have hwEigen : fderiv ℝ V e w = mu • w := hw.apply_eq_smul
  have hrayEigen : fderiv ℝ V e ray = lam • ray := hray.apply_eq_smul
  have hw := hw.2
  have hray := hray.2
  obtain ⟨L, hL, hLdiag⟩ := planar_eigenvector_basis (fderiv ℝ V e) mu lam hmu hlam
    w ray hw hray hwEigen hrayEigen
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
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply] using hLdiag z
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
  have hH0eq : H 0 0 = 0 := (hsource 0 h0W).2
  have hH0 : ContDiffAt ℝ ∞ (H 0) (0 : ℝ × ℝ) := by
    have hh : ContDiffAt ℝ ∞ (fun q : (Fin 0 → ℝ) × (ℝ × ℝ) ↦ H q.1 q.2) (0, 0) :=
      hH.contDiffAt
      ((hW.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨h0W, hB0⟩)
    exact hh.comp 0 (contDiffAt_const.prodMk contDiffAt_id)
  have hHd : HasFDerivAt (H 0) E.toContinuousLinearMap (0 : ℝ × ℝ) := by
    rw [← hEder]
    exact (hH0.differentiableAt (by simp)).hasFDerivAt
  let J : (ℝ × ℝ) ≃ₜ Plane := L.toHomeomorph.trans (Homeomorph.addRight e)
  have hJU (z : ℝ × ℝ) : J z = L z + e := rfl
  let U := J '' (H 0 '' B)
  have hUopen : IsOpen U := J.isOpenMap _
    ((H 0).isOpen_image_of_subset_source (isOpen_Ioo.prod isOpen_Ioo) (hsource 0 h0W).1)
  have heU : e ∈ U := by
    refine ⟨H 0 0, ⟨0, hB0, rfl⟩, ?_⟩
    rw [hJU, hH0eq, map_zero, zero_add]
  obtain ⟨T, hT⟩ := eventually_atBot.mp (hlimit.eventually (hUopen.mem_nhds heU))
  let z : ℝ → ℝ × ℝ := fun t ↦ L.symm (γ t - e)
  let v : ℝ → ℝ := fun t ↦ ((H 0).symm (z t)).2
  have hzmem (t : ℝ) (ht : t ≤ T) : z t ∈ H 0 '' B := by
    obtain ⟨y, hy, hyγ⟩ := hT t ht
    have heq : z t = y := by
      change L.symm (γ t - e) = y
      rw [← hyγ, hJU]
      simp only [add_sub_cancel_right, ContinuousLinearEquiv.symm_apply_apply]
    rwa [heq]
  have haxis (t : ℝ) (ht : t ≤ T) : γ t = L (H 0 (0, v t)) + e := by
    have hpath : ∀ s ≤ 0, z (s + t) ∈ H 0 '' B ∧
        HasDerivAt (fun s ↦ z (s + t)) (Y (z (s + t))) s := by
      intro s hs
      refine ⟨hzmem _ (by linarith), ?_⟩
      have hshift : HasDerivAt (fun s : ℝ ↦ s + t) 1 s := by
        simpa using (hasDerivAt_id s).add_const t
      have hd := L.symm.hasFDerivAt.comp_hasDerivAt s
        (((hγ (s + t)).scomp s hshift).sub_const e)
      simpa only [z, Y, Function.comp_def, one_smul,
        ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply,
        sub_add_cancel] using hd
    have hfirst := hbackward 0 h0W (fun s ↦ z (s + t)) hpath
    simp only [zero_add] at hfirst
    obtain ⟨x, hx, hxeq⟩ := hzmem t ht
    have hcoord : (H 0).symm (z t) = x := by
      rw [← hxeq, (H 0).left_inv ((hsource 0 h0W).1 hx)]
    have hxaxis : x = (0, v t) := by
      apply Prod.ext
      · simpa only [hcoord] using hfirst
      · exact (congrArg Prod.snd hcoord).symm
    rw [← hxaxis, hxeq]
    simp only [z, ContinuousLinearEquiv.apply_symm_apply, sub_add_cancel]
  have hvne (t : ℝ) (ht : t ≤ T) : v t ≠ 0 := by
    intro hv
    have hg : γ t = e := by
      have ha := haxis t ht
      rw [hv] at ha
      change γ t = L (H 0 0) + e at ha
      simpa only [hH0eq, map_zero, zero_add] using ha
    exact hγregular t (hg ▸ hVe)
  have hzcont : Continuous z := L.symm.continuous.comp (hγ.continuous.sub continuous_const)
  have hvcont : ContinuousOn v (Iic T) :=
    continuous_snd.comp_continuousOn ((H 0).continuousOn_symm.comp hzcont.continuousOn
      (fun t ht ↦ by
        obtain ⟨x, hx, heq⟩ := hzmem t ht
        rw [← heq]
        exact (H 0).map_source ((hsource 0 h0W).1 hx)))
  have hzlim : Tendsto z atBot (𝓝 0) := by
    simpa only [z, Function.comp_def, sub_self, map_zero] using
      L.symm.continuous.continuousAt.tendsto.comp (hlimit.sub (tendsto_const_nhds (x := e)))
  have htarget : (0 : ℝ × ℝ) ∈ (H 0).target := by
    rw [← hH0eq]
    exact (H 0).map_source ((hsource 0 h0W).1 hB0)
  have hsymm0 : (H 0).symm 0 = 0 := by
    calc
      (H 0).symm 0 = (H 0).symm (H 0 0) := congrArg _ hH0eq.symm
      _ = 0 := (H 0).left_inv ((hsource 0 h0W).1 hB0)
  have hvlim : Tendsto v atBot (𝓝 0) := by
    simpa only [v, Function.comp_def, hsymm0, Prod.snd_zero] using
      (continuous_snd.continuousAt.tendsto.comp
        ((H 0).continuousAt_symm htarget).tendsto).comp hzlim
  obtain ⟨ε, hε, hsign⟩ := constant_nonzero_sign_on_left_ray v T hvcont hvne
  let d := L (E (0, 1))
  have hdne : d ≠ 0 := by
    intro hd
    have hz : E (0, 1) = 0 := L.injective (hd.trans (map_zero L).symm)
    exact hEsnd (congrArg Prod.snd hz)
  have hdeigen : fderiv ℝ V e d = lam • d := by
    dsimp only [d]
    rw [hL, hEfst, zero_smul, zero_add, map_smul, hrayEigen, smul_comm]
  let F : ℝ → Plane := fun x ↦ L (H 0 (0, x)) + e
  have hF0 : F 0 = e := by
    change L (H 0 0) + e = e
    rw [hH0eq, map_zero, zero_add]
  have hFd : HasDerivAt F d 0 := by
    have hcoord : HasDerivAt (fun x : ℝ ↦ ((0 : ℝ), x)) (0, 1) 0 :=
      (hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)
    simpa only [F, d, Function.comp_def, ContinuousLinearEquiv.coe_coe] using
      (L.hasFDerivAt.comp_hasDerivAt 0 (hHd.comp_hasDerivAt 0 hcoord)).add_const e
  have hvpunct : Tendsto v atBot (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hvlim, (eventually_le_atBot T).mono (fun t ht ↦ hvne t ht)⟩
  have hsl : Tendsto (fun t ↦ (v t)⁻¹ • (γ t - e)) atBot (𝓝 d) := by
    have hh := hFd.tendsto_slope.comp hvpunct
    apply hh.congr'
    filter_upwards [eventually_le_atBot T] with t ht
    simp only [Function.comp_def, slope_def_module, sub_zero, hF0]
    change (v t)⁻¹ • (L (H 0 (0, v t)) + e - e) = _
    rw [← haxis t ht]
  have hεne : ε ≠ 0 := by rcases hε with rfl | rfl <;> norm_num
  have hεdne : ε • d ≠ 0 := smul_ne_zero hεne hdne
  have hslε := hsl.const_smul ε
  have hnorm := (hslε.norm.inv₀ (norm_ne_zero_iff.mpr hεdne)).smul hslε
  refine ⟨‖ε • d‖⁻¹ • (ε • d), norm_smul_inv_norm hεdne, ?_, ?_⟩
  · rw [map_smul, map_smul, hdeigen]
    simp only [smul_smul]
    congr 1
    ring
  · apply hnorm.congr'
    filter_upwards [eventually_le_atBot T] with t ht
    have hc : 0 < ε * (v t)⁻¹ := by
      rcases hε with rfl | rfl
      · simpa only [one_mul] using inv_pos.mpr (by simpa only [one_mul] using hsign t ht)
      · have hn : v t < 0 := by simpa only [neg_one_mul, neg_pos] using hsign t ht
        simpa only [neg_one_mul, neg_pos] using inv_neg_iff.mpr hn
    simp only [smul_smul]
    rw [norm_smul_of_nonneg hc.le, mul_inv_rev]
    congr 1
    field_simp [hεne, hvne t ht]

end Hilbert16.SeparatrixGap
