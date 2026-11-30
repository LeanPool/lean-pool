/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Analysis.FixedFrameStableGraph
public import LeanPool.Hilbert16.Proof.Analysis.ContinuousEndpointUniqueness
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.Normed.Module.Normalize

/-!
# The normalized ray of a confined nonzero stable-graph seed

Source: §2.3, lines 232–249; §2.4, lines 265–267. This expands the local
ray-identification step, without assuming parameter-uniform tail convergence.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16

/-- A confined orbit from a nonzero graph seed keeps the sign of its radial coordinate
and approaches the corresponding fixed-frame unit ray.

Source: §2.3, lines 232–249; §2.4, lines 265–267. Pull back the smooth field to the
fixed frame. ODE uniqueness against the zero solution excludes any finite-time zero.
If the first coordinate were zero, apply confinement to the shifted tail and use
`g(q,0)=0` to contradict that exclusion. The intermediate value theorem then fixes
the radial sign on the connected forward half-line. Convergence puts the late radial
coordinates in the graph interval; shifted confinement identifies their second
coordinates. The graph's zero derivative at the origin gives the secant limit
`L(1,0)`. Normalize this nonzero limit and use the already determined radial sign.
Only one parameter and one orbit are used, and no diagonalization assumption is needed. -/
theorem FixedFrameStableGraphData.confined_seed_ray
    {Q E : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {X : Q → E → E} {p : E} {L : (ℝ × ℝ) ≃L[ℝ] E}
    {W : Set Q} {a r : ℝ} {g : Q → ℝ → ℝ}
    (G : FixedFrameStableGraphData Ω X p L W a r g)
    (A : Set E) (hA : IsOpen A) (hΩA : Ω ⊆ A)
    (q : Q) (hq : q ∈ W) (hX : ContDiffOn ℝ 1 (X q) A) (hzero : X q p = 0)
    (b : ℝ) (hbn : b ≠ 0)
    (γ : ℝ → ℝ × ℝ) (hinit : γ 0 = (b, g q b))
    (hγ : ∀ t, 0 ≤ t → γ t ∈ Metric.ball 0 r ∧
      HasDerivAt γ (L.symm (X q (p + L (γ t)))) t)
    (hlim : Tendsto γ atTop (𝓝 0)) :
    (∀ t, 0 ≤ t → 0 < b * (γ t).1) ∧
      Tendsto (fun t ↦ ‖L (γ t)‖⁻¹ • L (γ t)) atTop
        (𝓝 (‖L (b, 0)‖⁻¹ • L (b, 0))) := by
  let Y : (ℝ × ℝ) → ℝ × ℝ := fun z ↦ L.symm (X q (p + L z))
  let O : Set (ℝ × ℝ) := {z | p + L z ∈ A}
  have hO : IsOpen O := hA.preimage (continuous_const.add L.continuous)
  have hY : ContDiffOn ℝ 1 Y O :=
    L.symm.contDiff.comp_contDiffOn (hX.comp
      (contDiff_const.add L.contDiff).contDiffOn (fun _ hz ↦ hz))
  have hYzero : Y 0 = 0 := by simp [Y, hzero]
  have hγO (t : ℝ) (ht : 0 ≤ t) : γ t ∈ O :=
    hΩA (G.domain q hq _ (hγ t ht).1)
  have h0O : (0 : ℝ × ℝ) ∈ O :=
    hΩA (G.domain q hq _ (Metric.mem_ball_self G.ball_pos))
  have hcont : ContinuousOn γ (Ici 0) :=
    fun t ht ↦ (hγ t ht).2.continuousAt.continuousWithinAt
  have hne (t : ℝ) (ht : 0 ≤ t) : γ t ≠ 0 := by
    intro heq
    have he := continuousEndpointUniqueness O Y hO hY (Ici 0) ordConnected_Ici t ht
      γ (fun _ ↦ 0) hcont continuousOn_const hγO (fun _ _ ↦ h0O)
      (fun s hs ↦ (hγ s (interior_subset hs)).2)
      (fun s _ ↦ by simpa only [hYzero] using hasDerivAt_const s (0 : ℝ × ℝ)) heq
    have h := congrArg Prod.fst (he (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici))
    exact hbn (by simpa only [hinit, Prod.fst_zero] using h)
  have hgraph (t : ℝ) (ht : 0 ≤ t) (ha : (γ t).1 ∈ Ioo (-a) a) :
      (γ t).2 = g q (γ t).1 := by
    have hcurve : IsIntegralCurveOn (fun s ↦ γ (s + t))
        (fun _ z ↦ Y z) (Ici 0) := by
      intro s hs
      have hd := (hγ (s + t) (add_nonneg hs ht)).2.scomp s
        ((hasDerivAt_id s).add_const t)
      simpa only [Function.comp_def, id_eq, one_smul] using hd.hasDerivWithinAt (s := Ici 0)
    have hh := G.confined q hq (fun s ↦ γ (s + t)) hcurve
      (fun s hs ↦ (hγ (s + t) (add_nonneg hs ht)).1) (by simpa using ha)
    simpa using hh
  have hradne (t : ℝ) (ht : 0 ≤ t) : (γ t).1 ≠ 0 := by
    intro heq
    have hg := hgraph t ht (by rw [heq]; exact ⟨neg_neg_of_pos G.radius_pos, G.radius_pos⟩)
    apply hne t ht
    apply Prod.ext heq
    simpa only [heq, G.zero q hq, Prod.snd_zero] using hg
  have hsign (t : ℝ) (ht : 0 ≤ t) : 0 < b * (γ t).1 := by
    rcases lt_or_gt_of_ne hbn with hbneg | hbpos
    · have hneg : (γ t).1 < 0 := by
        by_contra hn
        obtain ⟨u, hu, he⟩ := isPreconnected_Ici.intermediate_value
          (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) ht hcont.fst
          (show (0 : ℝ) ∈ Icc (γ 0).1 (γ t).1 by
            simpa only [hinit, mem_Icc] using And.intro hbneg.le (le_of_not_gt hn))
        exact hradne u hu he
      exact mul_pos_of_neg_of_neg hbneg hneg
    · have hpos : 0 < (γ t).1 := by
        by_contra hn
        obtain ⟨u, hu, he⟩ := isPreconnected_Ici.intermediate_value ht
          (show (0 : ℝ) ∈ Ici 0 from self_mem_Ici) hcont.fst
          (show (0 : ℝ) ∈ Icc (γ t).1 (γ 0).1 by
            simpa only [hinit, mem_Icc] using And.intro (le_of_not_gt hn) hbpos.le)
        exact hradne u hu he
      exact mul_pos hbpos hpos
  refine ⟨hsign, ?_⟩
  let f : ℝ → E := fun x ↦ L (x, g q x)
  have hg : HasDerivAt (g q) 0 0 := by
    have hd : DifferentiableAt ℝ (g q) 0 := ((G.smooth.contDiffAt ((G.parameter_open.prod
      isOpen_Ioo).mem_nhds
      ⟨hq, ⟨neg_neg_of_pos G.radius_pos, G.radius_pos⟩⟩)).comp 0
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
    simpa only [G.deriv_zero q hq] using hd.hasDerivAt
  have hf : HasDerivAt f (L (1, 0)) 0 :=
    L.hasFDerivAt.comp_hasDerivAt 0 ((hasDerivAt_id 0).prodMk hg)
  have hradlim : Tendsto (fun t ↦ (γ t).1) atTop (𝓝 (0 : ℝ)) :=
    (continuous_fst.tendsto (0 : ℝ × ℝ)).comp hlim
  have hradlim' : Tendsto (fun t ↦ (γ t).1) atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hradlim,
      (eventually_ge_atTop 0).mono (fun t ht ↦ hradne t ht)⟩
  have hs := hf.tendsto_slope.comp hradlim'
  have hunit : L (1, 0) ≠ 0 := by
    intro he
    have he' : (1, 0) = (0 : ℝ × ℝ) := L.injective (he.trans L.map_zero.symm)
    have := congrArg Prod.fst he'
    norm_num at this
  have hn := (hs.norm.inv₀ (norm_ne_zero_iff.mpr hunit)).smul hs
  have hevent : ∀ᶠ t in atTop, 0 ≤ t ∧ γ t = ((γ t).1, g q (γ t).1) := by
    filter_upwards [eventually_ge_atTop 0,
      hradlim.eventually (Ioo_mem_nhds (neg_neg_of_pos G.radius_pos) G.radius_pos)] with t ht ha
    exact ⟨ht, Prod.ext rfl (hgraph t ht ha)⟩
  change Tendsto (fun t ↦ NormedSpace.normalize (L (γ t))) atTop
    (𝓝 (NormedSpace.normalize (L (b, 0))))
  have hbvec : L (b, 0) = b • L (1, 0) := by rw [← map_smul]; congr 1; ext <;> simp
  rw [hbvec]
  rcases lt_or_gt_of_ne hbn with hbneg | hbpos
  · rw [NormedSpace.normalize_smul_of_neg hbneg]
    apply hn.neg.congr'
    filter_upwards [hevent] with t ht
    have htneg : (γ t).1 < 0 := (mul_pos_iff.mp (hsign t ht.1)).resolve_left
      (fun h ↦ (not_lt_of_gt hbneg) h.1) |>.2
    change -NormedSpace.normalize (slope f 0 (γ t).1) = _
    rw [slope_def_module, sub_zero, show f 0 = 0 by simp [f, G.zero q hq], sub_zero,
      NormedSpace.normalize_smul_of_neg (inv_lt_zero.mpr htneg), neg_neg]
    congr 1
    exact congrArg L ht.2.symm
  · rw [NormedSpace.normalize_smul_of_pos hbpos]
    apply hn.congr'
    filter_upwards [hevent] with t ht
    have htpos : 0 < (γ t).1 := (mul_pos_iff.mp (hsign t ht.1)).resolve_right
      (fun h ↦ (not_lt_of_gt hbpos) h.1) |>.2
    change NormedSpace.normalize (slope f 0 (γ t).1) = _
    rw [slope_def_module, sub_zero, show f 0 = 0 by simp [f, G.zero q hq], sub_zero,
      NormedSpace.normalize_smul_of_pos (inv_pos.mpr htpos)]
    congr 1
    exact congrArg L ht.2.symm

end Hilbert16
