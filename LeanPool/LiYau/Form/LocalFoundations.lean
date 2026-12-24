/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalEstimate
public import LeanPool.LiYau.Form.CylinderDensity

/-! # Local weak-solution theorem with a selected space-time log density -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open LiYau.FormData

namespace LiYau.EnergyStructure

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : EnergyStructure X)
  [IsLocallyFiniteMeasure G.μ] {S : SolClass X}
  (hμ : S.μ = G.μ) (hΓeq : S.Γ = G.Γ)
  {D : FormData G.μ F} {R₀ : ℝ}
  (hc : Compatible G D) (hd : D.IsDirichlet)
  (hrg : D.AcceptsRegular S)

include hμ hΓeq hc hd hrg

/-- Transfer a regular local estimate with its constants unchanged,
using regular Harnack and continuity of local elliptic chains. -/
theorem transfer_local {r₀ H C δ : ℝ} (hr₀ : 0 < r₀) (hH : 1 ≤ H)
    (hel : D.EllipticContinuity) (hphi : S.PHI r₀ H) (hL : S.LocLY R₀ C δ) :
    ∀ (s : ℝ) (o : X) (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ u, D.Cylinder s o R u → ∃ (v : ℝ → X → ℝ) (w g : ℝ × X → ℝ),
        D.Weak (Ioo (s-R^2) s) (ball o R) v ∧
        (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (ocyl s o R), u q.1 q.2 = v q.1 q.2) ∧
        ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s o R) ∧
        (∀ q ∈ ocyl s o R, 0 < v q.1 q.2) ∧
        ContinuousOn w (ocyl s o R) ∧
        (∀ q ∈ ocyl s o R, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
        Measurable g ∧ LogVersion G (Ioo (s-R^2) s) (ball o R) v g ∧
        (∀ K ⊆ ocyl s o R, IsCompact K → IntegrableOn g K ((volume : Measure ℝ).prod G.μ)) ∧
        ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (ocyl s o (R/4)),
          g q - δ * (w q / v q.1 q.2) ≤ C/R^2 := by
  classical
  have := G.isOpenPosMeasure
  have hweak := weakPHI_of_regular hc hd hel hrg hphi
  intro s o R hR hRR u hu
  obtain ⟨hpos,I,U,_,_,hsub,hw⟩ := hu
  let J := Ioo (s-R^2) s
  let V := ball o R
  let O := ocyl s o R
  have ho : IsOpen O := isOpen_Ioo.prod isOpen_ball
  have sub : O ⊆ cyl s o R := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hj : J ⊆ I := fun t ht => (hsub (show (t,o) ∈ cyl s o R from
    ⟨Ioo_subset_Icc_self ht,mem_closedBall_self hR.le⟩)).1
  have hx : V ⊆ U := fun x h' => (hsub (show (s,x) ∈ cyl s o R from
    ⟨⟨by dsimp; nlinarith,le_rfl⟩,ball_subset_closedBall h'⟩)).2
  have hw' := hw.restrict isOpen_Ioo isOpen_ball hj hx
  obtain ⟨v₀,hv₀,vc,ve,vp⟩ := hw'.positive_version hd hweak hr₀ (by linarith)
    isOpen_Ioo isOpen_ball (hpos.mono fun _ hy hy' => hy (sub hy'))
  let v := fun t x => O.indicator (fun q => v₀ q.1 q.2) (t,x)
  have he : EqOn (fun q : ℝ × X => v q.1 q.2) (fun q => v₀ q.1 q.2) O :=
    fun q hq => indicator_of_mem hq _
  have hm : Measurable (fun q : ℝ × X => v q.1 q.2) := hv₀.1
  have hcv := vc.congr he
  have hp (q : ℝ × X) (hq : q ∈ O) : 0 < v q.1 q.2 := (vp q hq).trans_eq (he hq).symm
  have hv : D.Weak J V v := hv₀.congr (hm.indicator ho.measurableSet)
    (ae_of_all _ fun _ hq => (he hq).symm)
  have hconv := smoothTime_uniform ho (v := v)
    (fun x => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hcv
  obtain ⟨w₀,hcw,ht,hder⟩ := S.deriv_of_approx hphi hH hr₀ ho _ _
    (hv.moll_cylinder hc hd hrg hm hcv) hconv
  have hΓ (a : F) : Measurable (G.Γ (D.j a)) := by rw [← hΓeq]; exact S.Γ_meas _
  obtain ⟨g,mg,hg,hi⟩ := hv.cylinder_density hc hd hΓ hm hcv
    (fun t ht x hx => hp (t,x) ⟨ht,hx⟩)
  let w := O.indicator w₀
  have ew : EqOn w w₀ O := fun q hq => indicator_of_mem hq _
  have mw : Measurable w := by
    convert hcw.measurable_piecewise (continuousOn_const (c := (0:ℝ))) ho.measurableSet using 1
    ext q
    by_cases hq : q ∈ O <;> simp [w,Set.piecewise,hq]
  refine ⟨v,w,g,hv,?_,hcv,hp,hcw.congr ew,fun q hq => by rw [ew hq]; exact hder q hq,
    mg,hg,hi,?_⟩
  · filter_upwards [ve,ae_restrict_mem ho.measurableSet] with q hq hq'
    exact hq.trans (he hq').symm
  have hb := G.local_form_estimate hμ hΓeq hc hd hrg hv hm hcv hp hL ht hR hRR
  unfold ocyl
  rw [← Measure.prod_restrict]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le (mg.sub
    (measurable_const.mul (mw.div hm))) measurable_const)).mpr
  have hj' : Ioo (s-(R/4)^2) s ⊆ J := Ioo_subset_Ioo (by nlinarith) le_rfl
  have hx' : ball o (R/4) ⊆ V := ball_subset_ball (by linarith)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_restrict_of_ae hb,
    ae_restrict_of_ae_restrict_of_subset hj' hg] with t ht' hbt hgt
  have ht'' : t ∈ Ioo (s-R^2/16) s := ⟨by nlinarith [ht'.1],ht'.2⟩
  filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae (hbt ht''),
    ae_restrict_of_ae_restrict_of_subset hx' hgt] with x hxx hbx hgx
  change g (t,x) - δ * (w (t,x) / v t x) ≤ _
  rw [hgx,ew (show (t,x) ∈ O from ⟨hj' ht',hx' hxx⟩)]
  exact hbx hxx

end LiYau.EnergyStructure

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [GeodesicSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : LinkKernel X)
  {D : FormData G.μ F} {R₀ : ℝ}
  (hc : Compatible G.toEnergyStructure D) (hd : D.IsDirichlet)
  (hrg : D.AcceptsRegular G.S) (hpo : D.AcceptsPoisson G.S)

include hc hd hrg hpo

/-- Theorem D(c) in the forward direction. The estimate uses a jointly Borel
version of the log energy agreeing with the spatial density for a.e. time.
The same constants work for all centers, radii and integrated solutions. -/
theorem local_weak_foundations (hR₀ : 0 < R₀)
    (h : ∃ A δ : ℝ, 0 < A ∧ 0 < δ ∧ G.LY A (A / R₀ ^ 2) δ) :
    ∃ C δ : ℝ, 0 ≤ C ∧ 1 ≤ δ ∧ ∀ (s : ℝ) (o : X) (R : ℝ), 0 < R → R ≤ R₀ →
      ∀ u, D.Cylinder s o R u → ∃ (v : ℝ → X → ℝ) (w g : ℝ × X → ℝ),
        D.Weak (Ioo (s-R^2) s) (ball o R) v ∧
        (∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (ocyl s o R), u q.1 q.2 = v q.1 q.2) ∧
        ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s o R) ∧
        (∀ q ∈ ocyl s o R, 0 < v q.1 q.2) ∧
        ContinuousOn w (ocyl s o R) ∧
        (∀ q ∈ ocyl s o R, HasDerivAt (fun t => v t q.2) (w q) q.1) ∧
        Measurable g ∧ LogVersion G.toEnergyStructure (Ioo (s-R^2) s) (ball o R) v g ∧
        (∀ K ⊆ ocyl s o R, IsCompact K → IntegrableOn g K ((volume : Measure ℝ).prod G.μ)) ∧
        ∀ᵐ q ∂((volume : Measure ℝ).prod G.μ).restrict (ocyl s o (R/4)),
          g q - δ * (w q / v q.1 q.2) ≤ C/R^2 := by
  classical
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  have := G.isOpenPosMeasure
  obtain ⟨r₀,H,_,hr₀,_,hH,_,hphi,_⟩ := G.i_to_PHI_PE hR₀ h
  obtain ⟨C,δ,hC,hδ,hL⟩ := (G.localChar_i_iff_c hR₀).mp h
  obtain ⟨A,d,hA,hd',hLY⟩ := h
  have hel := G.elliptic_of_LY hA (by positivity) hd' hLY hc hpo
  exact ⟨C,δ,hC,hδ,G.toEnergyStructure.transfer_local G.S_μ G.S_Γ hc hd hrg hr₀ hH hel hphi hL⟩

end LiYau.LinkKernel
