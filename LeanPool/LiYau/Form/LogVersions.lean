/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LogCompact
public import LeanPool.LiYau.Form.JointDensity

/-! # Constructing the space-time log energies on interior boxes -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ]
  {D : FormData G.μ F} {u : ℝ → X → ℝ} {a b c d : ℝ} {o : X} {r R : ℝ}

/-- The selected densities agree slice by slice up to null sets. They are
constructed anew on each box, with no restriction on the kernel outside it. -/
theorem Weak.log_versions (hw : D.Weak (Ioo a b) (ball o R) u)
    (hc : Compatible G D) (hd : D.IsDirichlet) (hΓ : ∀ a : F, Measurable (G.Γ (D.j a)))
    (hu : Measurable (fun z : ℝ × X => u z.1 z.2))
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Ioo a b ×ˢ ball o R))
    (hp : ∀ t ∈ Ioo a b, ∀ x ∈ ball o R, 0 < u t x)
    (ha : a < c) (hcd : c ≤ d) (hb : d < b) (hr : 0 < r) (hrR : r < R) :
    ∃ (g : ℝ × X → ℝ) (w : ℕ → ℝ × X → ℝ),
      Measurable g ∧ (∀ n, Measurable (w n)) ∧ LogVersion G (Icc c d) (ball o r) u g ∧
      (∀ᶠ n in atTop, LogVersion G (Icc c d) (ball o r) (moll (kernel n) u) (w n)) ∧
      IntegrableOn g (Icc c d ×ˢ ball o r) ((volume : Measure ℝ).prod G.μ) ∧
      Tendsto (fun n => ∫⁻ z in Icc c d ×ˢ ball o r,
        ‖w n z - g z‖ₑ ∂((volume : Measure ℝ).prod G.μ)) atTop (𝓝 0) := by
  obtain ⟨s,has,hsc⟩ := exists_between ha
  obtain ⟨t,hdt,htb⟩ := exists_between hb
  obtain ⟨ρ,hrρ,hρR⟩ := exists_between hrR
  let V := ball o ρ
  let K := Icc c d ×ˢ closedBall o ρ
  have hj : Icc c d ⊆ Icc s t := Icc_subset_Icc hsc.le hdt.le
  have hab := Icc_subset_Ioo has htb
  have hv : closure V ⊆ ball o R := closure_ball_subset_closedBall.trans
    (closedBall_subset_ball hρR)
  have hk : IsCompact (closure V) := (isCompact_closedBall o ρ).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall
  obtain ⟨f,hf,_⟩ := hw.2 _ isCompact_Icc ordConnected_Icc hab V isOpen_ball hk hv
  obtain ⟨e,hm,he⟩ := hc.joint_density hd hΓ hf.1.aestronglyMeasurable
  have hs (n : ℕ) := smoothTime_smooth hf.1 (η := kernel n)
    (bump n).hasCompactSupport_normed (bump n).contDiff_normed
  choose en hmn hen using fun n => hc.joint_density hd hΓ (hs n).continuous.aestronglyMeasurable
  let g := fun z : ℝ × X => (u z.1 z.2)⁻¹^2 * e z
  let w := fun n (z : ℝ × X) => (moll (kernel n) u z.1 z.2)⁻¹^2 * en n z
  have mg : Measurable g := (hu.inv.pow_const 2).mul hm
  have mw (n) : Measurable (w n) := by
    have continuousKernel : Continuous (kernel n) := (bump n).contDiff_normed (n := ⊤) |>.continuous
    exact ((moll_measurable (η := kernel n) continuousKernel hu).inv.pow_const 2).mul (hmn n)
  have hℓ : 0 < (ρ-r)/2 := by linarith
  have hsup : tsupport (cutoff o r ((ρ-r)/2)) ⊆ V :=
    (tsupport_cutoff hr hℓ).trans (closedBall_subset_ball (by linarith))
  have chain {v : X → ℝ} (h : ContinuousOn v V) (hp' : ∀ x ∈ V, 0 < v x)
      {l : F} (he' : ⇑(D.j l) =ᵐ[G.μ.restrict V] v) :=
    hc.local_log hd (V := ball o r) isOpen_ball isOpen_ball (cutoff_lip hℓ) hsup
      (cutoff_mem hℓ) (fun _ h => cutoff_one h) h hp' he'
  have hbox := hcu.mono (prod_mono hab hv)
  have vg : LogVersion G (Icc c d) (ball o r) u g := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hf.2,
      ae_restrict_of_ae he] with τ hτ h h'
    have h₁ := chain (v := u τ)
      (hbox.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨hj hτ,subset_closure hx⟩))
      (fun x hx => hp _ (hab (hj hτ)) x (hv (subset_closure hx)))
      ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (h (hj hτ)))
    filter_upwards [h₁,ae_restrict_of_ae h'] with x hx hx'
    simp only [g,logDensity,hx',hx]
  have hmu (x : X) : AEStronglyMeasurable (fun t => u t x) volume := (hu.comp
    (measurable_id.prodMk (measurable_const (a := x)))).aestronglyMeasurable
  have vw : ∀ᶠ n in atTop, LogVersion G (Icc c d) (ball o r) (moll (kernel n) u) (w n) := by
    have hsub : K ⊆ Ioo a b ×ˢ ball o R := prod_mono (hj.trans hab) (closedBall_subset_ball hρR)
    have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
    have hne : K.Nonempty := ⟨(c,o),⟨le_rfl,hcd⟩,mem_closedBall_self (by linarith)⟩
    have hconv := (tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_Ioo.prod isOpen_ball)).mp
      (smoothTime_uniform (isOpen_Ioo.prod isOpen_ball) (v := u) hmu hcu) K hsub hK
    have hpos := (inv_square_limit hK hne (hcu.mono hsub)
      (fun z hz => hp _ (hsub hz).1 _ (hsub hz).2) hconv).1
    filter_upwards [hpos,radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hsc)),
      radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hdt))] with n hn hn' hn''
    have hfit (τ : ℝ) (hτ : τ ∈ Icc c d) (y : ℝ) (h : τ-y ∈ tsupport (kernel n)) :
        y ∈ Icc s t := by
      rw [kernel,ContDiffBump.tsupport_normed_eq,mem_closedBall,Real.dist_eq,sub_zero,abs_le] at h
      exact ⟨by linarith [hτ.1],by linarith [hτ.2]⟩
    have hkn : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
    have hcn := (show ContDiff ℝ ∞ (kernel n) from (bump n).contDiff_normed).continuous
    have hcont := moll_cont hbox isCompact_Icc hk hkn hcn hfit
    filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae (hen n)] with τ hτ h
    have h₂ := chain (v := moll (kernel n) u τ)
      (hcont.comp (f := fun x => (τ,x)) (continuous_const.prodMk continuous_id).continuousOn
        (fun _ hx => ⟨hτ,hx⟩))
      (fun x hx => hn (τ,x) ⟨hτ,ball_subset_closedBall hx⟩)
      (hf.smooth_ae isCompact_Icc isOpen_ball hk hbox hkn hcn (hfit τ hτ))
    filter_upwards [h₂,ae_restrict_of_ae h] with x hx hx'
    simp only [w,logDensity,hx',hx]
  exact ⟨g,w,mg,mw,vg,vw,
    hw.log_integrable_version hc hd hcu hp (hj.trans hab) hr hrR vg mg,
    hw.log_energy_of_versions hc hd isOpen_Ioo isOpen_ball hmu hcu hp hab hsc hcd hdt
      hr hrρ (closedBall_subset_ball hρR) vg vw
      (Eventually.of_forall fun n => ((mw n).sub mg).aestronglyMeasurable)⟩

end LiYau.FormData
