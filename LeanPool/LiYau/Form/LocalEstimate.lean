/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LocalApprox
public import LeanPool.LiYau.Form.LogSubsequence
public import LeanPool.LiYau.Form.Foundations

/-! # Local Li–Yau for integrated solutions on interior cylinders -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology
open LiYau.FormData

namespace LiYau.EnergyStructure

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : EnergyStructure X)
  [IsLocallyFiniteMeasure G.μ] {S : SolClass X}
  (hμ : S.μ = G.μ) (hΓeq : S.Γ = G.Γ)
  {D : FormData G.μ F} {s R R₀ C δ : ℝ} {o : X} {u : ℝ → X → ℝ} {w : ℝ × X → ℝ}
  (hc : Compatible G D) (hd : D.IsDirichlet) (hrg : D.AcceptsRegular S)
  (hw : D.Weak (Ioo (s - R ^ 2) s) (ball o R) u)
  (hm : Measurable (fun z : ℝ × X => u z.1 z.2))
  (hu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (ocyl s o R))
  (hp : ∀ q ∈ ocyl s o R, 0 < u q.1 q.2)
  (hL : S.LocLY R₀ C δ)
  (ht : TendstoLocallyUniformlyOn
    (fun n (q : ℝ × X) => moll (deriv (kernel n)) u q.1 q.2) w atTop (ocyl s o R))

include hμ hΓeq hc hd hrg hw hm hu hp hL ht

lemma local_form_inner {t r : ℝ} (hr : 0 < r) (hrR : r < R) (hr₀ : r ≤ R₀)
    (hs : s - R ^ 2 < t - r ^ 2) (hst : t < s) :
    ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo (t-r ^ 2/16) t →
      ∀ᵐ x ∂G.μ, x ∈ ball o (r/4) →
        G.Γ (fun y => Real.log (u τ y)) x - δ * (w (τ,x) / u τ x) ≤ C/r ^ 2 := by
  have hΓ (a : F) : Measurable (G.Γ (D.j a)) := by
    rw [← hΓeq]; exact S.Γ_meas _
  obtain ⟨p,hp',he⟩ := hw.log_subsequence hc hd hΓ hm hu
    (fun τ hτ x hx => hp (τ,x) ⟨hτ,hx⟩) (c := t-r ^ 2/16) (d := t)
    (by nlinarith) (by nlinarith) hst (by positivity : 0 < r/4) (by linarith)
  have hsub : cyl t o r ⊆ ocyl s o R :=
    prod_mono (Icc_subset_Ioo hs hst) (closedBall_subset_ball hrR)
  have hreg := hw.moll_cylinder hc hd hrg hm hu t o r hr hsub
  have hO : IsOpen (ocyl s o R) := isOpen_Ioo.prod isOpen_ball
  have hconv := smoothTime_uniform hO (v := u)
    (fun x => (hm.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable) hu
  have hk : IsCompact (cyl t o r) := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hpos := (inv_square_limit hk ⟨(t,o),mem_cyl_self hr.le⟩ (hu.mono hsub)
    (fun q hq => hp q (hsub hq))
    ((tendstoLocallyUniformlyOn_iff_forall_isCompact hO).mp hconv _ hsub hk)).1
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp he] with τ heτ hτ
  have hine := heτ (Ioo_subset_Icc_self hτ)
  have hineq : ∀ᶠ n in atTop, ∀ᵐ x ∂G.μ.restrict (ball o (r/4)),
      logDensity G (moll (kernel (p n)) u) (τ,x) -
        δ * (moll (deriv (kernel (p n))) u τ x / moll (kernel (p n)) u τ x) ≤ C/r ^ 2 := by
    filter_upwards [hp'.tendsto_atTop.eventually (hreg.and hpos)] with n hn
    have hh := hL t o r hr hr₀ _ _ hn.1 hn.2 τ hτ.1 hτ.2.le
    rw [hμ,hΓeq] at hh
    exact hh
  obtain ⟨N,hN⟩ := eventually_atTop.1 hineq
  apply (ae_restrict_iff' measurableSet_ball).mp
  filter_upwards [hine,ae_restrict_mem measurableSet_ball,
    ae_all_iff.mpr (fun n => ae_all_iff.mpr (fun h : N ≤ n => hN n h))] with x hx hxr hh
  have hq : (τ,x) ∈ ocyl s o R := hsub ⟨⟨by dsimp; nlinarith [hτ.1],hτ.2.le⟩,
    ball_subset_closedBall (ball_subset_ball (by linarith : r/4 ≤ r) hxr)⟩
  have hratio := ((ht.tendsto_at hq).comp hp'.tendsto_atTop).div
    ((hconv.tendsto_at hq).comp hp'.tendsto_atTop) (hp _ hq).ne'
  exact le_of_tendsto (hx.sub (hratio.const_mul δ))
    ((eventually_ge_atTop N).mono fun n hn => hh n hn)

theorem local_form_estimate (hR : 0 < R) (hRR : R ≤ R₀) :
    ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo (s - R ^ 2/16) s →
      ∀ᵐ x ∂G.μ, x ∈ ball o (R/4) →
        G.Γ (fun y => Real.log (u τ y)) x - δ * (w (τ,x) / u τ x) ≤ C/R ^ 2 := by
  let r := fun j : ℕ => R - 1/((j:ℝ)+1)
  let t := fun j : ℕ => s - (R ^ 2-(r j)^2)/2
  have hr : Tendsto r atTop (𝓝 R) := by
    simpa [r] using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub R
  have ht' : Tendsto t atTop (𝓝 s) := by
    have h := (((hr.pow 2).const_sub (R ^ 2)).div_const 2).const_sub s
    rw [sub_self,zero_div,sub_zero] at h
    exact h
  have hr' : ∀ j, r j < R := fun j => sub_lt_self _ (by positivity)
  have he : ∀ᶠ j in atTop, ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo (t j-(r j)^2/16) (t j) →
      ∀ᵐ x ∂G.μ, x ∈ ball o (r j/4) →
        G.Γ (fun y => Real.log (u τ y)) x - δ * (w (τ,x) / u τ x) ≤ C/(r j)^2 := by
    filter_upwards [hr.eventually (lt_mem_nhds hR)] with j hj
    exact G.local_form_inner hμ hΓeq hc hd hrg hw hm hu hp hL ht hj (hr' j) ((hr' j).le.trans hRR)
      (by unfold t; nlinarith [hr' j]) (by unfold t; nlinarith [hr' j])
  obtain ⟨N,hN⟩ := eventually_atTop.1 he
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun h : N ≤ j => hN j h))] with τ hτ hτ'
  have hj : ∀ᶠ j in atTop, ∀ᵐ x ∂G.μ, x ∈ ball o (r j/4) →
      G.Γ (fun y => Real.log (u τ y)) x - δ * (w (τ,x) / u τ x) ≤ C/(r j)^2 := by
    filter_upwards [eventually_ge_atTop N, (ht'.sub ((hr.pow 2).div_const 16)).eventually
      (gt_mem_nhds hτ'.1), ht'.eventually (lt_mem_nhds hτ'.2)] with j h1 h2 h3
    exact hτ j h1 ⟨h2,h3⟩
  obtain ⟨M,hM⟩ := eventually_atTop.1 hj
  filter_upwards [ae_all_iff.mpr (fun j => ae_all_iff.mpr (fun h : M ≤ j => hM j h))] with x hx hx'
  refine ge_of_tendsto ((tendsto_const_nhds (x := C)).div (hr.pow 2) (by positivity)) ?_
  filter_upwards [eventually_ge_atTop M,(hr.div_const 4).eventually
    (lt_mem_nhds (mem_ball.mp hx'))] with j h1 h2
  exact hx j h1 h2

end LiYau.EnergyStructure

namespace LiYau.LinkKernel

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : LinkKernel X)
  {D : FormData G.μ F} {s R R₀ C δ : ℝ} {o : X} {u : ℝ → X → ℝ} {w : ℝ × X → ℝ}
  (hc : Compatible G.toEnergyStructure D) (hd : D.IsDirichlet) (hrg : D.AcceptsRegular G.S)
  (hw : D.Weak (Ioo (s - R ^ 2) s) (ball o R) u)
  (hm : Measurable (fun z : ℝ × X => u z.1 z.2))
  (hu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (ocyl s o R))
  (hp : ∀ q ∈ ocyl s o R, 0 < u q.1 q.2)
  (hL : G.S.LocLY R₀ C δ)
  (ht : TendstoLocallyUniformlyOn
    (fun n (q : ℝ × X) => moll (deriv (kernel n)) u q.1 q.2) w atTop (ocyl s o R))

include hc hd hrg hw hm hu hp hL ht

lemma local_form_inner {t r : ℝ} (hr : 0 < r) (hrR : r < R) (hr₀ : r ≤ R₀)
    (hs : s - R ^ 2 < t - r ^ 2) (hst : t < s) :
    ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo (t-r ^ 2/16) t →
      ∀ᵐ x ∂G.μ, x ∈ ball o (r/4) →
        G.Γ (fun y => Real.log (u τ y)) x - δ * (w (τ,x) / u τ x) ≤ C/r ^ 2 := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  exact G.toEnergyStructure.local_form_inner G.S_μ G.S_Γ hc hd hrg hw hm hu hp hL ht
    hr hrR hr₀ hs hst

theorem local_form_estimate (hR : 0 < R) (hRR : R ≤ R₀) :
    ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Ioo (s - R ^ 2/16) s →
      ∀ᵐ x ∂G.μ, x ∈ ball o (R/4) →
        G.Γ (fun y => Real.log (u τ y)) x - δ * (w (τ,x) / u τ x) ≤ C/R ^ 2 := by
  have : IsLocallyFiniteMeasure G.μ :=
    ⟨fun z => ⟨ball z 1,ball_mem_nhds z one_pos,G.measure_ball_lt_top z 1⟩⟩
  exact G.toEnergyStructure.local_form_estimate G.S_μ G.S_Γ hc hd hrg hw hm hu hp hL ht
    hR hRR

end LiYau.LinkKernel
