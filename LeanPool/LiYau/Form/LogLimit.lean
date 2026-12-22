/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LogChain
public import LeanPool.LiYau.Form.WeightedLimit
public import LeanPool.LiYau.Form.Interior

/-! # Local L¹ convergence of the logarithmic energy of time mollifications

This is the energy convergence step in the passage to weak solutions in
Section 5. The space-time measurability of the chosen versions is explicit.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ContDiff

namespace LiYau.FormData

lemma inv_square_limit {Y : Type*} [TopologicalSpace Y] {K : Set Y}
    (hk : IsCompact K) (hne : K.Nonempty) {u : Y → ℝ} {w : ℕ → Y → ℝ}
    (hc : ContinuousOn u K) (hp : ∀ z ∈ K, 0 < u z)
    (hu : TendstoUniformlyOn w u atTop K) :
    (∀ᶠ n in atTop, ∀ z ∈ K, 0 < w n z) ∧
    (∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop, ∀ z ∈ K, |(w n z)⁻¹^2| ≤ B) ∧
    TendstoUniformlyOn (fun n z => (w n z)⁻¹^2) (fun z => (u z)⁻¹^2) atTop K := by
  obtain ⟨z,hz,hmin⟩ := hk.exists_isMinOn hne hc
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn hc
  let m := u z/2
  have hm : 0 < m := half_pos (hp z hz)
  let S := Icc m (B+m)
  have h (x) (hx : x ∈ K) : u x ∈ S := by
    have hh : u z ≤ u x := hmin hx
    have hb := hB x hx
    rw [Real.norm_eq_abs,abs_of_pos (hp x hx)] at hb
    exact ⟨by unfold m; linarith [hp z hz],by linarith⟩
  have hw : ∀ᶠ n in atTop, ∀ x ∈ K, w n x ∈ S := by
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu m hm] with n hn
    intro x hx
    have hh : u z ≤ u x := hmin hx
    have hb := hB x hx
    rw [Real.norm_eq_abs,abs_of_pos (hp x hx)] at hb
    have hd := hn x hx
    rw [Real.dist_eq,abs_lt] at hd
    exact ⟨by unfold m at *; linarith,by linarith⟩
  have hg : ContinuousOn (fun r : ℝ => r⁻¹^2) S :=
    (continuousOn_id.inv₀ (fun x (hx : x ∈ S) => (hm.trans_le hx.1).ne')).pow 2
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine ⟨hw.mono fun n hn x hx => hm.trans_le (hn x hx).1,
    ⟨|C|,abs_nonneg _,hw.mono fun n hn x hx => ?_⟩,
    UniformContinuousOn.comp_tendstoUniformlyOn_eventually hw h
      (isCompact_Icc.uniformContinuousOn_of_continuous hg) hu⟩
  exact (hC _ (hn x hx)).trans (le_abs_self C)

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ]
  {D : FormData G.μ F} {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ}

/-- The density of the logarithm on a fixed time slice. -/
noncomputable def logDensity (G : EnergyStructure X) (v : ℝ → X → ℝ) (z : ℝ × X) :=
  G.Γ (fun x => Real.log (v z.1 x)) z.2

/-- The order of exceptional sets matters. A measurable version on the product
need only agree with the given density for a.e. time and then a.e. space. -/
def LogVersion (G : EnergyStructure X) (J : Set ℝ) (V : Set X)
    (v : ℝ → X → ℝ) (g : ℝ × X → ℝ) : Prop :=
  ∀ᵐ t ∂(volume : Measure ℝ).restrict J, ∀ᵐ x ∂G.μ.restrict V,
    g (t,x) = logDensity G v (t,x)

theorem Weak.log_energy_of_versions (hw : D.Weak I U u) (hc : Compatible G D) (hd : D.IsDirichlet)
    (hi : IsOpen I) (hu : IsOpen U)
    (hm : ∀ x, AEStronglyMeasurable (fun t => u t x) volume)
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (I ×ˢ U))
    (hp : ∀ t ∈ I, ∀ x ∈ U, 0 < u t x)
    {a b c d : ℝ} (hab : Icc a b ⊆ I) (ha : a < c) (hcd : c ≤ d) (hb : d < b)
    {o : X} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hU : closedBall o R ⊆ U)
    {g : ℝ × X → ℝ} {w : ℕ → ℝ × X → ℝ}
    (hg : LogVersion G (Icc c d) (ball o r) u g)
    (hwn : ∀ᶠ n in atTop, LogVersion G (Icc c d) (ball o r) (moll (kernel n) u) (w n))
    (hlog : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun z => w n z - g z)
      (((volume : Measure ℝ).prod G.μ).restrict (Icc c d ×ˢ ball o r))) :
    Tendsto (fun n => ∫⁻ z in Icc c d ×ˢ ball o r,
      ‖w n z - g z‖ₑ ∂((volume : Measure ℝ).prod G.μ))
      atTop (𝓝 0) := by
  let V := ball o R
  let K := Icc c d ×ˢ closedBall o R
  have hj : Icc c d ⊆ Icc a b := Icc_subset_Icc ha.le hb.le
  have hsub : K ⊆ I ×ˢ U := prod_mono (hj.trans hab) hU
  have hk : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  have hne : K.Nonempty := ⟨(c,o),⟨le_rfl,hcd⟩,mem_closedBall_self (by linarith)⟩
  have hsmall : Icc c d ×ˢ ball o r ⊆ K :=
    prod_mono Subset.rfl (ball_subset_closedBall.trans (closedBall_subset_closedBall hrR.le))
  have hv : closure V ⊆ U := closure_ball_subset_closedBall.trans hU
  have hvc : IsCompact (closure V) := (isCompact_closedBall o R).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall
  obtain ⟨f,hf,_⟩ := hw.2 _ isCompact_Icc ordConnected_Icc hab V isOpen_ball hvc hv
  have hconv : TendstoUniformlyOn (fun n (q : ℝ × X) => moll (kernel n) u q.1 q.2)
    (fun q => u q.1 q.2) atTop K :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact (hi.prod hu)).mp
    (smoothTime_uniform (hi.prod hu) hm hcu) K hsub hk
  obtain ⟨hpos,⟨B,hB,hbn⟩,hwgt⟩ := inv_square_limit hk hne (hcu.mono hsub)
    (fun z h => hp _ (hsub h).1 _ (hsub h).2) hconv
  have hℓ : 0 < (R-r)/2 := by linarith
  have hs : tsupport (cutoff o r ((R-r)/2)) ⊆ V :=
    (tsupport_cutoff hr hℓ).trans (closedBall_subset_ball (by linarith))
  have hchain {v : X → ℝ} (h : ContinuousOn v V) (hp' : ∀ x ∈ V, 0 < v x)
      {w : F} (he : ⇑(D.j w) =ᵐ[G.μ.restrict V] v) :=
    hc.local_log hd (V := ball o r) isOpen_ball isOpen_ball (cutoff_lip hℓ) hs
      (cutoff_mem hℓ) (fun _ h => cutoff_one h) h hp' he
  refine hc.weighted_limit
    (e := fun n z => w n z - g z)
    (p := fun n z => (moll (kernel n) u z.1 z.2)⁻¹^2) (q := fun z => (u z.1 z.2)⁻¹^2)
    hd measurableSet_Icc isOpen_ball.measurableSet hf.1 hB
    (hbn.mono fun n h z hz => h z (hsmall hz)) (hwgt.mono hsmall) hlog ?_
  have hbox := hcu.mono (prod_mono hab hv)
  filter_upwards [hwn,hpos,radius_limit.eventually (gt_mem_nhds (sub_pos.mpr ha)),
    radius_limit.eventually (gt_mem_nhds (sub_pos.mpr hb))] with n hw' hn hn' hn''
  have hs' (t : ℝ) (ht : t ∈ Icc c d) (s : ℝ) (h : t-s ∈ tsupport (kernel n)) :
      s ∈ Icc a b := by
    rw [kernel,ContDiffBump.tsupport_normed_eq,mem_closedBall,Real.dist_eq,sub_zero,abs_le] at h
    exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
  have hkn : HasCompactSupport (kernel n) := (bump n).hasCompactSupport_normed
  have hcn : Continuous (kernel n) := (show ContDiff ℝ ∞ (kernel n) from
    (bump n).contDiff_normed).continuous
  have hcont := moll_cont hbox isCompact_Icc hvc hkn hcn hs'
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hf.2, hg, hw']
    with t ht he hgt hwt
  have h1 := hchain (v := u t)
    (hbox.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx => ⟨hj ht,subset_closure hx⟩))
    (fun x hx => hp _ (hab (hj ht)) x (hv (subset_closure hx)))
    ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (he (hj ht)))
  have hsm : ⇑(D.j (smoothTime f (kernel n) t)) =ᵐ[G.μ.restrict V] moll (kernel n) u t :=
    hf.smooth_ae isCompact_Icc isOpen_ball hvc hbox hkn hcn (hs' t ht)
  have h2 := hchain (v := moll (kernel n) u t)
    (hcont.comp (f :=
      fun x => (t,x)) (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨ht,hx⟩))
    (fun x hx => hn (t,x) ⟨ht,ball_subset_closedBall hx⟩)
    hsm
  filter_upwards [h1,h2,hgt,hwt] with x hx hx' hxg hxw
  rw [hxg,hxw]
  simp only [logDensity,hx,hx']

theorem Weak.log_energy (hw : D.Weak I U u) (hc : Compatible G D) (hd : D.IsDirichlet)
    (hi : IsOpen I) (hu : IsOpen U)
    (hm : ∀ x, AEStronglyMeasurable (fun t => u t x) volume)
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (I ×ˢ U))
    (hp : ∀ t ∈ I, ∀ x ∈ U, 0 < u t x)
    {a b c d : ℝ} (hab : Icc a b ⊆ I) (ha : a < c) (hcd : c ≤ d) (hb : d < b)
    {o : X} {r R : ℝ} (hr : 0 < r) (hrR : r < R) (hU : closedBall o R ⊆ U)
    (hlog : ∀ᶠ n in atTop, AEStronglyMeasurable
      (fun z => logDensity G (moll (kernel n) u) z - logDensity G u z)
      (((volume : Measure ℝ).prod G.μ).restrict (Icc c d ×ˢ ball o r))) :
    Tendsto (fun n => ∫⁻ z in Icc c d ×ˢ ball o r,
      ‖logDensity G (moll (kernel n) u) z - logDensity G u z‖ₑ ∂((volume : Measure ℝ).prod G.μ))
      atTop (𝓝 0) :=
  hw.log_energy_of_versions hc hd hi hu hm hcu hp hab ha hcd hb hr hrR hU
    (g := logDensity G u) (w := fun n => logDensity G (moll (kernel n) u))
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) hlog

end LiYau.FormData
