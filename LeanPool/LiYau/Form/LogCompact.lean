/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LogLimit

/-! # Logarithmic energy on arbitrary compact subsets of a cylinder -/

@[expose] public section

open MeasureTheory Set Filter Topology Metric

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ]
  {D : FormData G.μ F} {u : ℝ → X → ℝ} {a b : ℝ} {o : X} {r R : ℝ}

lemma Weak.log_integrable_version (hw : D.Weak (Ioo a b) (ball o R) u)
    (hc : Compatible G D) (hd : D.IsDirichlet)
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Ioo a b ×ˢ ball o R))
    (hp : ∀ t ∈ Ioo a b, ∀ x ∈ ball o R, 0 < u t x)
    {c d : ℝ} (hj : Icc c d ⊆ Ioo a b) (hr : 0 < r) (hrR : r < R)
    {g : ℝ × X → ℝ} (hg : LogVersion G (Icc c d) (ball o r) u g)
    (hm : Measurable g) :
    IntegrableOn g (Icc c d ×ˢ ball o r) ((volume : Measure ℝ).prod G.μ) := by
  let V := ball o ((r+R)/2)
  have hv : V ⊆ ball o R := ball_subset_ball (by linarith)
  have hvc : IsCompact (closure V) := (isCompact_closedBall _ _).of_isClosed_subset
    isClosed_closure closure_ball_subset_closedBall
  obtain ⟨f,hf,_⟩ := hw.2 _ isCompact_Icc ordConnected_Icc hj V isOpen_ball hvc
    (closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith)))
  have hℓ : 0 < (R-r)/4 := by linarith
  have hs : tsupport (cutoff o r ((R-r)/4)) ⊆ V :=
    (tsupport_cutoff hr hℓ).trans (closedBall_subset_ball (by linarith))
  have hsub : Icc c d ×ˢ closedBall o r ⊆ Ioo a b ×ˢ ball o R :=
    prod_mono hj (closedBall_subset_ball hrR)
  have hcont : ContinuousOn (fun z : ℝ × X => (u z.1 z.2)⁻¹^2) (Icc c d ×ˢ closedBall o r) :=
    ((hcu.mono hsub).inv₀ (fun z h => (hp _ (hsub h).1 _ (hsub h).2).ne')).pow 2
  obtain ⟨B,hB⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall o r)).exists_bound_of_continuousOn hcont
  refine ⟨hm.aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_eNorm, ← Measure.prod_restrict,
    lintegral_prod _ hm.aestronglyMeasurable.eNorm]
  have hi := (square_int hf.1).const_mul |B|
  refine lt_of_le_of_lt (b := ∫⁻ t, ENNReal.ofReal (|B| * ‖f t‖^2)) ?_
    ((hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun t => by positivity)).mp hi.2)
  refine le_trans (b := ∫⁻ t in Icc c d, ENNReal.ofReal (|B| * ‖f t‖^2)) ?_
    (lintegral_mono' Measure.restrict_le_self le_rfl)
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc,ae_restrict_of_ae hf.2,hg] with t ht he hgt
  have hlog := hc.local_log hd (V := ball o r) (U := V) isOpen_ball isOpen_ball
    (cutoff_lip hℓ) hs (cutoff_mem hℓ) (fun _ h => cutoff_one h) (u := u t)
    (hcu.comp (f := fun x => (t,x)) (by fun_prop) (fun _ h => ⟨hj ht,hv h⟩))
    (fun x hx => hp t (hj ht) x (hv hx))
    ((ae_restrict_iff' isOpen_ball.measurableSet).mpr (he ht))
  have hΓ := (hc.1 (f t) _ EventuallyEq.rfl).2
  calc
    _ ≤ ∫⁻ x in ball o r, ENNReal.ofReal (|B| * G.Γ (D.j (f t)) x) ∂G.μ := by
      apply lintegral_mono_ae
      filter_upwards [hlog,ae_restrict_mem isOpen_ball.measurableSet,hgt] with x hx h hg'
      rw [hg']
      change ‖G.Γ (fun z => Real.log (u t z)) x‖ₑ ≤ _
      rw [Real.eNorm_eq_ofReal (G.Γ_nonneg _ _),hx]
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_right _ (G.Γ_nonneg _ _)
      exact (le_abs_self _).trans ((hB (t,x) ⟨ht,ball_subset_closedBall h⟩).trans (le_abs_self _))
    _ ≤ ∫⁻ x, ENNReal.ofReal (|B| * G.Γ (D.j (f t)) x) ∂G.μ :=
      lintegral_mono' Measure.restrict_le_self le_rfl
    _ ≤ _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hΓ.1.const_mul _)
        (Eventually.of_forall fun _ => mul_nonneg (abs_nonneg _) (G.Γ_nonneg _ _)),
        integral_const_mul,← hΓ.2,hd.graph]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_left (sq_nonneg _)) (abs_nonneg _))

lemma Weak.log_integrable (hw : D.Weak (Ioo a b) (ball o R) u)
    (hc : Compatible G D) (hd : D.IsDirichlet)
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Ioo a b ×ˢ ball o R))
    (hp : ∀ t ∈ Ioo a b, ∀ x ∈ ball o R, 0 < u t x)
    {c d : ℝ} (hj : Icc c d ⊆ Ioo a b) (hr : 0 < r) (hrR : r < R)
    (hm : Measurable (logDensity G u)) :
    IntegrableOn (logDensity G u) (Icc c d ×ˢ ball o r) ((volume : Measure ℝ).prod G.μ) :=
  hw.log_integrable_version hc hd hcu hp hj hr hrR (g := logDensity G u)
    (ae_of_all _ fun _ => ae_of_all _ fun _ => rfl) hm

/-- The two energy conclusions of WeakSolData.mollify on every compact
subset, assuming joint measurability of the chosen versions. -/
theorem Weak.log_energy_compact (hw : D.Weak (Ioo a b) (ball o R) u)
    (hc : Compatible G D) (hd : D.IsDirichlet)
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Ioo a b ×ˢ ball o R))
    (hp : ∀ t ∈ Ioo a b, ∀ x ∈ ball o R, 0 < u t x)
    (hu : Measurable (fun z : ℝ × X => u z.1 z.2))
    (hm : Measurable (logDensity G u))
    (hn : ∀ n, Measurable (logDensity G (moll (kernel n) u)))
    {K : Set (ℝ × X)} (hK : K ⊆ Ioo a b ×ˢ ball o R) (hk : IsCompact K) :
    IntegrableOn (logDensity G u) K ((volume : Measure ℝ).prod G.μ) ∧
    Tendsto (fun n => ∫⁻ z in K,
      ‖logDensity G (moll (kernel n) u) z - logDensity G u z‖ₑ ∂((volume : Measure ℝ).prod G.μ))
      atTop (𝓝 0) := by
  rcases K.eq_empty_or_nonempty with h | h
  · subst K
    simp [integrableOn_empty]
  obtain ⟨p,hp',hmin⟩ := hk.exists_isMinOn h continuous_fst.continuousOn
  obtain ⟨q,hq,hmax⟩ := hk.exists_isMaxOn h continuous_fst.continuousOn
  obtain ⟨z,hz,hdis⟩ := hk.exists_isMaxOn h
    (show Continuous (fun z : ℝ × X => dist z.2 o) by fun_prop).continuousOn
  obtain ⟨r,hr,hrR⟩ := exists_between (mem_ball.mp (hK hz).2)
  obtain ⟨ρ,hρ,hρR⟩ := exists_between hrR
  obtain ⟨s,hs,hs'⟩ := exists_between (hK hp').1.1
  obtain ⟨t,ht,ht'⟩ := exists_between (hK hq).1.2
  have hr' : 0 < r := dist_nonneg.trans_lt hr
  have hsub : K ⊆ Icc p.1 q.1 ×ˢ ball o r := fun y hy =>
    ⟨⟨hmin hy,hmax hy⟩,mem_ball.mpr (lt_of_le_of_lt (hdis hy) hr)⟩
  have hj : Icc p.1 q.1 ⊆ Ioo a b :=
    Icc_subset_Ioo (hK hp').1.1 (hK hq).1.2
  refine ⟨(hw.log_integrable hc hd hcu hp hj hr' hrR hm).mono_set hsub,?_⟩
  have hlim := hw.log_energy hc hd isOpen_Ioo isOpen_ball
    (fun x => (hu.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable)
    hcu hp (Icc_subset_Ioo hs ht') hs' (show p.1 ≤ q.1 from hmin hq) ht hr' hρ
    (closedBall_subset_ball hρR)
    (Eventually.of_forall fun n => ((hn n).sub hm).aestronglyMeasurable)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => bot_le) (fun _ => lintegral_mono' (Measure.restrict_mono hsub le_rfl) le_rfl)

end LiYau.FormData
