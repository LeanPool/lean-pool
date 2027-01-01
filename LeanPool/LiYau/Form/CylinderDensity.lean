/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.LogVersions

/-! # A single measurable log energy on the whole open cylinder -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ]
  {D : FormData G.μ F} {u : ℝ → X → ℝ} {a b : ℝ} {o : X} {R : ℝ}

theorem Weak.cylinder_density (hw : D.Weak (Ioo a b) (ball o R) u)
    (hc : Compatible G D) (hd : D.IsDirichlet) (hΓ : ∀ a : F, Measurable (G.Γ (D.j a)))
    (hu : Measurable (fun z : ℝ × X => u z.1 z.2))
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Ioo a b ×ˢ ball o R))
    (hp : ∀ t ∈ Ioo a b, ∀ x ∈ ball o R, 0 < u t x) :
    ∃ g : ℝ × X → ℝ, Measurable g ∧ LogVersion G (Ioo a b) (ball o R) u g ∧
      ∀ K ⊆ Ioo a b ×ˢ ball o R, IsCompact K →
        IntegrableOn g K ((volume : Measure ℝ).prod G.μ) := by
  let d := fun n : ℕ => 1/((n:ℝ)+1)
  have h (n : ℕ) : ∃ g : ℝ × X → ℝ, Measurable g ∧
      ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂G.μ,
        t ∈ Icc (a+d n) (b-d n) → x ∈ ball o (R-d n) → g (t,x) = logDensity G u (t,x) := by
    have hn : 0 < d n := by unfold d; positivity
    by_cases hh : a+d n ≤ b-d n ∧ 0 < R-d n
    · obtain ⟨g,_,mg,_,hg,_⟩ := hw.log_versions hc hd hΓ hu hcu hp
        (by linarith : a < a+d n) hh.1 (by linarith) hh.2 (by linarith)
      refine ⟨g,mg,?_⟩
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hg] with t ht
      by_cases h' : t ∈ Icc (a+d n) (b-d n)
      · exact ((ae_restrict_iff' measurableSet_ball).mp (ht h')).mono fun _ h _ => h
      exact ae_of_all _ fun _ h => (h' h).elim
    exact ⟨fun _ => 0,measurable_const,ae_of_all _ fun _ => ae_of_all _ fun _ ht hx =>
      (hh ⟨ht.1.trans ht.2,dist_nonneg.trans_lt (mem_ball.mp hx)⟩).elim⟩
  choose v mv hv using h
  let g := fun q => liminf (fun n => v n q) atTop
  have mg : Measurable g := Measurable.liminf mv
  have hg : LogVersion G (Ioo a b) (ball o R) u g := by
    have hlim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (ae_all_iff.mpr hv)] with t ht htv
    filter_upwards [ae_restrict_mem measurableSet_ball,
      ae_restrict_of_ae (ae_all_iff.mpr htv)] with x hx hxv
    apply Tendsto.liminf_eq
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hlim.eventually (gt_mem_nhds (sub_pos.mpr ht.1)),
      hlim.eventually (gt_mem_nhds (sub_pos.mpr ht.2)),
      hlim.eventually (gt_mem_nhds (sub_pos.mpr (mem_ball.mp hx)))] with n h₁ h₂ h₃
    exact (hxv n ⟨by linarith,by linarith⟩ (mem_ball.mpr (by linarith))).symm
  refine ⟨g,mg,hg,?_⟩
  intro K hK hk
  rcases K.eq_empty_or_nonempty with h' | h'
  · subst K; simp
  obtain ⟨p,hp',hmin⟩ := hk.exists_isMinOn h' continuous_fst.continuousOn
  obtain ⟨q,hq,hmax⟩ := hk.exists_isMaxOn h' continuous_fst.continuousOn
  obtain ⟨z,hz,hdis⟩ := hk.exists_isMaxOn h'
    (show Continuous (fun z : ℝ × X => dist z.2 o) by fun_prop).continuousOn
  obtain ⟨r,hr,hrR⟩ := exists_between (mem_ball.mp (hK hz).2)
  have hj := Icc_subset_Ioo (hK hp').1.1 (hK hq).1.2
  have hv' : LogVersion G (Icc p.1 q.1) (ball o r) u g :=
    (ae_restrict_of_ae_restrict_of_subset hj hg).mono fun _ he =>
      ae_restrict_of_ae_restrict_of_subset (ball_subset_ball hrR.le) he
  exact (hw.log_integrable_version hc hd hcu hp hj (dist_nonneg.trans_lt hr) hrR hv' mg).mono_set
    (fun y hy => ⟨⟨hmin hy,hmax hy⟩,mem_ball.mpr ((hdis hy).trans_lt hr)⟩)

end LiYau.FormData
