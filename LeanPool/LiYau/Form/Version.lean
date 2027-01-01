/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Oscillation
public import LeanPool.LiYau.Form.Strip
public import LeanPool.LiYau.PHIWeak

/-! # Positive continuous versions on open sets and cylinders -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [BorelSpace X] [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]
  [μ.IsOpenPosMeasure] [LocallyCompactSpace X]
  {I : Set ℝ} {U : Set X} {u : ℝ → X → ℝ} {r₀ C : ℝ}

/-- The representative is itself a solution of the integrated equation. -/
theorem Weak.positive_version (hd : D.IsDirichlet) (hphi : D.WeakPHI r₀ C)
    (hr₀ : 0 < r₀) (hC : 0 < C) (hi : IsOpen I) (hu : IsOpen U)
    (hw : D.Weak I U u) (hp : Positive μ (I ×ˢ U) u) :
    ∃ v : ℝ → X → ℝ, D.Weak I U v ∧
      ContinuousOn (fun y : ℝ × X => v y.1 y.2) (I ×ˢ U) ∧
      (∀ᵐ y ∂((volume : Measure ℝ).prod μ).restrict (I ×ˢ U), u y.1 y.2 = v y.1 y.2) ∧
      ∀ y ∈ I ×ˢ U, 0 < v y.1 y.2 := by
  classical
  obtain ⟨v,hv,he⟩ := hw.continuous_version hd hphi hr₀ hC hi hu
    (hp.mono fun y hy h => (hy h).le)
  have he' := (ae_restrict_iff' (hi.prod hu).measurableSet).mp he
  have hw' : D.Weak I U v := hw.congr (by
    convert hv.measurable_piecewise (continuousOn_const (c := (0:ℝ)))
      (hi.prod hu).measurableSet using 1
    ext q
    by_cases h : q ∈ I ×ˢ U <;> simp [Set.piecewise,h]) he'
  refine ⟨v,hw',hv,he,?_⟩
  intro x hx
  obtain ⟨r,hr,hm,ht⟩ := windows (hi.prod hu) hx hr₀ (1/2) (by constructor <;> norm_num)
  let s := x.1+1/2*r^2
  let m := (volume : Measure ℝ).prod μ
  have ho : IsOpen (early s x.2 r) := isOpen_Ioo.prod isOpen_ball
  have hl : IsOpen (late s x.2 r) := isOpen_Ioo.prod isOpen_ball
  have hn : (early s x.2 r).Nonempty :=
    ⟨(s-5*r^2/2,x.2),⟨by dsimp; nlinarith,by dsimp; nlinarith⟩,mem_ball_self hr⟩
  have : NeZero (m.restrict (early s x.2 r)) :=
    ⟨mt Measure.restrict_eq_zero.mp (ho.measure_pos m hn).ne'⟩
  have hp' : Positive μ (I ×ˢ U) v := by
    filter_upwards [hp,he'] with y hy hy' h
    exact (hy' h) ▸ hy h
  have hc := hphi s x.2 r hr hm hi hu ht hw' (hp'.mono fun y hy h => (hy (ht h)).le)
  have ha := (windows_sub s x.2 hr).1.trans ht
  have hb := (windows_sub s x.2 hr).2.trans ht
  obtain ⟨q,hq,hq'⟩ := ((ae_restrict_mem (μ := m) ho.measurableSet).and
    (ae_restrict_of_ae hp')).exists
  have h := le_of_ae_ae m ho hl (hv.mono ha) (hv.mono hb) hc q hq x
    ⟨⟨by unfold s; nlinarith,by unfold s; nlinarith⟩,mem_ball_self hr⟩
  exact pos_of_mul_pos_right ((hq' (ha hq)).trans_le h) hC.le

theorem Cylinder.version (hd : D.IsDirichlet) (hphi : D.WeakPHI r₀ C)
    (hr₀ : 0 < r₀) (hC : 0 < C) {s R : ℝ} {z : X} (hw : D.Cylinder s z R u) :
    ∃ v : ℝ → X → ℝ,
      (∀ᵐ p ∂((volume : Measure ℝ).prod μ).restrict (ocyl s z R), v p.1 p.2 = u p.1 p.2) ∧
      ContinuousOn (fun q : ℝ × X => v q.1 q.2) (ocyl s z R) ∧
      ∀ q ∈ ocyl s z R, 0 < v q.1 q.2 := by
  obtain ⟨hp,I,U,_,_,hs,hw'⟩ := hw
  have sub : ocyl s z R ⊆ cyl s z R := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  by_cases hn : (ocyl s z R).Nonempty
  · obtain ⟨q,hq⟩ := hn
    have h := hw'.restrict (isOpen_Ioo (a := s-R^2) (b := s)) (isOpen_ball (x := z) (ε := R))
      (fun t ht => (hs (sub (show (t,q.2) ∈ ocyl s z R from ⟨ht,hq.2⟩))).1)
      (fun y hy => (hs (sub (show (q.1,y) ∈ ocyl s z R from ⟨hq.1,hy⟩))).2)
    obtain ⟨v,_,hv,he,hpos⟩ := h.positive_version hd hphi hr₀ hC isOpen_Ioo isOpen_ball
      (hp.mono fun y hy h' => hy (sub h'))
    exact ⟨v,he.mono fun _ hy => hy.symm,hv,hpos⟩
  rw [not_nonempty_iff_eq_empty.mp hn]
  exact ⟨u,ae_of_all _ fun _ => rfl,continuousOn_empty _,by simp⟩

end LiYau.FormData
