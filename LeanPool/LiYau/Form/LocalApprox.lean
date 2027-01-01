/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.Caloric

/-! # A single scalar approximation sequence for every interior cylinder -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [ProperSpace X] [SecondCountableTopology X] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [CompleteSpace F] {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ]
  {D : FormData G.μ F} {u : ℝ → X → ℝ} {a b : ℝ} {o : X} {R : ℝ} {S : SolClass X}

theorem Weak.moll_cylinder (hw : D.Weak (Ioo a b) (ball o R) u)
    (hc : Compatible G D) (hd : D.IsDirichlet) (hrg : D.AcceptsRegular S)
    (hm : Measurable (fun z : ℝ × X => u z.1 z.2))
    (hcu : ContinuousOn (fun z : ℝ × X => u z.1 z.2) (Ioo a b ×ˢ ball o R))
    (s : ℝ) (z : X) (r : ℝ) (hr : 0 < r) (hs : cyl s z r ⊆ Ioo a b ×ˢ ball o R) :
    ∀ᶠ n in atTop, S.Sol (cyl s z r) (moll (kernel n) u) (moll (deriv (kernel n)) u) := by
  have ht := (hs (show (s-r^2,z) ∈ cyl s z r from
    ⟨⟨le_rfl,by dsimp; nlinarith⟩,mem_closedBall_self hr.le⟩)).1.1
  have ht' := (hs (mem_cyl_self hr.le)).1.2
  obtain ⟨c,hac,hcs⟩ := exists_between (show a < s-r^2 from ht)
  obtain ⟨d,hsd,hdb⟩ := exists_between (show s < b from ht')
  obtain ⟨c',ha',hc'⟩ := exists_between hac
  obtain ⟨d',hd',hb'⟩ := exists_between hdb
  obtain ⟨y,hy,hmax⟩ := (isCompact_closedBall z r).exists_isMaxOn
    ⟨z,mem_closedBall_self hr.le⟩ (continuous_id.dist (continuous_const (y := o))).continuousOn
  have hy' := (hs (show (s,y) ∈ cyl s z r from ⟨⟨by dsimp; nlinarith,le_rfl⟩,hy⟩)).2
  obtain ⟨ρ,hρ,hρR⟩ := exists_between (show dist y o < R from hy')
  have hk :=
    (isCompact_closedBall o ρ).of_isClosed_subset isClosed_closure closure_ball_subset_closedBall
  filter_upwards [hw.moll_interior hm hcu c' d' c d (Icc_subset_Ioo ha' hb') hc' hd'
    _ isOpen_ball hk (closure_ball_subset_closedBall.trans (closedBall_subset_ball hρR))] with n hn
  let w := fun k => moll (iteratedDeriv k (kernel n)) u
  have hreg : D.RegularOn (Ioo c d) (ball o ρ) (w 0) (w 1) := by
    refine ⟨(hn 0).1,⟨w,rfl,rfl,fun k => (hn k).2.2⟩,?_⟩
    intro χ L hl hk' hχ
    obtain ⟨g,hg,hg'⟩ := (hn 0).2.1.lipschitz_cutoff hc hd isOpen_ball hl hk' hχ
    exact ⟨g,hg.contDiffOn,hg'⟩
  have hsub : cyl s z r ⊆ Ioo c d ×ˢ ball o ρ := fun p hp =>
    ⟨⟨hcs.trans_le hp.1.1,hp.1.2.trans_lt hsd⟩,mem_ball.mpr ((hmax hp.2).trans_lt hρ)⟩
  simpa only [w,iteratedDeriv_zero,iteratedDeriv_one] using hrg isOpen_Ioo isOpen_ball hreg _ hsub

end LiYau.FormData
