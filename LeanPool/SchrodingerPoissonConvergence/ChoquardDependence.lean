/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanSchrodingerPoissonDerivation. -/
module

public import LeanPool.SchrodingerPoissonConvergence.ChoquardMaximal

/-! # Continuous dependence along the maximal Choquard shot -/

@[expose] public section

namespace C19SchrodingerPoisson

open Set Filter Metric
open scoped Topology
noncomputable section

private def continuousShotNear (t₀ : ℝ) (x : ChoquardState) (t : ℝ) : Prop :=
  (∀ᶠ z : ChoquardState × ℝ in 𝓝 (x, t), z.2 ∈ choquardReachable z.1 t₀) ∧
    ContinuousAt (fun z : ChoquardState × ℝ => choquardMaximal z.1 t₀ z.2) (x, t)

private theorem local_flow_uniform (y : ChoquardState) :
    ∃ (R ε : ℝ), 0 < R ∧ 0 < ε ∧ ∀ s : ℝ,
      ∃ flow : ChoquardState × ℝ → ChoquardState,
        ContinuousOn flow (closedBall y R ×ˢ Icc (s - ε) (s + ε)) ∧
        ∀ z ∈ closedBall y R, flow (z, s) = z ∧ ∀ t ∈ Ioo (s - ε) (s + ε),
          HasDerivAt (fun r => flow (z, r)) (choquardField (flow (z, t))) t := by
  obtain ⟨ε, hε, a, R, L, K, hR, h⟩ := IsPicardLindelof.of_contDiffAt_one
    (choquard_field_smooth.contDiffAt (x := y))
  refine ⟨R, ε, by exact_mod_cast hR, hε, fun s => ?_⟩
  obtain ⟨flow, hflow, hC⟩ := (h s).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  refine ⟨flow, hC, fun z hz => ⟨(hflow z hz).1, fun t ht => ?_⟩⟩
  exact ((hflow z hz).2 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

private theorem fixed_time_of_continuousShotNear {x : ChoquardState} {t₀ s : ℝ}
    (h : continuousShotNear t₀ x s) :
    (∀ᶠ x' in 𝓝 x, s ∈ choquardReachable x' t₀) ∧
      ContinuousAt (fun x' => choquardMaximal x' t₀ s) x := by
  have hc : ContinuousAt (fun z : ChoquardState => (z, s)) x :=
    (continuous_id.prodMk continuous_const).continuousAt
  exact ⟨hc.eventually h.1, h.2.comp (f := fun z : ChoquardState => (z, s)) (x := x) hc⟩

private theorem continuousShotNear_of_restart {x y : ChoquardState} {t₀ s t R ε : ℝ}
    {flow : ChoquardState × ℝ → ChoquardState}
    (hε : 0 < ε) (ht : t ∈ Ioo (s - ε) (s + ε))
    (hReach : ∀ᶠ x' in 𝓝 x, s ∈ choquardReachable x' t₀)
    (hStart : ContinuousAt (fun x' => choquardMaximal x' t₀ s) x)
    (hy : choquardMaximal x t₀ s ∈ ball y R)
    (hFlow : ContinuousOn flow (closedBall y R ×ˢ Icc (s - ε) (s + ε)))
    (hODE : ∀ z ∈ closedBall y R, flow (z, s) = z ∧ ∀ r ∈ Ioo (s - ε) (s + ε),
      HasDerivAt (fun v => flow (z, v)) (choquardField (flow (z, r))) r) :
    continuousShotNear t₀ x t := by
  let entry := fun z : ChoquardState × ℝ => (choquardMaximal z.1 t₀ s, z.2)
  let U := ball y R ×ˢ Ioo (s - ε) (s + ε)
  have hU : IsOpen U := isOpen_ball.prod isOpen_Ioo
  have hEntry : ContinuousAt entry (x, t) :=
    (hStart.comp (f := (Prod.fst : ChoquardState × ℝ → ChoquardState)) (x := (x, t))
      continuous_fst.continuousAt).prodMk continuous_snd.continuousAt
  have hAt : entry (x, t) ∈ U := ⟨hy, ht⟩
  have hEntryNear : ∀ᶠ z in 𝓝 (x, t), entry z ∈ U := hEntry.eventually (hU.mem_nhds hAt)
  have hFst : ContinuousAt (Prod.fst : ChoquardState × ℝ → ChoquardState) (x, t) :=
    continuous_fst.continuousAt
  have hS : ∀ᶠ z : ChoquardState × ℝ in 𝓝 (x, t), s ∈ choquardReachable z.1 t₀ :=
    hFst.eventually hReach
  have hAgree : ∀ᶠ z : ChoquardState × ℝ in 𝓝 (x, t), z.2 ∈ choquardReachable z.1 t₀ ∧
      choquardMaximal z.1 t₀ z.2 = flow (entry z) := by
    filter_upwards [hEntryNear, hS] with z hz hs
    have hBall : choquardMaximal z.1 t₀ s ∈ closedBall y R := ball_subset_closedBall hz.1
    obtain ⟨hInit, hDeriv⟩ := hODE _ hBall
    have hRestart := choquard_maximal_restart hs
      (show s ∈ Ioo (s - ε) (s + ε) from ⟨by linarith, by linarith⟩) hInit.symm hDeriv
    exact ⟨hRestart.1 hz.2, hRestart.2 hz.2⟩
  have hSub : U ⊆ closedBall y R ×ˢ Icc (s - ε) (s + ε) :=
    prod_mono ball_subset_closedBall Ioo_subset_Icc_self
  have hc : ContinuousAt flow (entry (x, t)) :=
    (hFlow (entry (x, t)) (hSub hAt)).continuousAt (mem_of_superset (hU.mem_nhds hAt) hSub)
  refine ⟨hAgree.mono fun _ h => h.1, ?_⟩
  have hc' : ContinuousAt (fun z => flow (entry z)) (x, t) := hc.comp hEntry
  exact hc'.congr_of_eventuallyEq (hAgree.mono fun _ h => h.2)

/-- The graph of reachable initialized shots is locally open, and
    their values depend continuously on initial state and time all
    along their common existence interval. -/
theorem choquard_maximal_dependence {x : ChoquardState} {t₀ t : ℝ}
    (ht : t ∈ choquardReachable x t₀) :
    (∀ᶠ z : ChoquardState × ℝ in 𝓝 (x, t), z.2 ∈ choquardReachable z.1 t₀) ∧
      ContinuousAt (fun z : ChoquardState × ℝ => choquardMaximal z.1 t₀ z.2) (x, t) := by
  let D := choquardReachable x t₀
  let S : Set D := {s | continuousShotNear t₀ x s}
  let g := choquardMaximal x t₀
  let _ : PreconnectedSpace D := isPreconnected_iff_preconnectedSpace.mp
    (convex_iff_ordConnected.mpr (choquard_reachable_interval x t₀)).isPreconnected
  have hc : ∀ s ∈ D, ContinuousAt g s :=
    fun _ hs => (choquard_maximal_solves hs).continuousAt
  have hbase : continuousShotNear t₀ x t₀ := by
    obtain ⟨R, ε, hR, hε, h⟩ := local_flow_uniform x
    obtain ⟨flow, hF, hODE⟩ := h t₀
    have hInit : (fun z => choquardMaximal z t₀ t₀) = (id : ChoquardState → ChoquardState) :=
      funext fun z => choquard_maximal_initial z t₀
    refine continuousShotNear_of_restart hε ⟨by linarith, by linarith⟩
      (Eventually.of_forall fun z => choquard_reachable_initial z t₀) ?_ ?_ hF hODE
    · rw [hInit]
      exact continuous_id.continuousAt
    · rw [choquard_maximal_initial]
      exact mem_ball_self hR
  have hOpen : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro s hs
    obtain ⟨R, ε, hR, hε, h⟩ := local_flow_uniform (g s)
    obtain ⟨flow, hF, hODE⟩ := h s
    obtain ⟨hReach, hStart⟩ := fixed_time_of_continuousShotNear (show continuousShotNear t₀ x s
      from hs)
    have hn : Ioo ((s : ℝ) - ε) ((s : ℝ) + ε) ∈ 𝓝 (s : ℝ) := Ioo_mem_nhds (by linarith) (by
      linarith)
    have hn' : ∀ᶠ r : D in 𝓝 s, (r : ℝ) ∈ Ioo ((s : ℝ) - ε) ((s : ℝ) + ε) :=
      continuous_subtype_val.continuousAt.eventually hn
    exact hn'.mono fun r hr => continuousShotNear_of_restart hε hr hReach hStart
      (mem_ball_self hR) hF hODE
  have hClosed : IsClosed S := by
    apply isClosed_of_closure_subset
    intro r hr
    obtain ⟨R, ε, hR, hε, h⟩ := local_flow_uniform (g r)
    have hNear : ∀ᶠ s : D in 𝓝 r, (s : ℝ) ∈ Ioo ((r : ℝ) - ε) ((r : ℝ) + ε) := by
      exact continuous_subtype_val.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by
        linarith))
    have hBall : ∀ᶠ s : D in 𝓝 r, g s ∈ ball (g r) R :=
      ((hc r r.property).comp continuous_subtype_val.continuousAt).eventually (ball_mem_nhds _ hR)
    obtain ⟨s, hs, hns, hbs⟩ := ((mem_closure_iff_frequently.mp hr).and_eventually (hNear.and
      hBall)).exists
    obtain ⟨hReach, hStart⟩ := fixed_time_of_continuousShotNear (show continuousShotNear t₀ x s
      from hs)
    obtain ⟨flow, hF, hODE⟩ := h s
    exact continuousShotNear_of_restart hε
      (show (r : ℝ) ∈ Ioo ((s : ℝ) - ε) ((s : ℝ) + ε) from
        ⟨by linarith only [hns.2], by linarith only [hns.1]⟩)
      hReach hStart hbs hF hODE
  have hn : S.Nonempty := ⟨⟨t₀, choquard_reachable_initial x t₀⟩, hbase⟩
  have hAll := (isClopen_iff.mp (show IsClopen S from ⟨hClosed, hOpen⟩)).resolve_left hn.ne_empty
  have hMem : (⟨t, ht⟩ : D) ∈ S := by
    rw [hAll]
    exact mem_univ _
  exact hMem

end
end C19SchrodingerPoisson
