/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PositiveMoll
public import LeanPool.LiYau.Form.Subsequence
public import LeanPool.LiYau.Form.Harnack

/-! # From regular PHI to weak PHI via local elliptic regularity -/

@[expose] public section

open MeasureTheory Set Metric Filter Topology

namespace LiYau.FormData

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [ProperSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {G : EnergyStructure X} [IsLocallyFiniteMeasure G.μ] [G.μ.IsOpenPosMeasure]
  {D : FormData G.μ F} {S : SolClass X} {r₀ C : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [ProperSpace X] in
/-- The two comparison points lie in the appropriate windows of a strictly
smaller cylinder. Its closed time interval eventually fits the mollifications. -/
private lemma shrink {s r : ℝ} {z : X} (hr : 0 < r) {q q' : ℝ × X}
    (hq : q ∈ early s z r) (hq' : q' ∈ late s z r) :
    ∃ t ρ : ℝ, 0 < ρ ∧ ρ < r ∧ q ∈ early t z ρ ∧ q' ∈ Icc (t-ρ^2) t ×ˢ ball z ρ ∧
      ∀ᶠ n in atTop, Icc (t-4*ρ^2) t ×ˢ closedBall z (2*ρ) ⊆
        trimmed (s-(2*r)^2) s n ×ˢ ball z (2*r) := by
  obtain ⟨⟨hτ1, hτ2⟩, hy⟩ := hq
  obtain ⟨⟨hτ1', hτ2'⟩, hy'⟩ := hq'
  rw [mem_ball] at hy hy'
  have hd : dist q.2 z ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := q.2) (y := z)]
  have hd' : dist q'.2 z ^ 2 < r ^ 2 := by nlinarith [dist_nonneg (x := q'.2) (y := z)]
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = min (min (q.1 - (s - 3 * r ^ 2)) (s - q'.1))
      (min (r ^ 2 - dist q.2 z ^ 2) (r ^ 2 - dist q'.2 z ^ 2)) := ⟨_, rfl⟩
  have hε1 : ε ≤ q.1 - (s - 3 * r ^ 2) := hε ▸ (min_le_left _ _).trans (min_le_left _ _)
  have hε2 : ε ≤ s - q'.1 := hε ▸ (min_le_left _ _).trans (min_le_right _ _)
  have hε3 : ε ≤ r ^ 2 - dist q.2 z ^ 2 := hε ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hε4 : ε ≤ r ^ 2 - dist q'.2 z ^ 2 := hε ▸ (min_le_right _ _).trans (min_le_right _ _)
  have hε0 : 0 < ε := by
    rw [hε]; refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_) <;> linarith
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = Real.sqrt (r ^ 2 - ε / 2) := ⟨_, rfl⟩
  have hρ2 : ρ ^ 2 = r ^ 2 - ε / 2 := by rw [hρ]; exact Real.sq_sqrt (by nlinarith)
  have hρ0 : 0 < ρ := by rw [hρ]; exact Real.sqrt_pos.2 (by nlinarith)
  have hρr : ρ < r := by nlinarith
  have hyρ : dist q.2 z < ρ := by nlinarith [dist_nonneg (x := q.2) (y := z)]
  have hyρ' : dist q'.2 z < ρ := by nlinarith [dist_nonneg (x := q'.2) (y := z)]
  refine ⟨s-ε,ρ,hρ0,hρr,⟨⟨by nlinarith,by nlinarith⟩,hyρ⟩,
    ⟨⟨by nlinarith,by linarith⟩,hyρ'⟩,?_⟩
  filter_upwards [radius_limit.eventually (gt_mem_nhds hε0)] with n hn
  rintro p ⟨⟨ht,ht'⟩,hx⟩
  exact ⟨⟨by nlinarith,by linarith⟩,closedBall_subset_ball (by linarith) hx⟩

/-- No continuous version of the input solution is assumed. The regular
comparison constant and range of radii are preserved. -/
theorem weakPHI_of_regular (hc : Compatible G D) (hd : D.IsDirichlet)
    (hel : D.EllipticContinuity) (hrg : D.AcceptsRegular S) (hphi : S.PHI r₀ C) :
    D.WeakPHI r₀ C := by
  intro s z r hr hm I U u _ _ hsub hw hp
  let a := s-(2*r)^2
  have ht : Icc a s ⊆ I := fun t h => (hsub
    (show (t,z) ∈ cyl s z (2*r) from ⟨h,mem_closedBall_self (by positivity)⟩)).1
  have hx : closedBall z (2*r) ⊆ U := fun x h => (hsub
    (show (s,x) ∈ cyl s z (2*r) from ⟨⟨by dsimp; nlinarith,le_rfl⟩,h⟩)).2
  have hk := (isCompact_closedBall z (2*r)).of_isClosed_subset isClosed_closure
    closure_ball_subset_closedBall
  obtain ⟨f,hf,he⟩ := hw.2 _ isCompact_Icc ordConnected_Icc ht _ isOpen_ball hk
    (closure_ball_subset_closedBall.trans hx)
  choose v vt hreg hv using fun n => he.regular_mollification hc hd hel (by positivity) hf.1 n
  have hw' := hw.restrict isOpen_Ioo isOpen_ball (Ioo_subset_Icc_self.trans ht)
    (ball_subset_closedBall.trans hx)
  obtain ⟨p,hp',hlim⟩ := hf.subsequence hd isOpen_ball hw' (fun n => (hreg n).1) hv
  have hnn : ∀ᵐ q ∂(volume : Measure ℝ).prod G.μ,
      q ∈ Icc a s ×ˢ ball z (2*r) → 0 ≤ u q.1 q.2 :=
    hp.mono fun q h hq => h ⟨hq.1,ball_subset_closedBall hq.2⟩
  filter_upwards [ae_restrict_of_ae hlim,ae_restrict_mem
    (show IsOpen (early s z r) from isOpen_Ioo.prod isOpen_ball).measurableSet] with q hq h₁
  filter_upwards [ae_restrict_of_ae hlim,ae_restrict_mem
    (show IsOpen (late s z r) from isOpen_Ioo.prod isOpen_ball).measurableSet] with q' hq' h₂
  obtain ⟨t,ρ,hρ,hρr,h₃,h₄,hfit⟩ := shrink hr h₁ h₂
  have hb : ball z r ⊆ ball z (2*r) := ball_subset_ball (by linarith)
  have hq₁ := hq ⟨⟨by unfold a; nlinarith [h₁.1.1],by nlinarith [h₁.1.2]⟩,hb h₁.2⟩
  have hq₂ := hq' ⟨⟨by unfold a; nlinarith [h₂.1.1],h₂.1.2⟩,hb h₂.2⟩
  refine le_of_tendsto_of_tendsto hq₁ (hq₂.const_mul C) ?_
  filter_upwards [hp'.tendsto_atTop.eventually hfit] with i hi
  have hsol := hrg (show IsOpen (trimmed a s (p i)) from isOpen_Ioo) isOpen_ball (hreg (p i)) _ hi
  exact hphi t z ρ hρ (hρr.le.trans hm) _ _ hsol
    (fun y hy => hf.nonneg_moll hnn (hreg (p i)) (hv (p i)) (hi hy).1 (hi hy).2)
    q ⟨Ioo_subset_Icc_self h₃.1,h₃.2⟩ q' h₄

end LiYau.FormData
