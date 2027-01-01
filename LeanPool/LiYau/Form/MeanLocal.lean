/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.MeanStep
public import LeanPool.LiYau.Form.MeanLimit

/-! # One local Harnack step for regular solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Real Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)
variable [LocallyCompactSpace X] [SecondCountableTopology X] [BorelSpace X]
  [μ.Regular] [SigmaFinite μ] (d : h.EnergyDominant)
variable {M N R C A δ c : ℝ} {p : ℝ → X → X → ℝ}
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
namespace Kernel
variable (K : h.Kernel p)
include K m
variable (hc : 1 ≤ c)
    (Dbl : ∀ (x : X) (r : ℝ), 0 < r → r ≤ R →
      μ (ball x (2 * r)) ≤ ENNReal.ofReal c * μ (ball x r))
    (hC : 0 ≤ C) (W : h.HasWBE d p R C) (hR : 0 < R)
include hc Dbl hC W hR
open ShortTimeKernel


variable {r a b s t : ℝ} {o x : X} {U : Set X} {f : ℝ → F} {v : ℝ → X → ℝ}

theorem wbe_mean_local (hr : 0 < r) (j : meanWidth hc hC * r ≤ R)
    (ht : r ^ 2 ≤ b - a) (u : b - a ≤ 3 * r ^ 2) (i : dist x o ≤ r)
    (q : D.SmoothPatch (Icc (a - r ^ 2 / 2) b) U f) (op : IsOpen U)
    (k : closedBall o (meanWidth hc hC * r) ⊆ U)
    (e : D.Matches U (f b) (v b)) (cx : ContinuousAt (v b) x)
    (e₀ : D.Matches U (f a) (v a)) (co : ContinuousAt (v a) o) :
    v a o ≤ meanCost hc hC * v b x := by
  have H := meanWidth_le hc hC
  have W4 : 4*r ≤ meanWidth hc hC*r := by gcongr
  obtain ⟨χ,g,Q,y,l,z⟩ := K.wbe_spatial_cut h d m hc Dbl hC W hR o hr (by linarith)
  obtain ⟨B,E⟩ := Q.multiplier h d
  have S : tsupport χ ⊆ U := y.trans (ball_subset_closedBall.trans
    ((closedBall_subset_closedBall (by linarith)).trans k))
  let G := fun w => χ w * v a w
  have E₀ : ⇑(B (D.j (f a))) =ᵐ[μ] G := by
    filter_upwards [E (D.j (f a)),(ae_restrict_iff' op.measurableSet).mp e₀] with w hw hw'
    unfold G
    by_cases hw₀ : w ∈ U
    · rw [hw,hw' hw₀]
    rw [hw,image_eq_zero_of_notMem_tsupport (mt (@S _) hw₀),zero_mul,zero_mul]
  have N : ∀ᵐ w ∂μ, 0 ≤ G w := by
    filter_upwards [E₀,E (D.j (f a)),(q.2 a ⟨by nlinarith,by nlinarith⟩).1] with w hw he hn
    rw [← hw,he]
    by_cases hw₀ : w ∈ U
    · exact mul_nonneg (Q.range w).1 (hn hw₀)
    rw [image_eq_zero_of_notMem_tsupport (mt (@S _) hw₀),zero_mul]
  have eq : v a o = G o := by simp [G,Q.one o (mem_ball_self (by positivity))]
  rw [eq]
  apply K.wbe_lower_trace h d m hc Dbl hC W hR ((Lp.memLp _).ae_eq E₀) N
    (Q.cont.continuousAt.mul co)
  filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < r^2/2)] with t hₜ
  have P := K.wbe_mean_step h d m hc Dbl hC W hR hr j ht u i q op k e cx Q y l z E
    (t:=a+t) (by linarith [hₜ.1]) (by linarith [hₜ.2])
  rw [add_sub_cancel_left,L2.inner_def] at P
  refine le_trans (le_of_eq (integral_congr_ae ?_)) P
  filter_upwards [E (K.row t o),K.row_ae hₜ.1 o,E₀,E (D.j (f a))] with w hw hy hg hw'
  simp only [RCLike.inner_apply,conj_trivial,hw,hy,← hg,hw']
  ring

theorem wbe_harnack_step (hr : 0 < r) (j : 2 * meanWidth hc hC * r ≤ R)
    (ht : r ^ 2 ≤ b - a) (u : b - a ≤ 3 * r ^ 2) (i : dist x o ≤ r)
    {vt : ℝ → X → ℝ}
    (q : D.LocalSol (Icc (a - r ^ 2 / 2) b ×ˢ closedBall o (2 * meanWidth hc hC * r)) v vt)
    (n : ∀ t ∈ Icc (a - r ^ 2 / 2) b, ∀ y ∈ closedBall o (2 * meanWidth hc hC * r), 0 ≤ v t y) :
    v a o ≤ meanCost hc hC * v b x := by
  let : ProperSpace X := h.intrinsic_proper d m
  have H := meanWidth_le hc hC
  have W4 : 4*r ≤ meanWidth hc hC*r := by gcongr
  have W8 : 8*r ≤ 2*meanWidth hc hC*r := by nlinarith
  have y : o ∈ closedBall o (2*meanWidth hc hC*r) := mem_closedBall_self (by linarith)
  have w : x ∈ closedBall o (2*meanWidth hc hC*r) := mem_closedBall.mpr (by linarith)
  have a₀ : a ∈ Icc (a-r^2/2) b := ⟨by nlinarith,by nlinarith⟩
  have b₀ := right_mem_Icc.mpr (a₀.1.trans a₀.2)
  obtain ⟨I,V,hi,hv,s,dv⟩ := q
  have j₁ : Icc (a-r^2/2) b ⊆ I := fun t h => (s (a:=(t,o)) ⟨h,y⟩).1
  have j₂ : closedBall o (2*meanWidth hc hC*r) ⊆ V := fun z h => (s (a:=(a,z)) ⟨a₀,h⟩).2
  obtain ⟨g,G⟩ := dv.2 (ball o (2*meanWidth hc hC*r)) isOpen_ball
    (isCompact_closedBall _ _ |>.of_isClosed_subset isClosed_closure closure_ball_subset_closedBall)
    (closure_ball_subset_closedBall.trans j₂)
  obtain ⟨f,Q,E⟩ :=
    G.patch hi isOpen_ball j₁ (fun t ht y hy => n t ht y (ball_subset_closedBall hy))
  have C₀ (t : ℝ) (ht : t ∈ Icc (a-r^2/2) b) (z : X) (hz : z ∈ closedBall o (2*meanWidth hc hC*r)) :
      ContinuousAt (v t) z :=
    (dv.cont.1.continuousAt ((hi.prod hv).mem_nhds (x:=(t,z)) ⟨j₁ ht,j₂ hz⟩)).comp
      ((continuous_const.prodMk continuous_id).continuousAt)
  exact K.wbe_mean_local h d m hc Dbl hC W hR hr (by nlinarith) ht u i Q isOpen_ball
    (by intro z hz; exact mem_ball.mpr (by nlinarith [mem_closedBall.mp hz])) (E b b₀) (C₀ b b₀ x w)
    (E a a₀) (C₀ a a₀ o y)

end Kernel
end
end LiYau.FormData.IsDirichlet
