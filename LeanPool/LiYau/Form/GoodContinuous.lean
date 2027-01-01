/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.GoodVersion
public import LeanPool.LiYau.Form.GlobalTrace
public import LeanPool.LiYau.PositiveReg

/-! # Joint continuity of the version obtained from good slices -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)
variable (m : h.Intrinsic d) [CompleteSpace X] [μ.IsOpenPosMeasure]
  {p : ℝ → X → X → ℝ} (K : h.Kernel p) {s t a b c A Λ δ : ℝ} {S : Set ℝ}
  {v : ℝ → X → ℝ} {E : Set X}
namespace Kernel
include K m

variable {I : Set ℝ}

theorem GoodTimes.continuous (G : GoodTimes μ p I v S)
    (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : h.HasLY d p A Λ δ)
    (hi : IsOpen I) (hc : OrdConnected I) :
    ContinuousOn (fun q : ℝ × X => G.version hi q.1 q.2) (I ×ˢ univ) := by
  let : GeodesicSpace X := h.intrinsic_geodesic d m
  let : ProperSpace X := h.intrinsic_proper d m
  let H := K.entropyOfLY h d m hδ L
  have l : H.LY A Λ δ := (K.intrinsicHeat_LY_iff h d m A Λ δ).mpr L
  have e (r : ℝ) (hr : 0 < r) : H.p r = p r := K.intrinsicHeat_pos_eq h d m hr
  rintro ⟨t,x⟩ ⟨ht,_⟩
  apply ContinuousAt.continuousWithinAt
  obtain ⟨a,i,j⟩ := G.earlier hi ht
  have E : ∀ᶠ c in 𝓝[>] t, c ∈ I := mem_nhdsWithin_of_mem_nhds (hi.mem_nhds ht)
  obtain ⟨c,k,r⟩ := (E.and self_mem_nhdsWithin).exists
  have ht0 := sub_pos.mpr j
  obtain ⟨u,w,z,hu,hut,htw,hwz,hzc,M,B⟩ := H.dom hA hΛ hδ
    (thetaA_spec hA).1 (thetaA_spec hA).2.1 (thetaA_spec hA).2.2 l ht0
    (sub_lt_sub_right (show t < c from r) a) x
  have hZ := (ht0.trans htw).trans hwz
  have hI : Integrable (fun y => H.p z x y * v a y) μ := by
    rw [e z hZ]
    have b : z+a ∈ I := hc.out (G.sub i) k ⟨by linarith,by linarith⟩
    simpa using G.moment a i (z+a) b (by linarith) x
  have P : ∀ᶠ q : ℝ × X in 𝓝 (t,x), q.1-a ∈ Ioo u w ∧ q.2 ∈ ball x 1 :=
    ((continuousAt_fst.sub continuousAt_const).eventually (Ioo_mem_nhds hut htw)).and
      (continuousAt_snd.eventually (ball_mem_nhds _ one_pos))
  have C : ContinuousAt (fun q : ℝ × X => ∫ y, H.p (q.1-a) q.2 y * v a y ∂μ) (t,x) := by
    refine continuousAt_of_dominated (bound := fun y => M * (H.p z x y * v a y))
      ?_ ?_ (hI.const_mul M) ?_
    · filter_upwards [P] with q hq
      exact (H.p_cont (hu.trans hq.1.1) q.2).measurable.aestronglyMeasurable.mul
        (G.slice a i).1.aestronglyMeasurable
    · filter_upwards [P] with q hq
      filter_upwards [(G.slice a i).2] with y hy
      rw [Real.norm_of_nonneg (mul_nonneg (H.pos _ (hu.trans hq.1.1) q.2 y).le hy.le),← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (B _ (Ioo_subset_Icc_self hq.1) _ (ball_subset_closedBall hq.2) y).1 hy.le
    · refine Eventually.of_forall fun y => ?_
      have n : Ioi (0 : ℝ) ×ˢ (univ : Set (X × X)) ∈ 𝓝 ((t-a,x,y) : ℝ × X × X) :=
        prod_mem_nhds (Ioi_mem_nhds ht0) univ_mem
      have f : ContinuousAt (fun q : ℝ × X => (q.1-a,q.2,y)) (t,x) := by fun_prop
      exact (ContinuousAt.comp (x := (t,x)) (f := fun q : ℝ × X => (q.1-a,q.2,y))
        (H.cont.continuousAt n) f).mul continuousAt_const
  apply C.congr
  filter_upwards [P,continuousAt_fst.eventually (hi.mem_nhds ht)] with q hq hq'
  have r := hu.trans hq.1.1
  rw [e _ r,G.version_eq h K hi i hq' (sub_pos.mp r)]
end Kernel
end
end LiYau.FormData.IsDirichlet
