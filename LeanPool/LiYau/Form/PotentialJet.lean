/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.JetWindow

/-! # Smoothness of finite heat potentials for arbitrary initial measures -/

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


/-- The potential formed by integrating the specified time derivative of the kernel. -/
def potentialJet (p : ℝ → X → X → ℝ) (ν : Measure X) (k : ℕ) (t : ℝ) (x : X) :=
  ∫ y, iteratedDeriv k (fun u => p u x y) t ∂ν

include K m

theorem potential_jet_regular (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) {ν : Measure X} {T : ℝ}
    (i : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (p t x) ν) (k : ℕ) {t : ℝ} (ht : t ∈ Ioo 0 T) (x : X) :
    Integrable (fun y => iteratedDeriv k (fun u => p u x y) t) ν ∧
    ContinuousAt (fun q : ℝ × X => potentialJet p ν k q.1 q.2) (t,x) ∧
    HasDerivAt (fun s => potentialJet p ν k s x) (potentialJet p ν (k+1) t x) t := by
  obtain ⟨a,ha,at'⟩ := exists_between ht.1
  obtain ⟨b,tb,bT⟩ := exists_between ht.2
  obtain ⟨c,bc,cT⟩ := exists_between bT
  have ab := at'.trans tb
  have I := i c ⟨(ha.trans ab).trans bc,cT⟩ x
  obtain ⟨B,hB,H⟩ := K.jet_window h d m hA hΛ hδ L k ha ab bc x 1
  have V : Integrable (fun y => iteratedDeriv k (fun u => p u x y) t) ν := by
    refine (I.const_mul B).mono' (K.jet_continuous h k ht.1 x).measurable.aestronglyMeasurable ?_
    exact Eventually.of_forall (H _ ⟨at'.le,tb.le⟩ x (mem_closedBall_self zero_le_one))
  refine ⟨V,?_,?_⟩
  · have P : ∀ᶠ q : ℝ × X in 𝓝 (t,x), q ∈ Ioo a b ×ˢ ball x 1 :=
      prod_mem_nhds (Ioo_mem_nhds at' tb) (ball_mem_nhds x one_pos)
    unfold potentialJet
    refine continuousAt_of_dominated (bound := fun y => B * p c x y) ?_ ?_ (I.const_mul B) ?_
    · filter_upwards [P] with q hq
      exact (K.jet_continuous h k (ha.trans hq.1.1) q.2).measurable.aestronglyMeasurable
    · filter_upwards [P] with q hq
      exact Eventually.of_forall (H _ (Ioo_subset_Icc_self hq.1) _ (ball_subset_closedBall hq.2))
    · refine Eventually.of_forall fun y => ?_
      have n : Ioi (0 : ℝ) ×ˢ (univ : Set (X × X)) ∈ 𝓝 ((t,x,y) : ℝ × X × X) :=
        prod_mem_nhds (Ioi_mem_nhds ht.1) univ_mem
      exact ContinuousAt.comp (x := (t,x)) (f := fun q : ℝ × X => (q.1,q.2,y))
        ((K.point_joint k).continuousAt n) (by fun_prop)
  · obtain ⟨C,_,E⟩ := K.jet_window h d m hA hΛ hδ L (k+1) ha ab bc x 1
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ν) (x₀ := t)
      (F := fun s y => iteratedDeriv k (fun u => p u x y) s)
      (F' := fun s y => iteratedDeriv (k+1) (fun u => p u x y) s)
      (bound := fun y => C * p c x y) (Ioo_mem_nhds at' tb)
      ((eventually_gt_nhds ht.1).mono fun s hs =>
        (K.jet_continuous h k hs x).measurable.aestronglyMeasurable)
      V (K.jet_continuous h (k+1) ht.1 x).measurable.aestronglyMeasurable
      (Eventually.of_forall fun y s hs =>
        E _ (Ioo_subset_Icc_self hs) x (mem_closedBall_self zero_le_one) y)
      (I.const_mul C) (Eventually.of_forall fun y s hs =>
        K.point_deriv k (ha.trans hs.1) x y)).2

theorem potential_derivatives (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ)
    (L : h.HasLY d p A Λ δ) {ν : Measure X} {T : ℝ}
    (i : ∀ t ∈ Ioo 0 T, ∀ x, Integrable (p t x) ν) (k : ℕ) (ht : t ∈ Ioo 0 T) (x : X) :
    iteratedDeriv k (fun s => ∫ y, p s x y ∂ν) t = potentialJet p ν k t x := by
  induction k generalizing t with
  | zero => simp [potentialJet]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (K.potential_jet_regular h d m hA hΛ hδ L i k ht x).2.2.congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using ih hs
end Kernel
end
end LiYau.FormData.IsDirichlet
