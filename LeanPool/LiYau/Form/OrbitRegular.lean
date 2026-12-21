/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.PointOrbit

/-! # Time derivatives of the canonical pointwise solution -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ContDiff
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet}
namespace Kernel
variable {p : ℝ → X → X → ℝ} (K : h.Kernel p)

variable {I : Set ℝ} {u : ℝ → X → ℝ} {v : ℝ → Lp ℝ 2 μ}
  (hv : h.Orbit I u v)

variable [μ.IsOpenPosMeasure]
include hv

theorem version_formula (hi : IsOpen I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I)
    (k : ℕ) {a t : ℝ} (ha : a ∈ I) (ht : t ∈ I) (hat : a < t) (x : X) :
    iteratedDeriv k (fun s => K.version v s x) t = inner ℝ (v a) (K.rowD k (t-a) x) := by
  induction k generalizing t with
  | zero =>
    rw [iteratedDeriv_zero,rowD_zero]
    exact K.version_pair hv ha ht (hp t ht).1 (hp t ht).2 hat x
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have d := (K.rowD_deriv k (sub_pos.mpr hat) x).scomp t ((hasDerivAt_id' t).sub_const a)
    have e := (hasDerivAt_const t (v a)).inner ℝ d
    rw [one_smul,inner_zero_left,add_zero] at e
    apply HasDerivAt.deriv
    apply e.congr_of_eventuallyEq
    filter_upwards [hi.mem_nhds ht,lt_mem_nhds hat] with s hs h'
    exact ih hs h'

theorem version_joint (hi : IsOpen I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I) (k : ℕ) :
    ContinuousOn (fun q : ℝ × X => iteratedDeriv k (fun s => K.version v s q.2) q.1)
      (I ×ˢ univ) := by
  intro q hq
  obtain ⟨ht,hm⟩ := hp q.1 hq.1
  have hb := half_lt_self ht
  have c := K.rowD_joint k (continuousAt_fst.sub continuousAt_const)
    (continuousAt_snd (p := q)) (sub_pos.mpr hb)
  apply ContinuousAt.continuousWithinAt
  apply ((continuousAt_const (y := v (q.1/2))).inner c).congr
  filter_upwards [continuousAt_fst.eventually (hi.mem_nhds hq.1),
    continuousAt_fst.eventually (lt_mem_nhds hb)] with r hr hs
  exact (K.version_formula hv hi hp k hm hr hs r.2).symm

theorem version_deriv (hi : IsOpen I) (hp : ∀ t ∈ I, 0 < t ∧ t / 2 ∈ I)
    (k : ℕ) {t : ℝ} (ht : t ∈ I) (x : X) :
    HasDerivAt (iteratedDeriv k (fun s => K.version v s x))
      (iteratedDeriv (k+1) (fun s => K.version v s x) t) t := by
  obtain ⟨ht0,hm⟩ := hp t ht
  have hb := half_lt_self ht0
  have d := (K.rowD_deriv k (sub_pos.mpr hb) x).scomp t ((hasDerivAt_id' t).sub_const (t/2))
  have e := (hasDerivAt_const t (v (t/2))).inner ℝ d
  rw [one_smul,inner_zero_left,add_zero] at e
  rw [K.version_formula hv hi hp (k+1) hm ht hb]
  apply e.congr_of_eventuallyEq
  filter_upwards [hi.mem_nhds ht,lt_mem_nhds hb] with s hs h'
  exact K.version_formula hv hi hp k hm hs h' x

end Kernel
end
end LiYau.FormData.IsDirichlet
