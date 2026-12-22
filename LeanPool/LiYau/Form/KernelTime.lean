/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelJet

/-! # Joint continuity and pointwise versions for every kernel derivative -/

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

private theorem pair_deriv (k : ℕ) {a t : ℝ} (_ha : 0 < a) (ht : a < t) (x y : X) :
    HasDerivAt (fun s => inner ℝ (K.rowD k (s-a) x) (K.row a y))
      (inner ℝ (K.rowD (k+1) (t-a) x) (K.row a y)) t := by
  have b := (K.rowD_deriv k (sub_pos.mpr ht) x).scomp t ((hasDerivAt_id' t).sub_const a)
  simpa only [one_smul, inner_zero_right,zero_add,Function.comp_def] using
    b.inner ℝ (hasDerivAt_const t (K.row a y))

theorem point_formula (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : a < t) (x y : X) :
    iteratedDeriv k (fun s => p s x y) t = inner ℝ (K.rowD k (t-a) x) (K.row a y) := by
  induction k generalizing t with
  | zero =>
    rw [rowD_zero,K.row_inner (sub_pos.mpr ht) ha,sub_add_cancel]
    simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (K.pair_deriv k ha ht x y).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact ih hs

include K in
theorem point_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x y : X) :
    HasDerivAt (iteratedDeriv k (fun s => p s x y))
      (iteratedDeriv (k+1) (fun s => p s x y) t) t := by
  have a := half_pos ht
  have b := half_lt_self ht
  rw [K.point_formula (k+1) a b]
  apply (K.pair_deriv k a b x y).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds b] with s hs
  exact K.point_formula k a hs x y

include K in
omit [OpensMeasurableSpace X] in
theorem point_symm (k : ℕ) {t : ℝ} (ht : 0 < t) (x y : X) :
    iteratedDeriv k (fun s => p s x y) t = iteratedDeriv k (fun s => p s y x) t := by
  apply EventuallyEq.iteratedDeriv_eq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact K.symm s hs x y

include K in
theorem point_joint (k : ℕ) :
    ContinuousOn (fun q : ℝ × X × X => iteratedDeriv k (fun s => p s q.2.1 q.2.2) q.1)
      (Ioi 0 ×ˢ univ) := by
  intro q hq
  have ht : 0 < q.1 := hq.1
  have ha := half_pos ht
  have hb := half_lt_self ht
  apply ContinuousAt.continuousWithinAt
  have c : ContinuousAt (fun r : ℝ × X × X => r.1) q := continuousAt_fst
  have d : ContinuousAt (fun r : ℝ × X × X => r.2.1) q := continuousAt_snd.fst
  have e : ContinuousAt (fun r : ℝ × X × X => r.2.2) q := continuousAt_snd.snd
  apply ((K.rowD_joint k (c.sub continuousAt_const) d (sub_pos.mpr hb)).inner
    ((K.row_continuous ha).continuousAt.comp e)).congr
  filter_upwards [c.eventually (lt_mem_nhds hb)] with r hr
  exact (K.point_formula k ha hr _ _).symm

theorem point_version (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    ⇑(D.j (K.formRow k t x)) =ᵐ[μ] fun y => iteratedDeriv k (fun s => p s x y) t := by
  have a := half_pos ht
  have b := half_lt_self ht
  have e := K.heat_version a (K.rowD k (t-t/2) x)
  rw [K.rowD_heat k (sub_pos.mpr b) a,sub_add_cancel] at e
  rw [K.j_formRow k ht]
  exact e.trans (Eventually.of_forall fun y => (K.point_formula k a b x y).symm)

theorem formRow_equation (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) (v : F) :
    D.energy (K.formRow k t x) v = - D.mass v (K.formRow (k+1) t x) := by
  obtain ⟨u,hu,he⟩ := K.rowD_operator k ht x
  change _ = -inner ℝ (D.j v) (D.j (K.formRow (k+1) t x))
  rw [h.injective ((K.j_formRow k ht x).trans hu.symm), he, inner_neg_left,
    K.j_formRow (k+1) ht,real_inner_comm]

theorem formRow_iteratedDeriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    iteratedDeriv k (fun s => K.formRow 0 s x) t = K.formRow k t x := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (K.formRow_deriv k ht x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds ht] with s hs
    exact ih hs

theorem formRow_continuous (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Continuous (K.formRow k t) :=
  continuous_iff_continuousAt.mpr fun _ =>
    K.formRow_joint k continuousAt_const continuousAt_id ht

end Kernel
end
end LiYau.FormData.IsDirichlet
