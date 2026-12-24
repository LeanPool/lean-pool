/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.HeatSmooth

/-! # Joint continuity of all time derivatives in time and the initial datum -/

@[expose] public section

open Set
open MeasureTheory DirichletForms Filter Topology
namespace LiYau.FormData.IsDirichlet
noncomputable section

variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} (h : D.IsDirichlet)

/-- The k-th time derivative of the heat orbit in the ambient L² space. -/
def jet (k : ℕ) (t : ℝ) (f : Lp ℝ 2 μ) := iteratedDeriv k (fun s => h.heat s f) t

@[simp] theorem jet_zero (t : ℝ) (f : Lp ℝ 2 μ) : h.jet 0 t f = h.heat t f := by
  simp [jet]

theorem jet_one (t : ℝ) (f : Lp ℝ 2 μ) :
    h.jet 1 t f = deriv (fun s => h.heat s f) t := by simp [jet]

theorem jet_shift (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : a < t) (f : Lp ℝ 2 μ) :
    h.jet (k+1) t f = h.jet k (t-a) (h.jet 1 a f) := by
  obtain ⟨g,hg,d,_⟩ := h.heat_equation ha f
  have e : deriv (fun s => h.heat s f) =ᶠ[𝓝 t] fun s => h.heat (s-a) (h.jet 1 a f) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    have b := h.heat_hasOperator hg (sub_nonneg.mpr hs.le)
    rw [← h.heat_add (sub_nonneg.mpr hs.le) ha.le, sub_add_cancel] at b
    obtain ⟨y,hy,dy,_⟩ := h.heat_equation (ha.trans hs) f
    rw [h.jet_one, d.deriv, dy.deriv, h.operator_unique hy b]
    exact (map_neg (h.heatMap (s-a)) g).symm
  rw [jet, iteratedDeriv_succ', e.iteratedDeriv_eq k]
  exact congrFun (iteratedDeriv_comp_sub_const k (fun s => h.heat s (h.jet 1 a f)) a) t

theorem jet_one_dist {t : ℝ} (ht : 0 < t) (f g : Lp ℝ 2 μ) :
    t * dist (h.jet 1 t f) (h.jet 1 t g) ≤ dist f g := by
  obtain ⟨u,_,du,_⟩ := h.heat_equation ht f
  obtain ⟨v,_,dv,_⟩ := h.heat_equation ht g
  obtain ⟨w,_,dw,b⟩ := h.heat_equation ht (f-g)
  have e : -w = -u - -v := dw.unique ((du.sub dv).congr_of_eventuallyEq
    (Eventually.of_forall fun s => map_sub (h.heatMap s) f g))
  rw [dist_eq_norm,dist_eq_norm,h.jet_one,h.jet_one,du.deriv,dv.deriv,← e,norm_neg]
  exact b

theorem jet_one_continuous {t : ℝ} (ht : 0 < t) : Continuous (h.jet 1 t) := by
  refine Metric.continuous_iff.mpr fun f ε hε => ⟨t*ε, by positivity, fun g hg => ?_⟩
  exact lt_of_mul_lt_mul_left ((h.jet_one_dist ht g f).trans_lt hg) ht.le

variable {Y : Type*} [TopologicalSpace Y] {s : Y → ℝ} {w : Y → Lp ℝ 2 μ} {y : Y}

theorem heat_joint (hs : ContinuousAt s y) (hw : ContinuousAt w y) :
    ContinuousAt (fun z => h.heat (s z) (w z)) y := by
  apply ((h.heat_continuous (w y)).continuousAt.comp hs).tendsto.congr_dist
  have a := (tendsto_const_nhds (x := w y)).dist hw.tendsto
  rw [dist_self] at a
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun _ => dist_nonneg) (fun z => h.heat_dist (s z) _ _)

theorem jet_joint (k : ℕ) (hs : ContinuousAt s y) (hw : ContinuousAt w y) (hp : 0 < s y) :
    ContinuousAt (fun z => h.jet k (s z) (w z)) y := by
  induction k generalizing s w with
  | zero => simpa only [jet_zero] using h.heat_joint hs hw
  | succ k ih =>
    let a := s y / 2
    have ha : 0 < a := half_pos hp
    have hb : a < s y := half_lt_self hp
    apply (ih (hs.sub continuousAt_const) ((h.jet_one_continuous ha).continuousAt.comp hw)
      (sub_pos.mpr hb)).congr
    filter_upwards [hs.eventually (lt_mem_nhds hb)] with z hz
    exact (h.jet_shift k ha hz (w z)).symm

theorem jet_operator (k : ℕ) {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ) :
    D.HasOperator (h.jet k t f) (-h.jet (k+1) t f) := by
  induction k generalizing t f with
  | zero =>
    obtain ⟨g,hg,d,_⟩ := h.heat_equation ht f
    simpa only [jet_zero,Nat.zero_add,h.jet_one,d.deriv,neg_neg] using
      (show D.HasOperator (h.heat t f) g from hg)
  | succ k ih =>
    rw [h.jet_shift k (half_pos ht) (half_lt_self ht),
      h.jet_shift (k + 1) (half_pos ht) (half_lt_self ht)]
    exact ih (sub_pos.mpr (half_lt_self ht)) _


theorem jet_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (f : Lp ℝ 2 μ) :
    HasDerivAt (fun s => h.jet k s f) (h.jet (k+1) t f) t := by
  have a := (h.heat_smooth f).differentiableOn_iteratedDerivWithin
    (m := k) (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k)) isOpen_Ioi.uniqueDiffOn
  have b := a.congr (iteratedDerivWithin_of_isOpen isOpen_Ioi).symm
  unfold jet
  rw [iteratedDeriv_succ]
  exact ((b t ht).differentiableAt (Ioi_mem_nhds ht)).hasDerivAt

theorem heat_jet (k : ℕ) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (f : Lp ℝ 2 μ) :
    h.heat s (h.jet k t f) = h.jet k (t+s) f := by
  induction k generalizing t with
  | zero => rw [jet_zero,jet_zero,add_comm,h.heat_add hs ht.le]
  | succ k ih =>
    have a := h.heat_hasOperator (h.jet_operator k ht f) hs
    rw [ih ht,show h.heat s (-h.jet (k+1) t f) = -h.heat s (h.jet (k+1) t f)
      from map_neg (h.heatMap s) _] at a
    exact neg_injective (h.operator_unique a (h.jet_operator k (add_pos_of_pos_of_nonneg ht hs) f))

end
end LiYau.FormData.IsDirichlet
