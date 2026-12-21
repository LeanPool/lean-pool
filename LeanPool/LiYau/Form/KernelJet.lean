/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.KernelRows
public import LeanPool.LiYau.Form.Jet

/-! # Kernel derivatives in L² and in the original energy space -/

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

/-- The k-th time derivative of a kernel row in L². -/
def rowD (k : ℕ) (t : ℝ) (x : X) := iteratedDeriv k (fun s => K.row s x) t

@[simp] theorem rowD_zero (t : ℝ) (x : X) : K.rowD 0 t x = K.row t x := by simp [rowD]

theorem rowD_shift (k : ℕ) {a t : ℝ} (ha : 0 < a) (ht : a < t) (x : X) :
    K.rowD k t x = h.jet k (t-a) (K.row a x) := by
  have e : (fun s => K.row s x) =ᶠ[𝓝 t] fun s => h.heat (s-a) (K.row a x) := by
    filter_upwards [lt_mem_nhds ht] with s hs
    rw [K.heat_row ha (sub_pos.mpr hs), add_sub_cancel]
  rw [rowD, e.iteratedDeriv_eq k]
  exact congrFun (iteratedDeriv_comp_sub_const k (fun s => h.heat s (K.row a x)) a) t

theorem rowD_operator (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    D.HasOperator (K.rowD k t x) (-K.rowD (k+1) t x) := by
  rw [K.rowD_shift k (half_pos ht) (half_lt_self ht),
    K.rowD_shift (k+1) (half_pos ht) (half_lt_self ht)]
  exact h.jet_operator k (sub_pos.mpr (half_lt_self ht)) _

theorem rowD_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => K.rowD k s x) (K.rowD (k+1) t x) t := by
  have ha := half_pos ht
  have hb := half_lt_self ht
  have d := (h.jet_deriv k (sub_pos.mpr hb) (K.row (t/2) x)).scomp t
    ((hasDerivAt_id' t).sub_const (t/2))
  rw [one_smul] at d
  rw [K.rowD_shift (k+1) ha hb]
  apply d.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hb] with s hs
  exact K.rowD_shift k ha hs x

theorem rowD_heat (k : ℕ) {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x : X) :
    h.heat t (K.rowD k s x) = K.rowD k (s+t) x := by
  have ha := half_pos hs
  have hb := half_lt_self hs
  rw [K.rowD_shift k ha hb,K.rowD_shift k ha (hb.trans (lt_add_of_pos_right _ ht)),
    h.heat_jet k ht.le (sub_pos.mpr hb)]
  congr 1
  ring

variable {Y : Type*} [TopologicalSpace Y] {s : Y → ℝ} {w : Y → X} {y : Y}

theorem rowD_joint (k : ℕ) (hs : ContinuousAt s y) (hw : ContinuousAt w y) (hp : 0 < s y) :
    ContinuousAt (fun z => K.rowD k (s z) (w z)) y := by
  have ha := half_pos hp
  have hb := half_lt_self hp
  apply (h.jet_joint k (hs.sub continuousAt_const)
    ((K.row_continuous ha).continuousAt.comp hw) (sub_pos.mpr hb)).congr
  filter_upwards [hs.eventually (lt_mem_nhds hb)] with z hz
  exact (K.rowD_shift k ha hz (w z)).symm

/-- The form-domain lift of the time derivative of a kernel row. -/
def formRow (k : ℕ) (t : ℝ) (x : X) : F :=
  h.unitLift (K.rowD k t x - K.rowD (k+1) t x)

theorem j_formRow (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    D.j (K.formRow k t x) = K.rowD k t x := by
  rw [formRow,h.unitLift_eq,sub_eq_add_neg]
  exact (h.operator_iff_resolvent _ _).mp (K.rowD_operator k ht x)

theorem formRow_joint (k : ℕ) (hs : ContinuousAt s y) (hw : ContinuousAt w y) (hp : 0 < s y) :
    ContinuousAt (fun z => K.formRow k (s z) (w z)) y :=
  h.unitLift.continuous.continuousAt.comp ((K.rowD_joint k hs hw hp).sub
    (K.rowD_joint (k+1) hs hw hp))

theorem formRow_deriv (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    HasDerivAt (fun s => K.formRow k s x) (K.formRow (k+1) t x) t :=
  h.unitLift.hasFDerivAt.comp_hasDerivAt t ((K.rowD_deriv k ht x).sub
    (K.rowD_deriv (k+1) ht x))

theorem formRow_smooth (k : ℕ) (x : X) :
    ContDiffOn ℝ ∞ (fun t => K.formRow k t x) (Ioi 0) := by
  apply contDiffOn_infty.mpr
  intro n
  induction n generalizing k with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun t ht => (K.formRow_deriv k ht x).continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi]
    exact ⟨fun t ht => (K.formRow_deriv k ht x).differentiableAt.differentiableWithinAt,
      by simp, (ih (k+1)).congr fun t ht => (K.formRow_deriv k ht x).deriv⟩

end Kernel
end
end LiYau.FormData.IsDirichlet
