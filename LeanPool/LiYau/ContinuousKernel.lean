/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Group.Rows
public import LeanPool.LiYau.HilbertRowOrder

/-! # A symmetric nonnegative kernel from continuous L² evaluation rows -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
namespace LiYau.FormData.IsDirichlet

/-- Continuous evaluation on positive heat times, without spatial homogeneity. -/
structure EvaluationRows {X F : Type*} [MetricSpace X] [MeasurableSpace X]
    {μ : Measure X} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {D : FormData μ F} (h : D.IsDirichlet) where
  /-- The square-integrable evaluation row at the given time and starting point. -/
  row : ℝ → X → Lp ℝ 2 μ
  continuous : ∀ t > 0, Continuous (row t)
  rep : ∀ t > 0, ∀ v, ⇑(h.heat t v) =ᵐ[μ] fun x => inner ℝ v (row t x)

namespace EvaluationRows
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} (P : EvaluationRows h)
  {s t r : ℝ} {x y z : X}

theorem evolution (hs : 0 < s) (ht : 0 < t) (x : X) :
    P.row (s+t) x = h.heat t (P.row s x) := by
  apply ext_inner_left ℝ
  intro v
  rw [← h.heat_symm ht.le]
  have e := P.rep (s+t) (add_pos hs ht) v
  rw [h.heat_add hs.le ht.le] at e
  exact congrFun (Measure.eq_of_ae_eq (e.symm.trans (P.rep s hs (h.heat t v)))
    (continuous_const.inner (P.continuous _ (add_pos hs ht)))
    (continuous_const.inner (P.continuous _ hs))) x

theorem row_nonneg (ht : 0 < t) (x : X) : 0 ≤ P.row t x := by
  apply le_of_inner_L2
  intro f
  rw [inner_zero_right]
  have b := h.heat_nonneg ht.le _ ((Lp.coeFn_nonneg _).mpr (posPart_nonneg f))
  have k : ∀ᵐ y ∂μ, 0 ≤ inner ℝ (Lp.posPart f) (P.row t y) := by
    filter_upwards [b,P.rep t ht (Lp.posPart f)] with y hy he
    rwa [← he]
  exact closure_minimal Subset.rfl (isClosed_le continuous_const
    (continuous_const.inner (P.continuous _ ht))) (Measure.dense_of_ae k x)

/-- The kernel obtained by taking the inner product of rows at half time. -/
def kernel (t : ℝ) (x y : X) : ℝ := inner ℝ (P.row (t/2) x) (P.row (t/2) y)

omit [μ.IsOpenPosMeasure] in
theorem spatial (ht : 0 < t) : Continuous (fun q : X × X => P.kernel t q.1 q.2) :=
  ((P.continuous _ (half_pos ht)).comp continuous_fst).inner
    ((P.continuous _ (half_pos ht)).comp continuous_snd)

omit [μ.IsOpenPosMeasure] in
theorem symm (t : ℝ) (x y : X) : P.kernel t x y = P.kernel t y x := real_inner_comm _ _

theorem nonneg (ht : 0 < t) (x y : X) : 0 ≤ P.kernel t x y := by
  have i := inner_L2_mono (P.row_nonneg (half_pos ht) x) (P.row_nonneg (half_pos ht) y)
  rwa [inner_zero_right] at i

theorem row_rep (ht : 0 < t) (x : X) : ⇑(P.row t x) =ᵐ[μ] P.kernel t x := by
  have e := P.evolution (half_pos ht) (half_pos ht) x
  rw [add_halves] at e
  rw [e]
  exact P.rep _ (half_pos ht) _

theorem add (hs : 0 < s) (ht : 0 < t) (x y : X) :
    P.kernel (s+t) x y = inner ℝ (P.row s x) (P.row t y) := by
  have i := P.row_rep (add_pos hs ht) x
  rw [P.evolution hs ht] at i
  exact congrFun (Measure.eq_of_ae_eq (i.symm.trans (P.rep _ ht (P.row s x)))
    ((P.spatial (add_pos hs ht)).comp (continuous_const.prodMk continuous_id))
    (continuous_const.inner (P.continuous _ ht))) y

theorem ck (hs : 0 < s) (ht : 0 < t) (x y : X) :
    P.kernel (s+t) x y = ∫ z, P.kernel s x z * P.kernel t z y ∂μ := by
  rw [P.add hs ht,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.row_rep hs x,P.row_rep ht y] with z hz hy
  rw [hz,hy,P.symm t z y]
  simp [RCLike.inner_apply,mul_comm]

theorem represents (ht : 0 < t) (v : Lp ℝ 2 μ) :
    ⇑(h.heat t v) =ᵐ[μ] fun x => ∫ y, P.kernel t x y * v y ∂μ := by
  apply (P.rep t ht v).trans
  filter_upwards with x
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [P.row_rep ht x] with y hy
  rw [hy]
  simp [RCLike.inner_apply]

end
end EvaluationRows
end LiYau.FormData.IsDirichlet

namespace LiYau.FormData.IsDirichlet.ContinuousRows
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X]
  {μ : Measure X} [μ.IsOpenPosMeasure]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {D : FormData μ F} {h : D.IsDirichlet} (P : ContinuousRows h)
  {s t r : ℝ} {x y z : X}

omit [μ.IsOpenPosMeasure] in
/-- Regard the jointly continuous rows as the evaluation-row data. -/
def evaluation : EvaluationRows h := ⟨P.row,P.continuous,P.rep⟩

/-- The kernel associated to the continuous rows through their evaluation data. -/
def kernel (t : ℝ) (x y : X) : ℝ := P.evaluation.kernel t x y

theorem evolution (hs : 0 < s) (ht : 0 < t) (x : X) :
    P.row (s+t) x = h.heat t (P.row s x) :=
  P.evaluation.evolution hs ht x

theorem row_nonneg (ht : 0 < t) (x : X) : 0 ≤ P.row t x :=
  P.evaluation.row_nonneg ht x

omit [μ.IsOpenPosMeasure] in
theorem spatial (ht : 0 < t) : Continuous (fun q : X × X => P.kernel t q.1 q.2) :=
  P.evaluation.spatial ht

omit [μ.IsOpenPosMeasure] in
theorem symm (t : ℝ) (x y : X) : P.kernel t x y = P.kernel t y x :=
  P.evaluation.symm t x y

theorem nonneg (ht : 0 < t) (x y : X) : 0 ≤ P.kernel t x y :=
  P.evaluation.nonneg ht x y

theorem row_rep (ht : 0 < t) (x : X) : ⇑(P.row t x) =ᵐ[μ] P.kernel t x :=
  P.evaluation.row_rep ht x

theorem add (hs : 0 < s) (ht : 0 < t) (x y : X) :
    P.kernel (s+t) x y = inner ℝ (P.row s x) (P.row t y) :=
  P.evaluation.add hs ht x y

theorem ck (hs : 0 < s) (ht : 0 < t) (x y : X) :
    P.kernel (s+t) x y = ∫ z, P.kernel s x z * P.kernel t z y ∂μ :=
  P.evaluation.ck hs ht x y

theorem represents (ht : 0 < t) (v : Lp ℝ 2 μ) :
    ⇑(h.heat t v) =ᵐ[μ] fun x => ∫ y, P.kernel t x y * v y ∂μ :=
  P.evaluation.represents ht v

end
end LiYau.FormData.IsDirichlet.ContinuousRows
