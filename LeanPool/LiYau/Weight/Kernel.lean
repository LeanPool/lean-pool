/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Growth
public import LeanPool.LiYau.Weight.RowRep
public import LeanPool.LiYau.Weight.RebaseKernel
public import LeanPool.LiYau.EvaluationPositive
public import LeanPool.LiYau.Form.LargeCut

/-! # Construction of a strictly positive continuous heat kernel for the time-changed form -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet

variable (i : H.Intrinsic d)
variable [CompleteSpace X] [μ.IsOpenPosMeasure] {p : ℝ → X → X → ℝ} (K : H.Kernel p)
  {A Λ δ : ℝ} (hA : 0 < A) (hΛ : 0 ≤ Λ) (hδ : 0 < δ) (L : H.HasLY d p A Λ δ)
open ContinuousLinearMap Metric


/-- Evaluation rows for the weighted form obtained from the kernel estimates. -/
def evaluation : EvaluationRows (w.dirichlet H) :=
  ⟨w.row H K,fun _ ht => w.row_continuous H K (growth H d i K hΛ hδ L) ht,
    fun _ ht => w.represents H K (growth H d i K hΛ hδ L) ht⟩

include hA in
theorem nonzero (t : ℝ) (ht : 0 < t) (x : X) :
    (w.evaluation H d i K hΛ hδ L).row t x ≠ 0 := by
  obtain ⟨M,hM,m⟩ := K.spatial_cuts H d i hA hΛ hδ L x
  obtain ⟨r,hr,χ,g,k⟩ := ((eventually_gt_atTop (0:ℝ)).and m).exists
  obtain ⟨a,v,f,e,l⟩ := k.lap
  have b : ∀ᵐ y ∂w.vol, adjoint w.backward (-v) y ≤ M / w.a^2 := by
    rw [w.ae]
    filter_upwards [w.adjoint_backward (-v),Lp.coeFn_neg v,e,k.bound,w.bounds] with y j n h p z
    rw [j,n,Pi.neg_apply,h]
    exact div_le_div₀ hM.le ((neg_le_abs _).trans p) (pow_pos w.pos _)
      (pow_le_pow_left₀ w.pos.le z.1 _)
  exact (w.evaluation H d i K hΛ hδ L).row_ne_of_barrier ht x k.cont
    (by rw [k.one x (mem_ball_self hr)]; exact one_pos)
    (w.ac.ae_eq ((w.forward_ae _).trans f)) ((w.operator_transfer H _ _).mpr l)
    (div_nonneg hM.le (sq_nonneg _)) b

/-- The heat kernel built from the weighted form's evaluation rows. -/
def kernel := (w.evaluation H d i K hΛ hδ L).kernel

include hA in
theorem isKernel : (w.dirichlet H).Kernel (w.kernel H d i K hΛ hδ L) := by
  let : GeodesicSpace X := H.intrinsic_geodesic d i
  exact (w.evaluation H d i K hΛ hδ L).isKernel (w.nonzero H d i K hA hΛ hδ L)

include hA in
theorem analytic :
    let j := w.changed H d i
    let q := w.kernel H d i K hΛ hδ L
    let : MetricSpace X := w.metric H d i
    j.Kernel q :=
  w.rebase_kernel H d i (w.dirichlet H) (w.isKernel H d i K hA hΛ hδ L)

end Weight
end
end LiYau
