/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Integral.Prod
public import LeanPool.LiYau.Form.Weak

/-! # Space-time square integrability of local weak solutions -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric
namespace LiYau.FormData
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [SFinite μ] {I J : Set ℝ} {O U : Set X} {u : ℝ → X → ℝ}

omit [MetricSpace X] [SFinite μ] in
theorem restricted_bound {v : Lp ℝ 2 μ} {g : X → ℝ} (ht : ⇑v =ᵐ[μ.restrict O] g) :
    ‖∫ y in O, ‖(g y)^2‖ ∂μ‖ ≤ ‖v‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  have z : (fun y => ‖(g y)^2‖) =ᵐ[μ.restrict O] fun y => (v y)^2 := by
    filter_upwards [ht] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← hy]
  rw [integral_congr_ae z,Real.norm_eq_abs,abs_of_nonneg (integral_nonneg (fun _ => sq_nonneg _))]
  simp only [RCLike.inner_apply,conj_trivial,← sq]
  exact integral_mono_measure (Measure.restrict_le_self)
    (Eventually.of_forall fun _ => sq_nonneg _) (Lp.memLp v).integrable_sq

omit [MetricSpace X] in
theorem Lift.square {a : ℝ → F} (l : D.Lift u J O a)
    (m : AEStronglyMeasurable u.uncurry ((volume : Measure ℝ).prod μ |>.restrict (J ×ˢ O)))
    (k : MeasurableSet J) (o : MeasurableSet O) :
    MemLp u.uncurry 2 (((volume : Measure ℝ).prod μ).restrict (J ×ˢ O)) := by
  rw [← Measure.prod_restrict] at m ⊢
  apply (memLp_two_iff_integrable_sq m).mpr
  apply (integrable_prod_iff (m.pow 2)).mpr
  have b : ∀ᵐ t ∂volume.restrict J, ⇑(D.j (a t)) =ᵐ[μ.restrict O] u t := by
    filter_upwards [ae_restrict_of_ae l.2,ae_restrict_mem k] with t ht i
    exact (ae_restrict_iff' o).mpr (ht i)
  constructor
  · filter_upwards [b] with t ht
    exact (((Lp.memLp (D.j (a t))).restrict O).ae_eq ht).integrable_sq
  have h := (l.1.continuousLinearMap_comp D.j).norm.integrable_sq
  apply (h.mono_measure (Measure.restrict_le_self (s:=J))).mono'
    (m.pow 2).norm.integral_prod_right'
  filter_upwards [b] with t ht
  exact restricted_bound ht

theorem Weak.square [BorelSpace X] (h : D.Weak I U u) (k : IsCompact J)
    (l : OrdConnected J) (j : J ⊆ I) (o : IsOpen O) (r : IsCompact (closure O))
    (i : closure O ⊆ U) : MemLp u.uncurry 2 (((volume : Measure ℝ).prod μ).restrict (J ×ˢ O)) := by
  obtain ⟨_,q,_⟩ := h.2 J k l j O o r i
  have m := k.measurableSet.prod o.measurableSet
  apply q.square _ k.measurableSet o.measurableSet
  apply h.1.aestronglyMeasurable.congr
  filter_upwards [ae_restrict_mem m] with z hz
  exact indicator_of_mem (show z ∈ I ×ˢ U from ⟨j hz.1,i (subset_closure hz.2)⟩) _

end
end LiYau.FormData
