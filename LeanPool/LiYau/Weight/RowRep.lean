/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.ApproxRow

/-! # Identification of the limiting rows with weighted heat evaluation -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] {s t : ℝ}
open ContinuousLinearMap
variable [OpensMeasurableSpace X] {p : ℝ → X → X → ℝ} (K : H.Kernel p)
open PowerControl


theorem pairing (ht : 0 < t) (v : Lp ℝ 2 w.vol) (s : ℝ) (x : X) :
    inner ℝ v (w.approx H K t s x) =
      inner ℝ (w.backward ((w.dirichlet H).heat t v)) (K.row s x) := by
  change inner ℝ v ((w.dirichlet H).heat t (adjoint w.backward (K.row s x))) = _
  rw [← (w.dirichlet H).heat_symm ht.le,adjoint_inner_right]

theorem represents (l : LocalGrowth H K) (ht : 0 < t) (v : Lp ℝ 2 w.vol) :
    ⇑((w.dirichlet H).heat t v) =ᵐ[w.vol] fun x => inner ℝ v (w.row H K t x) := by
  let f := w.backward ((w.dirichlet H).heat t v)
  have a := ((H.heat_continuous f).tendsto 0).comp times_zero
  rw [H.heat_zero] at a
  obtain ⟨k,hk,h⟩ := (tendstoInMeasure_of_tendsto_Lp a).exists_seq_tendsto_ae
  rw [w.ae]
  filter_upwards [h,w.backward_ae ((w.dirichlet H).heat t v),
    ae_all_iff.mpr (fun n => K.heat_version (times_mem n).1 f)] with x hx he hi
  refine he.symm.trans (tendsto_nhds_unique_of_eventuallyEq hx
    ((tendsto_const_nhds (x := v)).inner ((w.limit H K l ht x).comp hk.tendsto_atTop)) ?_)
  exact Eventually.of_forall fun n => (hi (k n)).trans (w.pairing H K ht v _ x).symm

end Weight
end
end LiYau
