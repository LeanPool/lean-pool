/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.Rademacher
public import LeanPool.LiYau.Book.Gradient

/-! # Rademacher calculus on the open pages -/

@[expose] public section

open Set Filter Topology MeasureTheory Metric Real
open scoped ENNReal NNReal
namespace LiYau.Book
noncomputable section
variable {N d : ℕ} {r s t v D A δ : ℝ} {same : Bool}
open WithLp
variable {u v w : Flat d}
variable {i j : Fin N}
variable {x y : Point N d}
variable {f g : Point N d → ℝ} {K L : ℝ≥0}
open scoped ContDiff

theorem idx_measurable : Measurable (Point.idx (N := N) (d := d)) := by
  refine measurable_to_countable' fun i => ?_
  have e : (Point.idx (N := N) (d := d)) ⁻¹' {i} =
      {x | fold i x.flat = x} ∩ {x | 0 < x.flat.snd ∨ i.val = 0} := by
    ext x
    simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_ofPred_eq]
    constructor
    · rintro rfl
      exact ⟨pair_self x _,x.nonneg.eq_or_lt.elim (fun h => .inr (x.spine h.symm)) Or.inl⟩
    rintro ⟨a,b⟩
    rcases x.nonneg.eq_or_lt with q|q
    · exact Fin.ext ((x.spine q.symm).trans (b.resolve_left q.not_lt).symm)
    exact (congrArg Point.idx a).symm.trans (fold_open i q)
  rw [e]
  refine (measurableSet_eq_fun ((fold_cont i).comp flat_lip.continuous).measurable
    measurable_id).inter ?_
  exact
    (show MeasurableSet ({x : Point N d | 0 < x.flat.snd} ∪ {x | i.val = 0}) from
      (isOpen_lt continuous_const (snd_lip.continuous.comp flat_lip.continuous)).measurableSet.union
        (MeasurableSet.const _))

private theorem gradient_meas {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
    (f : E → ℝ) : Measurable (gradient f) := by
  unfold gradient
  have dualContinuous : Continuous (fun v : E →L[ℝ] ℝ =>
      (InnerProductSpace.toDual ℝ E).symm v) :=
    (InnerProductSpace.toDual ℝ E).symm.continuous
  exact dualContinuous.measurable.comp (measurable_fderiv ℝ f)

private theorem select_meas {X Y ι : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι] (g : ι → X → Y)
    (k : X → ι) (h : ∀ i, Measurable (g i)) (b : Measurable k) : Measurable (fun x => g (k x) x) :=
  (measurable_from_prod_countable_left (f := fun z : X × ι => g z.2 z.1) h).comp
    (measurable_id.prodMk b)

theorem grad_measurable (f : Point N d → ℝ) : Measurable (grad f) := by
  have e (i : Fin N) : Measurable (fun x : Point N d => gradient (f ∘ fold i) x.flat) := by
    exact (gradient_meas _).comp flat_lip.continuous.measurable
  exact select_meas (fun i (x : Point N d) => gradient (f
    ∘ fold i) x.flat) Point.idx e idx_measurable

theorem grad_bound (l : LipschitzWith K f) (x : Point N d) : ‖grad f x‖ ≤ K := by
  unfold grad gradient
  rw [LinearIsometryEquiv.norm_map]
  simpa using norm_fderiv_le_of_lipschitz ℝ (x₀ := x.flat) (l.comp (pair_lip x.idx x.idx))

theorem grad_off (i : x ∉ tsupport f) : grad f x = 0 := by
  have e : f ∘ fold x.idx =ᶠ[𝓝 x.flat] fun _ => 0 :=
    (notMem_tsupport_iff_eventuallyEq.mp i).comp_tendsto
      (show Tendsto (fold x.idx) (𝓝 x.flat) (𝓝 x) by
        simpa [fold] using (fold_cont x.idx).tendsto x.flat)
  rw [grad,e.gradient_eq,gradient_fun_const]

theorem grad_add (l : LipschitzWith K f) (k : LipschitzWith L g) :
    grad (f+g) =ᵐ[μ N d] grad f + grad g := by
  refine pages_ae.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet,
    ae_restrict_of_ae (l.comp (pair_lip i i)).ae_differentiableAt,
    ae_restrict_of_ae (k.comp (pair_lip i i)).ae_differentiableAt] with u hu a b
  rw [Pi.add_apply,grad_fold _ i hu,grad_fold _ i hu,grad_fold _ i hu]
  change gradient (f ∘ fold i + g ∘ fold i) u = _
  simp only [gradient,fderiv_add a b,map_add]

theorem grad_smul (l : LipschitzWith K f) (a : ℝ) :
    grad (a • f) =ᵐ[μ N d] a • grad f := by
  refine pages_ae.mpr fun i => ?_
  filter_upwards [ae_restrict_mem (upper_open d).measurableSet,
    ae_restrict_of_ae (l.comp (pair_lip i i)).ae_differentiableAt] with u hu b
  rw [Pi.smul_apply,grad_fold _ i hu,grad_fold _ i hu]
  change gradient (a • (f ∘ fold i)) u = _
  unfold gradient
  simp only [fderiv_const_smul b,map_smulₛₗ,starRingEnd_apply,star_trivial]

end
end LiYau.Book
