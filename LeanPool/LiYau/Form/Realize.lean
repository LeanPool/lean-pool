/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.AEEqOfIntegral
public import LeanPool.LiYau.Form.Approx

/-! # Identifying form-valued and pointwise time convolutions -/

@[expose] public section

open MeasureTheory Set Filter

namespace LiYau.FormData

variable {X F : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] (D : FormData μ F)

/-- The integral over a measurable set of finite measure as a functional on the form domain. -/
noncomputable def avgTest {A : Set X} (ha : MeasurableSet A) (hf : μ A ≠ ⊤) :
    F →L[ℝ] ℝ := (innerSL ℝ (indicatorConstLp 2 ha hf (1:ℝ))).comp D.j

lemma avgTest_eq {A : Set X} (ha : MeasurableSet A) (hf : μ A ≠ ⊤) (w : F) :
    D.avgTest ha hf w = ∫ x in A, D.j w x ∂μ := by
  change inner ℝ (indicatorConstLp 2 ha hf (1:ℝ)) (D.j w) = _
  rw [L2.inner_def,← integral_indicator ha]
  apply integral_congr_ae
  filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := ha) (hμs := hf) (c := (1:ℝ))] with x hx
  rw [hx]
  by_cases h : x ∈ A <;> simp [h,RCLike.inner_apply]

variable [MetricSpace X] [BorelSpace X] [SecondCountableTopology X]
  [IsLocallyFiniteMeasure μ] [CompleteSpace F] {D}
  {v : ℝ → X → ℝ} {J : Set ℝ} {O : Set X} {f : ℝ → F} {η : ℝ → ℝ}

/-- The equality holds for every admissible time. The exceptional spatial
set may depend on the time. No point evaluation on L² is used. -/
theorem Lift.smooth_ae (hf : D.Lift v J O f) (hj : IsCompact J)
    (ho : IsOpen O) (hO : IsCompact (closure O))
    (hv : ContinuousOn (fun q : ℝ × X => v q.1 q.2) (J ×ˢ closure O))
    (hk : HasCompactSupport η) (hη : Continuous η)
    {t : ℝ} (ht : ∀ s, t-s ∈ tsupport η → s ∈ J) :
    ⇑(D.j (smoothTime f η t)) =ᵐ[μ.restrict O]
      fun x => smoothTime (fun s => v s x) η t := by
  let g := fun s x => η (t-s) * v s x
  have hz (s : ℝ) (hs : s ∉ J) : η (t-s) = 0 := by
    by_contra hn
    exact hs (ht s (subset_closure hn))
  have hg (x : X) : smoothTime (fun s => v s x) η t = ∫ s in J, g s x := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun s hs => by simp [g,hz s hs])]
    rfl
  have hi (A : Set X) (ha : A ⊆ O) : Integrable (Function.uncurry g)
      (((volume : Measure ℝ).restrict J).prod (μ.restrict A)) := by
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (Function.uncurry g) (J ×ˢ closure O) :=
      (hη.comp (show Continuous (fun q : ℝ × X => t-q.1) by fun_prop)).continuousOn.mul hv
    exact (hc.integrableOn_compact (hj.prod hO)).mono_set
      (prod_mono Subset.rfl (ha.trans subset_closure))
  have hfin : μ O < ⊤ := (measure_mono subset_closure).trans_lt hO.measure_lt_top
  have : IsFiniteMeasure (μ.restrict O) := ⟨by simpa using hfin⟩
  simp_rw [hg]
  refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun A _ _ => ((Lp.memLp _).restrict O |>.integrable (by norm_num)).integrableOn)
    (fun A _ _ => (hi O Subset.rfl).integral_prod_right.integrableOn) ?_
  intro A ha _
  rw [Measure.restrict_restrict ha]
  have hm := ha.inter ho.measurableSet
  have hs : A ∩ O ⊆ O := inter_subset_right
  have hn := ((measure_mono hs).trans_lt hfin).ne
  rw [← D.avgTest_eq hm hn, smoothTime_pair hf.1 hk hη,
    ← integral_integral_swap (hi _ hs)]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s := J) (f := fun s => η (t-s) * D.avgTest hm hn (f s)) (fun s h => by simp [hz s h])]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hf.2,ae_restrict_mem hj.measurableSet] with s h hj'
  rw [avgTest_eq,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (h hj'),ae_restrict_mem hm] with x hx hx'
  exact congrArg (η (t-s) * ·) (hx hx'.2)

end LiYau.FormData
