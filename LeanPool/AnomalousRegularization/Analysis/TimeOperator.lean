/-
Copyright (c) 2026 Scott Armstrong and Vlad Vicol. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong and Vlad Vicol
-/
-- Modified by Lean Pool to share analysis across Lean Pool modules.
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lp

/-! A bounded strongly measurable action on time-dependent L² fields. -/

section
@[expose] public noncomputable section
open MeasureTheory Filter
namespace AVRegularity.Analysis

/-! Strong operator measurability acts on measurable time-dependent inputs.
Only continuity of each operator is used; no time derivative is required. -/

variable {T E F : Type*} [MeasurableSpace T]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem timeOperator_simple_aestronglyMeasurable (μ : Measure T)
    (A : T → E →L[ℝ] F) (hA : ∀ z, AEStronglyMeasurable (fun t => A t z) μ)
    (f : SimpleFunc T E) : AEStronglyMeasurable (fun t => A t (f t)) μ := by
  classical
  have hs : AEStronglyMeasurable (fun t => ∑ z ∈ f.range,
      (f ⁻¹' {z}).indicator (fun t => A t z) t) μ :=
    f.range.aestronglyMeasurable_fun_sum (fun z _ => (hA z).indicator (f.measurableSet_fiber z))
  apply hs.congr
  apply Eventually.of_forall
  intro t
  dsimp only
  rw [Finset.sum_eq_single (f t)]
  · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
  · intro z _ hz
    apply Set.indicator_of_notMem
    simpa only [Set.mem_preimage, Set.mem_singleton_iff] using Ne.symm hz
  · exact fun hz => (hz (f.mem_range_self t)).elim

theorem timeOperator_aestronglyMeasurable (μ : Measure T)
    (A : T → E →L[ℝ] F) (hA : ∀ z, AEStronglyMeasurable (fun t => A t z) μ)
    (f : T → E) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (fun t => A t (f t)) μ := by
  have hm (n : ℕ) := timeOperator_simple_aestronglyMeasurable μ A hA
    (hf.stronglyMeasurable_mk.approx n)
  apply aestronglyMeasurable_of_tendsto_ae atTop hm
  filter_upwards [hf.ae_eq_mk] with t ht
  rw [ht]
  exact ((A t).continuous.tendsto (hf.mk f t)).comp (hf.stronglyMeasurable_mk.tendsto_approx t)

theorem timeOperator_simple_stronglyMeasurable
    (A : T → E →L[ℝ] F) (hA : ∀ z, StronglyMeasurable (fun t => A t z))
    (f : SimpleFunc T E) : StronglyMeasurable (fun t => A t (f t)) := by
  classical
  have hs : StronglyMeasurable (fun t => ∑ z ∈ f.range,
      (f ⁻¹' {z}).indicator (fun t => A t z) t) :=
    f.range.stronglyMeasurable_fun_sum (fun z _ => (hA z).indicator (f.measurableSet_fiber z))
  have he : (fun t => ∑ z ∈ f.range, (f ⁻¹' {z}).indicator (fun t => A t z) t) =
      (fun t => A t (f t)) := by
    funext t
    rw [Finset.sum_eq_single (f t)]
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.indicator_of_mem]
    · intro z _ hz
      apply Set.indicator_of_notMem
      simpa only [Set.mem_preimage, Set.mem_singleton_iff] using Ne.symm hz
    · exact fun hz => (hz (f.mem_range_self t)).elim
  rwa [he] at hs

theorem timeOperator_stronglyMeasurable (A : T → E →L[ℝ] F)
    (hA : ∀ z, StronglyMeasurable (fun t => A t z))
    (f : T → E) (hf : StronglyMeasurable f) : StronglyMeasurable (fun t => A t (f t)) := by
  have hm (n : ℕ) := timeOperator_simple_stronglyMeasurable A hA (hf.approx n)
  exact stronglyMeasurable_of_tendsto atTop hm (tendsto_pi_nhds.mpr (fun t =>
    ((A t).continuous.tendsto (f t)).comp (hf.tendsto_approx t)))

end AVRegularity.Analysis
end
end

section
@[expose] public noncomputable section
open MeasureTheory
open scoped Topology
namespace AVRegularity.Analysis

/-! A uniformly bounded strongly measurable action gives one fixed Bochner
operator. Scalar testing of this operator is therefore preserved by weak limits. -/

variable {T H G : Type*} [MeasurableSpace T]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  (μ : Measure T) (L : T → H →L[ℝ] G)
  (hL : ∀ x, StronglyMeasurable (fun t => L t x))
  (M : ℝ) (hM : 0 ≤ M) (hb : ∀ t, ‖L t‖ ≤ M)

include hL hM hb in
theorem memLp_operator_action {u : T → H} (hu : MemLp u 2 μ) :
    MemLp (fun t => L t (u t)) 2 μ := by
  apply (hu.const_smul M).of_le
  · exact timeOperator_aestronglyMeasurable μ L
      (fun x => (hL x).aestronglyMeasurable) u hu.aestronglyMeasurable
  · apply Filter.Eventually.of_forall
    intro t
    calc
      ‖L t (u t)‖ ≤ ‖L t‖ * ‖u t‖ := (L t).le_opNorm _
      _ ≤ M * ‖u t‖ := mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _)
      _ = ‖M • u t‖ := by rw [norm_smul, Real.norm_of_nonneg hM]

/-- The actual time-dependent action on equivalence classes. -/
def timeOperatorValue (u : Lp H 2 μ) : Lp G 2 μ :=
  (memLp_operator_action μ L hL M hM hb (Lp.memLp u)).toLp (fun t => L t (u t))

theorem timeOperatorValue_ae (u : Lp H 2 μ) :
    timeOperatorValue μ L hL M hM hb u =ᵐ[μ] fun t => L t (u t) :=
  (memLp_operator_action μ L hL M hM hb (Lp.memLp u)).coeFn_toLp

/-- Linearity of the coefficient action survives the Bochner quotient. -/
def timeOperatorLinearMap : Lp H 2 μ →ₗ[ℝ] Lp G 2 μ where
  toFun := timeOperatorValue μ L hL M hM hb
  map_add' := by
    intro u v
    apply Lp.ext
    filter_upwards [timeOperatorValue_ae μ L hL M hM hb (u + v),
      timeOperatorValue_ae μ L hL M hM hb u,
      timeOperatorValue_ae μ L hL M hM hb v, Lp.coeFn_add u v,
      Lp.coeFn_add (timeOperatorValue μ L hL M hM hb u)
        (timeOperatorValue μ L hL M hM hb v)] with t huv hu hv hi ho
    rw [huv, ho, hi]
    simp only [Pi.add_apply]
    rw [hu, hv]
    exact (L t).map_add _ _
  map_smul' := by
    intro c u
    apply Lp.ext
    filter_upwards [timeOperatorValue_ae μ L hL M hM hb (c • u),
      timeOperatorValue_ae μ L hL M hM hb u, Lp.coeFn_smul c u,
      Lp.coeFn_smul c (timeOperatorValue μ L hL M hM hb u)] with t hcu hu hi ho
    change timeOperatorValue μ L hL M hM hb (c • u) t =
      (c • timeOperatorValue μ L hL M hM hb u) t
    rw [hcu, ho, hi]
    simp only [Pi.smul_apply]
    rw [hu]
    exact (L t).map_smul c _

theorem timeOperatorValue_norm_le (u : Lp H 2 μ) :
    ‖timeOperatorValue μ L hL M hM hb u‖ ≤ M * ‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [timeOperatorValue_ae μ L hL M hM hb u] with t ht
  rw [ht]
  exact ((L t).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hb t) (norm_nonneg _))

/-- One fixed bounded linear operator for the entire variable-coefficient time action. -/
def timeOperatorCLM : Lp H 2 μ →L[ℝ] Lp G 2 μ :=
  (timeOperatorLinearMap μ L hL M hM hb).mkContinuous M
    (timeOperatorValue_norm_le μ L hL M hM hb)

end AVRegularity.Analysis
end
end
