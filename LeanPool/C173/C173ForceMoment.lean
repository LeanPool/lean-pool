/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.C173.C173ForceDifference
public import LeanPool.C173.C173StateMoment
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Short-time force moments from a pointwise product bound and square-integrable factors. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal

namespace C173

variable {Ω : Type*} [MeasurableSpace Ω]

/-- A scaled product envelope transfers a short-time increment moment to a force moment. -/
theorem rpow_moment_of_product_envelope {μ : Measure Ω} {u v d : Ω → ℝ}
    {q C A B δ : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C) (hA : 0 ≤ A) (hB : 0 ≤ B) (hδ : 0 ≤ δ)
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ)
    (hd : AEStronglyMeasurable d μ) (hun : ∀ w, 0 ≤ u w) (hvn : ∀ w, 0 ≤ v w)
    (hdn : ∀ w, 0 ≤ d w) (hle : ∀ᵐ w ∂μ, d w ≤ C * u w * v w)
    (hui : Integrable (fun w => u w ^ (2 * q)) μ)
    (hvi : Integrable (fun w => v w ^ (2 * q)) μ)
    (huM : (∫ w, u w ^ (2 * q) ∂μ) ≤ A) (hvM : (∫ w, v w ^ (2 * q) ∂μ) ≤ B * δ ^ q) :
    Integrable (fun w => d w ^ q) μ ∧
      (∫ w, d w ^ q ∂μ) ≤ C ^ q * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * δ ^ (q / 2) := by
  let f (w : Ω) := u w ^ q
  let g (w : Ω) := v w ^ q
  have hfm : AEStronglyMeasurable f μ :=
    (Real.continuous_rpow_const hq).comp_aestronglyMeasurable hu
  have hgm : AEStronglyMeasurable g μ :=
    (Real.continuous_rpow_const hq).comp_aestronglyMeasurable hv
  have hfn (w : Ω) : 0 ≤ f w := Real.rpow_nonneg (hun w) _
  have hgn (w : Ω) : 0 ≤ g w := Real.rpow_nonneg (hvn w) _
  have hfe (w : Ω) : f w ^ (2 : ℝ) = u w ^ (2 * q) := by
    dsimp [f]
    rw [← Real.rpow_mul (hun w), mul_comm q (2 : ℝ)]
  have hge (w : Ω) : g w ^ (2 : ℝ) = v w ^ (2 * q) := by
    dsimp [g]
    rw [← Real.rpow_mul (hvn w), mul_comm q (2 : ℝ)]
  have hf2 : MemLp f (ENNReal.ofReal 2) μ := by
    apply (integrable_norm_rpow_iff hfm (by norm_num) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (hfn _), hfe] using hui
  have hg2 : MemLp g (ENNReal.ofReal 2) μ := by
    apply (integrable_norm_rpow_iff hgm (by norm_num) ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2),
      Real.norm_of_nonneg (hgn _), hge] using hvi
  have hf2' : MemLp f 2 μ := by simpa using hf2
  have hg2' : MemLp g 2 μ := by simpa using hg2
  have hprod : Integrable (fun w => f w * g w) μ := hf2'.integrable_mul hg2'
  have hmajor : Integrable (fun w => C ^ q * (f w * g w)) μ := hprod.const_mul _
  have hpower : (fun w => d w ^ q) ≤ᵐ[μ] (fun w => C ^ q * (f w * g w)) := by
    filter_upwards [hle] with w hw
    calc
      d w ^ q ≤ (C * u w * v w) ^ q := Real.rpow_le_rpow (hdn w) hw hq
      _ = C ^ q * (f w * g w) := by
        rw [Real.mul_rpow (mul_nonneg hC (hun w)) (hvn w),
          Real.mul_rpow hC (hun w), mul_assoc]
  have hdi : Integrable (fun w => d w ^ q) μ := by
    refine hmajor.mono' ((Real.continuous_rpow_const hq).comp_aestronglyMeasurable hd) ?_
    filter_upwards [hpower] with w hw
    simpa only [Real.norm_of_nonneg (Real.rpow_nonneg (hdn w) q)] using hw
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hfn) (Filter.Eventually.of_forall hgn) hf2 hg2
  simp only [hfe, hge] at hHolder
  have h0u : 0 ≤ ∫ w, u w ^ (2 * q) ∂μ :=
    integral_nonneg (fun w => Real.rpow_nonneg (hun w) _)
  have h0v : 0 ≤ ∫ w, v w ^ (2 * q) ∂μ :=
    integral_nonneg (fun w => Real.rpow_nonneg (hvn w) _)
  have hp : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hδq : 0 ≤ δ ^ q := Real.rpow_nonneg hδ _
  have hz : q * (1 / 2 : ℝ) = q / 2 := by ring
  refine ⟨hdi, ?_⟩
  calc
    _ ≤ (∫ w, C ^ q * (f w * g w) ∂μ) := integral_mono_ae hdi hmajor hpower
    _ = C ^ q * ∫ w, f w * g w ∂μ := integral_const_mul _ _
    _ ≤ C ^ q * ((∫ w, u w ^ (2 * q) ∂μ) ^ (1 / 2 : ℝ) *
        (∫ w, v w ^ (2 * q) ∂μ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hHolder (Real.rpow_nonneg hC _)
    _ ≤ C ^ q * (A ^ (1 / 2 : ℝ) * (B * δ ^ q) ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul (Real.rpow_le_rpow h0u huM hp) (Real.rpow_le_rpow h0v hvM hp)
          (Real.rpow_nonneg h0v _) (Real.rpow_nonneg hA _)) (Real.rpow_nonneg hC _)
    _ = _ := by rw [Real.mul_rpow hB hδq, ← Real.rpow_mul hδ, hz]; ring

variable {ι : Type*} [Fintype ι]

private theorem supNormSq_le_coordinate_sum (x : ι → ℝ) : ‖x‖ ^ 2 ≤ ∑ i, x i ^ 2 := by
  let S := ∑ i, x i ^ 2
  have hs : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg (x i))
  have hn : ‖x‖ ≤ Real.sqrt S := by
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg S)).2
    intro i
    rw [Real.norm_eq_abs, Real.le_sqrt (abs_nonneg _) hs, sq_abs]
    exact Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
  have hh := pow_le_pow_left₀ (norm_nonneg x) hn 2
  simpa only [Real.sq_sqrt hs] using hh

/-- The state-radius moments give the concrete coefficient-weight moment needed for the
quartic force difference. -/
theorem statePairWeight_rpow_moment {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X Y : Ω → ι → ℝ} {p A B : ℝ} (hp : 1 ≤ p)
    (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hXi : Integrable (fun w => (∑ i, X w i ^ 2) ^ p) μ)
    (hYi : Integrable (fun w => (∑ i, Y w i ^ 2) ^ p) μ)
    (hXb : (∫ w, (∑ i, X w i ^ 2) ^ p ∂μ) ≤ A)
    (hYb : (∫ w, (∑ i, Y w i ^ 2) ^ p ∂μ) ≤ B) :
    Integrable (fun w => (1 + ‖X w‖ ^ 2 + ‖Y w‖ ^ 2) ^ p) μ ∧
      (∫ w, (1 + ‖X w‖ ^ 2 + ‖Y w‖ ^ 2) ^ p ∂μ) ≤
        (2 : ℝ) ^ p * (3 : ℝ) ^ (p - 1) * (1 + A + B) := by
  have hW : AEStronglyMeasurable (fun w => 1 + ‖X w‖ ^ 2 + ‖Y w‖ ^ 2) μ :=
    (aestronglyMeasurable_const.add ((continuous_pow 2).comp_aestronglyMeasurable hX.norm)).add
      ((continuous_pow 2).comp_aestronglyMeasurable hY.norm)
  have hpos (w : Ω) : 0 ≤ 1 + ‖X w‖ ^ 2 + ‖Y w‖ ^ 2 ∧ 0 ≤ (1 : ℝ) ∧
      0 ≤ (∑ i, X w i ^ 2) ∧ 0 ≤ ∑ i, Y w i ^ 2 :=
    ⟨by positivity, zero_le_one, Finset.sum_nonneg (fun _ _ => sq_nonneg _),
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)⟩
  have hb (w : Ω) : 1 + ‖X w‖ ^ 2 + ‖Y w‖ ^ 2 ≤
      2 * 1 + 2 * (∑ i, X w i ^ 2) + 2 * ∑ i, Y w i ^ 2 := by
    linarith [(hpos w).2.2.1, (hpos w).2.2.2,
      supNormSq_le_coordinate_sum (X w), supNormSq_le_coordinate_sum (Y w)]
  obtain ⟨hi, hI⟩ := stateEnergy_moment_of_majorization hp hW
    (Filter.Eventually.of_forall hpos) (Filter.Eventually.of_forall hb)
    (integrable_const ((1 : ℝ) ^ p)) hXi hYi
  refine ⟨hi, hI.trans ?_⟩
  simp only [Real.one_rpow, integral_const, probReal_univ, smul_eq_mul, mul_one]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_right hXb _) hYb) (by positivity)

/-- The literal quartic force difference has order δ^(q/2) when the state norm weights have
bounded 2q-moments and the state increments have order δ^q in their 2q-moments. -/
theorem quarticForce_sub_rpow_moment (K : ι → ι → ℝ) (g h : ι → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {μ : Measure Ω} {X Y : Ω → ι → ℝ} {q A B δ : ℝ},
      0 ≤ q → 0 ≤ A → 0 ≤ B → 0 ≤ δ →
      AEStronglyMeasurable X μ → AEStronglyMeasurable Y μ →
      Integrable (fun w => (1 + ‖X w‖ ^ 2 + ‖Y w‖ ^ 2) ^ (2 * q)) μ →
      Integrable (fun w => ‖X w - Y w‖ ^ (2 * q)) μ →
      (∫ w, (1 + ‖X w‖ ^ 2 + ‖Y w‖ ^ 2) ^ (2 * q) ∂μ) ≤ A →
      (∫ w, ‖X w - Y w‖ ^ (2 * q) ∂μ) ≤ B * δ ^ q →
      Integrable (fun w => ‖quarticForce K g h (X w) - quarticForce K g h (Y w)‖ ^ q) μ ∧
        (∫ w, ‖quarticForce K g h (X w) - quarticForce K g h (Y w)‖ ^ q ∂μ) ≤
          C ^ q * A ^ (1 / 2 : ℝ) * B ^ (1 / 2 : ℝ) * δ ^ (q / 2) := by
  obtain ⟨C, hC, hforce⟩ := quarticForce_sub_bound K g h
  refine ⟨C, hC, ?_⟩
  intro μ X Y q A B δ hq hA hB hδ hX hY hui hvi huM hvM
  have hc : Continuous (quarticForce K g h) := by
    unfold quarticForce
    fun_prop
  refine rpow_moment_of_product_envelope hq hC hA hB hδ ?_ ?_ ?_
    (fun _ => by positivity) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
    (Filter.Eventually.of_forall (fun w => hforce (X w) (Y w))) hui hvi huM hvM
  · exact (aestronglyMeasurable_const.add
      ((continuous_pow 2).comp_aestronglyMeasurable hX.norm)).add
      ((continuous_pow 2).comp_aestronglyMeasurable hY.norm)
  · exact (hX.sub hY).norm
  · exact ((hc.comp_aestronglyMeasurable hX).sub (hc.comp_aestronglyMeasurable hY)).norm

end C173
