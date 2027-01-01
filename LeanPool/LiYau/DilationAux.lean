/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import LeanPool.LiYau.LocalPI

/-!
# Lemma `remove-dilation`: auxiliary estimates

* `avg_sub_rpow_le` : `|f_U - a|^p ≤ μ(U)⁻¹ ∫_U |f - a|^p` (Jensen);
* `measurable_measure_ball` : `x ↦ μ(B(x,ρ))` is measurable;
* `finite_holder` : `(Σ c_j a_j)^p ≤ (Σ c_j)^{p-1} Σ c_j a_j^p`;
* `lintegral_F_le` : `∫_B μ(B(x,ρ))⁻¹ ∫_{B ∩ B(x,ρ)} h dμ dμ(x) ≤ M ∫_B h` under
  `μ(B(z,ρ)) ≤ M μ(B(x,ρ))` for `d(x,z) < ρ`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Metric Function
open scoped ENNReal

namespace LiYau



variable {α : Type*} [MetricSpace α] [MeasurableSpace α] {μ : Measure α}

omit [MetricSpace α] in
/-- Jensen for averages: `|f_U - a|^p ≤ μ(U)⁻¹ ∫_U |f - a|^p`. -/
theorem avg_sub_rpow_le {U : Set α} (hU0 : μ U ≠ 0) (hUT : μ U ≠ ⊤) {f : α → ℝ}
    (hf : IntegrableOn f U μ) (a : ℝ) {p : ℝ} (hp : 1 ≤ p) :
    ENNReal.ofReal |(⨍ y in U, f y ∂μ) - a| ^ p ≤
      (μ U)⁻¹ * ∫⁻ y in U, ENNReal.ofReal |f y - a| ^ p ∂μ := by
  have hp0 : 0 < p := by linarith
  have hmU : 0 < (μ U).toReal := ENNReal.toReal_pos hU0 hUT
  have hfa : IntegrableOn (fun y => f y - a) U μ := hf.sub (integrableOn_const hUT)
  have e : (⨍ y in U, f y ∂μ) - a = ((μ U).toReal)⁻¹ * ∫ y in U, (f y - a) ∂μ := by
    rw [setAverage_eq, smul_eq_mul, integral_sub hf (integrableOn_const hUT),
      setIntegral_const, smul_eq_mul, measureReal_def, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hmU.ne', one_mul]
  have h1 : ENNReal.ofReal |(⨍ y in U, f y ∂μ) - a| ≤
      (μ U)⁻¹ * ∫⁻ y in U, ENNReal.ofReal |f y - a| ∂μ := by
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr hmU), ENNReal.ofReal_mul (inv_nonneg.mpr hmU.le),
      ENNReal.ofReal_inv_of_pos hmU, ENNReal.ofReal_toReal hUT]
    refine mul_le_mul' le_rfl ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hfa.abs (Eventually.of_forall fun y => abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (abs_integral_le_integral_abs)
  have hJ := lintegral_rpow_le_measure (μ := μ) (s := U)
    (h := fun y => ENNReal.ofReal |f y - a|)
    (ENNReal.measurable_ofReal.comp_aemeasurable hfa.aemeasurable.abs) hp
  have hpos : μ U ^ p ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hU0) hUT).ne'
  have hfin : μ U ^ p ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hp0.le hUT
  calc ENNReal.ofReal |(⨍ y in U, f y ∂μ) - a| ^ p
      ≤ ((μ U)⁻¹ * ∫⁻ y in U, ENNReal.ofReal |f y - a| ∂μ) ^ p :=
        ENNReal.rpow_le_rpow h1 hp0.le
    _ = (μ U ^ p)⁻¹ * (∫⁻ y in U, ENNReal.ofReal |f y - a| ∂μ) ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.inv_rpow]
    _ ≤ (μ U ^ p)⁻¹ * (μ U ^ (p - 1) * ∫⁻ y in U, ENNReal.ofReal |f y - a| ^ p ∂μ) :=
        mul_le_mul' le_rfl hJ
    _ = (μ U)⁻¹ * ∫⁻ y in U, ENNReal.ofReal |f y - a| ^ p ∂μ := by
        have h2 : μ U ^ p = μ U ^ (p - 1) * μ U := by
          conv_lhs => rw [show p = (p - 1) + 1 by ring]
          rw [ENNReal.rpow_add_of_nonneg (x := μ U) (p - 1) 1 (by linarith) zero_le_one,
            ENNReal.rpow_one]
        rw [← mul_assoc, h2, ENNReal.mul_inv (Or.inr hUT) (Or.inr hU0), mul_assoc _ (μ U)⁻¹,
          mul_comm (μ U)⁻¹, ← mul_assoc, ENNReal.inv_mul_cancel
            (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hU0) hUT).ne'
            (ENNReal.rpow_ne_top_of_nonneg (by linarith) hUT), one_mul]

/-- Finite Hölder: `(Σ c_j a_j)^p ≤ (Σ c_j)^{p-1} Σ c_j a_j^p`. -/
theorem finite_holder (s : Finset ℕ) (c a : ℕ → ℝ≥0∞) {p : ℝ} (hp : 1 ≤ p) :
    (∑ j ∈ s, c j * a j) ^ p ≤ (∑ j ∈ s, c j) ^ (p - 1) * ∑ j ∈ s, c j * a j ^ p := by
  rcases hp.eq_or_lt with rfl | hp1
  · simp
  set q : ℝ := (1 - p⁻¹)⁻¹ with hq
  have hp0 : 0 < p := by linarith
  have hpinv : p⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have hq0 : 0 < q := inv_pos.mpr (by linarith)
  have hpq : q.HolderConjugate p := by
    refine Real.holderConjugate_iff.mpr ⟨?_, ?_⟩
    · rw [hq]; exact one_lt_inv₀ (by linarith) |>.mpr (by linarith [inv_pos.mpr hp0])
    · rw [hq, inv_inv]; ring
  have h1q : 1 / q = 1 - p⁻¹ := by rw [hq, one_div, inv_inv]
  have hsum : 1 / q + 1 / p = 1 := by rw [h1q, one_div]; ring
  have hpdq : 1 / q * p = p - 1 := by rw [h1q, sub_mul, one_mul, inv_mul_cancel₀ hp0.ne']
  have hH := ENNReal.inner_le_Lp_mul_Lq s (fun j => c j ^ (1 / q)) (fun j => c j ^ (1 / p) * a j)
    hpq
  have e1 : ∀ j, c j ^ (1 / q) * (c j ^ (1 / p) * a j) = c j * a j := by
    intro j
    rw [← mul_assoc, ← ENNReal.rpow_add_of_nonneg (1 / q) (1 / p) (one_div_pos.mpr hq0).le
      (one_div_pos.mpr hp0).le, hsum, ENNReal.rpow_one]
  have e2 : ∀ j, (c j ^ (1 / q)) ^ q = c j := by
    intro j; rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one]
  have e3 : ∀ j, (c j ^ (1 / p) * a j) ^ p = c j * a j ^ p := by
    intro j
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
  simp only [e1, e2, e3] at hH
  calc (∑ j ∈ s, c j * a j) ^ p
      ≤ ((∑ j ∈ s, c j) ^ (1 / q) * (∑ j ∈ s, c j * a j ^ p) ^ (1 / p)) ^ p :=
        ENNReal.rpow_le_rpow hH hp0.le
    _ = (∑ j ∈ s, c j) ^ (p - 1) * ∑ j ∈ s, c j * a j ^ p := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          hpdq, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]

variable [OpensMeasurableSpace α] [SecondCountableTopology α] [SFinite μ]

/-- `x ↦ μ(B(x,ρ))` is measurable. -/
theorem measurable_measure_ball' (ρ : ℝ) : Measurable fun x => μ (ball x ρ) := by
  have hs : MeasurableSet {q : α × α | dist q.1 q.2 < ρ} :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have := measurable_measure_prodMk_left (ν := μ) hs
  have e : (fun x => μ (ball x ρ)) =
      fun x => μ (Prod.mk x ⁻¹' {q : α × α | dist q.1 q.2 < ρ}) := by
    funext x; congr 1; ext z
    simp only [mem_ball, mem_preimage, Set.mem_ofPred_eq, dist_comm]
  rw [e]; exact this

/-- The Fubini bound for `F(x) = μ(B(x,ρ))⁻¹ ∫_{B ∩ B(x,ρ)} h dμ`. -/
theorem lintegral_F_le {B : Set α} {ρ : ℝ} {M : ℝ≥0∞}
    {h : α → ℝ≥0∞} (hh : Measurable h)
    (hV : ∀ x z, dist x z < ρ → μ (ball z ρ) ≤ M * μ (ball x ρ))
    (hpos : ∀ x, μ (ball x ρ) ≠ 0) (hfin : ∀ x, μ (ball x ρ) ≠ ⊤) :
    ∫⁻ x in B, (μ (ball x ρ))⁻¹ * ∫⁻ z in B, (ball x ρ).indicator h z ∂μ ∂μ ≤
      M * ∫⁻ z in B, h z ∂μ := by
  have hs : MeasurableSet {q : α × α | dist q.1 q.2 < ρ} :=
    (isOpen_lt continuous_dist continuous_const).measurableSet
  have hVm : Measurable fun x => (μ (ball x ρ))⁻¹ := (measurable_measure_ball' ρ).inv
  set k : α × α → ℝ≥0∞ := fun q =>
    (μ (ball q.1 ρ))⁻¹ * ({q : α × α | dist q.1 q.2 < ρ}.indicator (fun q => h q.2) q) with hk
  have hkm : Measurable k :=
    (hVm.comp measurable_fst).mul ((hh.comp measurable_snd).indicator hs)
  have eq1 : ∀ x, (μ (ball x ρ))⁻¹ * ∫⁻ z in B, (ball x ρ).indicator h z ∂μ =
      ∫⁻ z in B, k (x, z) ∂μ := by
    intro x
    rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (hpos x))]
    refine lintegral_congr fun z => ?_
    have hiff : z ∈ ball x ρ ↔ dist x z < ρ := by rw [mem_ball, dist_comm]
    simp only [hk]
    by_cases hxz : dist x z < ρ
    · rw [Set.indicator_of_mem (hiff.mpr hxz),
        Set.indicator_of_mem (show (x, z) ∈ {q : α × α | dist q.1 q.2 < ρ} from hxz)]
    · rw [Set.indicator_of_notMem (fun h' => hxz (hiff.mp h')),
        Set.indicator_of_notMem (show (x, z) ∉ {q : α × α | dist q.1 q.2 < ρ} from hxz)]
  simp_rw [eq1]
  rw [lintegral_lintegral_swap (hkm.aemeasurable)]
  have hz : ∀ z, ∫⁻ x in B, k (x, z) ∂μ ≤ M * h z := by
    intro z
    calc ∫⁻ x in B, k (x, z) ∂μ
        ≤ ∫⁻ x, (ball z ρ).indicator (fun _ => M * (μ (ball z ρ))⁻¹ * h z) x ∂μ := by
          refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun x => ?_)
          by_cases hxz : dist x z < ρ
          · have hm : x ∈ ball z ρ := hxz
            simp only [hk]
            rw [Set.indicator_of_mem hm,
              Set.indicator_of_mem (show (x, z) ∈ {q : α × α | dist q.1 q.2 < ρ} from hxz)]
            refine mul_le_mul' ?_ le_rfl
            calc (μ (ball x ρ))⁻¹ = (μ (ball x ρ))⁻¹ * μ (ball z ρ) * (μ (ball z ρ))⁻¹ := by
                  rw [mul_assoc, ENNReal.mul_inv_cancel (hpos z) (hfin z), mul_one]
              _ ≤ (μ (ball x ρ))⁻¹ * (M * μ (ball x ρ)) * (μ (ball z ρ))⁻¹ :=
                  mul_le_mul' (mul_le_mul' le_rfl (hV x z hxz)) le_rfl
              _ = M * (μ (ball z ρ))⁻¹ := by
                  rw [mul_comm M, ← mul_assoc, ENNReal.inv_mul_cancel (hpos x) (hfin x), one_mul]
          · simp only [hk]
            rw [Set.indicator_of_notMem (show (x, z) ∉ {q : α × α | dist q.1 q.2 < ρ} from hxz),
              mul_zero]
            exact bot_le
      _ = M * h z := by
          rw [lintegral_indicator_const measurableSet_ball, mul_assoc, mul_assoc,
            mul_comm (h z), ← mul_assoc ((μ (ball z ρ))⁻¹),
              ENNReal.inv_mul_cancel (hpos z) (hfin z),
            one_mul]
  calc ∫⁻ z in B, ∫⁻ x in B, k (x, z) ∂μ ∂μ ≤ ∫⁻ z in B, M * h z ∂μ := lintegral_mono hz
    _ = M * ∫⁻ z in B, h z ∂μ := lintegral_const_mul _ hh

end LiYau
