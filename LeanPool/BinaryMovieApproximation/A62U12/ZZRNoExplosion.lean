/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZQEntranceBudget

/-! At a pending tape the deficit of the constant-one stopped payoff is the
survival mass. Its decreasing sequence has a tail controlled by the actual
reached-count recursion; no pre-existing path space or a.s. nonexplosion. -/

@[expose] public section
noncomputable section

namespace A62U12.Bridge
open A62U12.Window MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
variable {H Z : Type*} [MeasurableSpace H] [MeasurableSpace Z]
/-- Recursive mass of histories still pending inside the window after the indicated number of
steps. -/
def pending (μ : Measure Z) (f : H × Z → ℝ≥0∞) (step : H × Z → H)
    (time : H → ℝ) (W : ℝ) : ℕ → H → ℝ≥0∞
  | 0,h => if time h≤W then 1 else 0
  | n+1,h => if time h≤W then row μ f step (pending μ f step time W n) h else 0
theorem pending_meas (μ : Measure Z) [SFinite μ] {f : H × Z → ℝ≥0∞} {step : H × Z → H}
    {time : H → ℝ}
    (mf : Measurable f) (ms : Measurable step) (mt : Measurable time) (W : ℝ) (n : ℕ) :
    Measurable (pending μ f step time W n) := by
  induction n with
  | zero =>
    exact Measurable.ite (measurableSet_le mt measurable_const) measurable_const measurable_const
  | succ n ih =>
    exact Measurable.ite (measurableSet_le mt measurable_const) (row_meas μ mf ms
        ih) measurable_const
theorem pending_partition (μ : Measure Z) [SFinite μ] {f : H × Z → ℝ≥0∞} {step : H × Z → H} {time :
    H → ℝ}
    (mf : Measurable f) (ms : Measurable step) (mt : Measurable time)
    (mass : ∀ h, (∫⁻ z, f (h, z) ∂μ) = 1) (W : ℝ) (n : ℕ) (h : H) :
    value μ f step time W 1 n h + pending μ f step time W n h=1 := by
  induction n generalizing h with
  | zero => by_cases p : time h≤W <;> simp [value,pending,p]
  | succ n ih =>
    by_cases p : time h≤W
    · simp only [value,pending,p,ite_true,row]
      rw [←lintegral_add_left (f:=fun z => f (h,z)*value μ f step time W 1 n (step (h,z)))
        ((mf.comp measurable_prodMk_left).mul ((value_meas μ W mf ms mt measurable_const n).comp
        (ms.comp measurable_prodMk_left)))]
      simp_rw [←mul_add,ih,mul_one];exact mass h
    · simp [value,pending,p]
theorem pending_count (μ : Measure Z) [SFinite μ] {f : H × Z → ℝ≥0∞} {step : H × Z → H}
    {time : H → ℝ}
    (mf : Measurable f) (ms : Measurable step) (mt : Measurable time)
    (mass : ∀ h, (∫⁻ z, f (h, z) ∂μ) = 1) (W : ℝ) (n : ℕ) (h : H) :
    (n:ℝ≥0∞)*pending μ f step time W n h ≤ count μ f step time W n h := by
  induction n generalizing h with
  | zero => simp [count]
  | succ n ih =>
    have pp := pending_partition μ mf ms mt mass W (n+1) h
    have p1 : pending μ f step time W (n+1) h≤1 := pp ▸ le_add_left le_rfl
    by_cases p : time h≤W
    · rw [Nat.cast_succ,add_mul,one_mul,add_comm]
      apply add_le_add p1
        (show (n:ℝ≥0∞)*pending μ f step time W (n+1) h ≤ row μ f step
          (count μ f step time W n) h from ?_) |>.trans_eq
          (by simp [count,p])
      simp only [pending,p,ite_true,row]
      rw [←lintegral_const_mul (f:=fun z => f (h,z)*pending μ f step time W n (step (h,z))) _
        ((mf.comp measurable_prodMk_left).mul ((pending_meas μ mf ms mt W n).comp
        (ms.comp measurable_prodMk_left)))]
      apply lintegral_mono; intro z; dsimp only; rw [mul_left_comm];exact mul_le_mul_right (ih _) _
    · simp [count,pending,p]
theorem stopped_total (μ : Measure Z) [SFinite μ] {f : H × Z → ℝ≥0∞} {step : H × Z → H}
    {time : H → ℝ}
    (mf : Measurable f) (ms : Measurable step) (mt : Measurable time)
    (mass : ∀ h, (∫⁻ z, f (h, z) ∂μ) = 1) (W : ℝ) (h : H)
    {C : ℝ≥0∞} (hC : C ≠ ⊤) (bound : ∀ n, count μ f step time W n h ≤ C) :
    (⨆ n,value μ f step time W 1 n h)=1 := by
  let v := fun n => value μ f step time W 1 n h
  let S := ⨆ n,v n
  have upper : S≤1 := iSup_le (fun n => value_le_one _ _ _ _ _ _ (fun x => (mass x).le)
    (fun _ => le_rfl) n h)
  have low (n : ℕ) : 1-S≤pending μ f step time W n h := by
    apply tsub_le_iff_right.mpr
    rw [←pending_partition μ mf ms mt mass W n h,add_comm]
    exact add_le_add_right (le_iSup v n) _
  have b (n : ℕ) : (n:ℝ≥0∞)*(1-S)≤C :=
    (mul_le_mul_right (low n) _).trans ((pending_count μ mf ms mt mass W n h).trans (bound n))
  have sup : (⊤:ℝ≥0∞)*(1-S)≤C := by
    rw [←ENNReal.iSup_natCast,ENNReal.iSup_mul];exact iSup_le b
  by_contra bad
  have e : 1-S≠0 := fun eq => bad (le_antisymm upper (tsub_eq_zero_iff_le.mp eq))
  rw [ENNReal.top_mul e] at sup
  exact hC (top_unique sup)
end A62U12.Bridge
