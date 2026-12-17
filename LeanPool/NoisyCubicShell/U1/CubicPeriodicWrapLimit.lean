/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.CubicPeriodicWrapBound
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Order.Filter.AtTopBot.Basic

/-! # Cubic Periodic Wrap Limit -/

@[expose] public section

namespace U1.Chi
open Filter Finset
open scoped Topology
noncomputable section

/-- Exact integer cube-root cutoff used in the selected torus construction. -/
def cubicWrapCutoff (N : ℕ) : ℕ :=
  Nat.findGreatest (fun l => l ^ 3 ≤ N) N

theorem cubicWrapCutoff_lower_pow (N : ℕ) : (cubicWrapCutoff N) ^ 3 ≤ N :=
  by
  unfold cubicWrapCutoff
  exact Nat.findGreatest_spec (P := fun l : ℕ => l ^ 3 ≤ N) (m := 0) (Nat.zero_le _) (by simp)

theorem nat_self_le_cube (n : ℕ) : n ≤ n ^ 3 :=
  by
  by_cases h : n = 0
  · simp [h]
  · have h₁ : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h
    simpa [pow_succ] using (Nat.pow_le_pow_left h₁ 2 |> Nat.mul_le_mul_right n)

theorem cubicWrapCutoff_upper_pow (N : ℕ) : N < (cubicWrapCutoff N + 1) ^ 3 :=
  by
  by_cases hN : cubicWrapCutoff N + 1 ≤ N
  · exact
      Nat.lt_of_not_ge
        (Nat.findGreatest_is_greatest (P := fun l : ℕ => l ^ 3 ≤ N)
          (Nat.lt_succ_self (cubicWrapCutoff N)) hN)
  · exact (Nat.lt_of_not_ge hN).trans_le (nat_self_le_cube _)

theorem cubicWrapCutoff_tendsto : Tendsto cubicWrapCutoff atTop atTop :=
  by
  apply tendsto_atTop.mpr
  intro m
  refine eventually_atTop.2 ⟨m ^ 3, fun N hN => ?_⟩
  by_contra! h
  have hx : cubicWrapCutoff N + 1 ≤ m := h
  have hy := Nat.pow_le_pow_left hx 3
  exact (not_lt_of_ge (hy.trans hN)) (cubicWrapCutoff_upper_pow N)

theorem cubicWrapCutoff_legal {N : ℕ} (hN : 8 ≤ N) : 2 * cubicWrapCutoff N + 1 ≤ N :=
  by
  let l := cubicWrapCutoff N
  have hℓ : l ^ 3 ≤ N := cubicWrapCutoff_lower_pow N
  by_cases h : 2 ≤ l
  · have hf : 4 ≤ l ^ 2 := Nat.pow_le_pow_left h 2
    have he : 4 * l ≤ l ^ 3 := by simpa [pow_succ] using Nat.mul_le_mul_right l hf
    omega
  · omega

/-- The geometric factor in the exact finite wrapping estimate dominates the
volume polynomial for the manuscript's cube-root cutoff. -/
theorem cubicWrapping_envelope_tendsto (r : ℝ) (hr : 0 ≤ r) (hr' : r < 1) :
    Tendsto (fun N : ℕ => 2 * (N : ℝ) ^ 3 * (r ^ cubicWrapCutoff N / (1 - r))) atTop (𝓝 0) :=
  by
  have ht : Tendsto (fun l : ℕ => (l : ℝ) ^ 9 * r ^ l) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 9 (by simpa [abs_of_nonneg hr] using hr')
  have ht' :
    Tendsto
      (fun N : ℕ =>
        (2 * (2 : ℝ) ^ 9 / (1 - r)) * ((cubicWrapCutoff N : ℝ) ^ 9 * r ^ cubicWrapCutoff N))
      atTop (𝓝 0) :=
    by simpa using (ht.comp cubicWrapCutoff_tendsto).const_mul (2 * (2 : ℝ) ^ 9 / (1 - r))
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
      (Eventually.of_forall fun N => by positivity) ?_
  filter_upwards [cubicWrapCutoff_tendsto.eventually (eventually_ge_atTop (1 : ℕ))] with N h
  have hN : (N : ℝ) ≤ ((cubicWrapCutoff N : ℝ) + 1) ^ 3 := by
    exact_mod_cast (cubicWrapCutoff_upper_pow N).le
  have hL : (1 : ℝ) ≤ (cubicWrapCutoff N : ℝ) := by exact_mod_cast h
  have hB : (N : ℝ) ^ 3 ≤ (2 * (cubicWrapCutoff N : ℝ)) ^ 9 := by
    calc
      _ ≤ (((cubicWrapCutoff N : ℝ) + 1) ^ 3) ^ 3 := pow_le_pow_left₀ (by positivity) hN _
      _ = ((cubicWrapCutoff N : ℝ) + 1) ^ 9 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ ≤ 2 * (2 * (cubicWrapCutoff N : ℝ)) ^ 9 * (r ^ cubicWrapCutoff N / (1 - r)) := by gcongr
    _ = _ := by rw [mul_pow]; ring

/-- Verified wrapping-suppression limit for the actual Gibbs law at any low fixed
positive temperature obeying the displayed sufficient activity condition. -/
theorem torus_physical_wrapping_probability_tendsto (J β : ℝ)
    (hsmall : (2916 : ℝ) * Real.exp (-2 * β * J) < 1) :
    Tendsto
      (fun n : ℕ => by
        let N := n + 1
        letI : NeZero N := ⟨Nat.succ_ne_zero n⟩
        exact
          U1.OpenFace.finiteEventMass (torusGibbsMass N J β)
            (hasLargeTorusComponent N (cubicWrapCutoff N)))
      atTop (𝓝 (0 : ℝ)) :=
  by
  let r := (2916 : ℝ) * Real.exp (-2 * β * J)
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have ht := cubicWrapping_envelope_tendsto r hr hsmall
  have hs : Tendsto (fun n : ℕ => n + 1) atTop atTop := tendsto_add_atTop_nat 1
  have he :
    Tendsto
      (fun n : ℕ =>
        Real.exp (2 * ((n + 1 : ℕ) : ℝ) ^ 3 * (r ^ cubicWrapCutoff (n + 1) / (1 - r))) - 1)
      atTop (𝓝 0) :=
    by
    have hh := (Real.continuous_exp.tendsto (0 : ℝ)).comp (ht.comp hs)
    have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa [Function.comp_def] using hh.sub hc
  refine
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
      (Eventually.of_forall fun n => ?_) ?_
  · let N := n + 1
    let : NeZero N := ⟨Nat.succ_ne_zero n⟩
    exact
      U1.OpenFace.finiteEventMass_nonneg _
        (fun q => by
          rw [torusGibbsMass_eq_normalized_weight]
          exact torusSyndromeLaw_nonneg _ _ (Real.exp_nonneg _) q)
        _
  · filter_upwards [eventually_ge_atTop (7 : ℕ)] with n hn
    let N := n + 1
    let : NeZero N := ⟨Nat.succ_ne_zero n⟩
    have hh : (torusGibbsMass N J β) = torusSyndromeLaw N (Real.exp (-2 * β * J)) :=
      funext (torusGibbsMass_eq_normalized_weight N J β)
    change
      U1.OpenFace.finiteEventMass (torusGibbsMass N J β)
          (hasLargeTorusComponent N (cubicWrapCutoff N)) ≤
        _
    rw [hh]
    exact
      torus_wrapping_probability_native N (cubicWrapCutoff N)
        (cubicWrapCutoff_legal (by dsimp [N]; omega)) (Real.exp (-2 * β * J))
        (Real.exp_nonneg _) hsmall

end
end U1.Chi
