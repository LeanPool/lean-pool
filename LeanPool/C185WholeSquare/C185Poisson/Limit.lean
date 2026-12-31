/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Poisson.Block
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Poisson block limits

Limit laws for independent Poisson blocks and their count distributions.
-/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Topology NNReal
namespace C185Poisson
variable {ι : Type*} [Fintype ι]

private theorem falling (j : ℕ) :
    Tendsto (fun n : ℕ => (n.descFactorial j : ℝ) / (n : ℝ)^j) atTop (𝓝 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h₁ : Tendsto (fun n : ℕ => 1 - (j : ℝ) * (1 / (n : ℝ))) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub
          (tendsto_one_div_atTop_nhds_zero_nat.const_mul (j:ℝ))
    convert (h₁.mul ih).congr' ?_ using 1
    · simp
    filter_upwards [eventually_ge_atTop j, eventually_ge_atTop 1] with n hj hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    simp only [Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_sub hj, pow_succ]
    field_simp

private theorem baselinePower {b : ℕ → ℕ} {z : ℕ → ℝ} {a : ℝ}
    (hb : Tendsto b atTop atTop)
    (h : Tendsto (fun t => (b t : ℝ) * z t) atTop (𝓝 a)) (j : ℕ) :
    Tendsto (fun t => (1-z t)^(b t-j)) atTop (𝓝 (Real.exp (-a))) := by
  have hn : ∀ᶠ t in atTop, (b t : ℝ) ≠ 0 := by
    filter_upwards [hb.eventually (eventually_ge_atTop 1)] with t ht
    exact_mod_cast (by omega : b t ≠ 0)
  have hz : Tendsto z atTop (𝓝 0) := by
    have hh := h.mul (tendsto_one_div_atTop_nhds_zero_nat.comp hb)
    simp only [mul_zero] at hh
    refine hh.congr' ?_
    filter_upwards [hn] with t ht
    dsimp
    field_simp
  let f := fun x : ℝ => Real.log (1-x)
  have hf : HasDerivAt f (-1) 0 := by
    unfold f
    convert (Real.hasDerivAt_log (x := 1-(0:ℝ)) (by norm_num)).comp 0
       ((hasDerivAt_const 0 (1:ℝ)).sub (hasDerivAt_id 0)) using 1 <;> norm_num
    rfl
  let slope := Function.update (fun x => (f x - f 0)/(x-0)) 0 (-1)
  have hs : Tendsto (fun t => slope (z t)) atTop (𝓝 (-1)) := by
    simpa [slope, Function.comp_def] using hf.continuousAt_div.tendsto.comp hz
  have hlog : Tendsto (fun t => (b t : ℝ) * f (z t)) atTop (𝓝 (-a)) := by
    have hh := h.mul hs
    rw [mul_neg_one] at hh
    refine hh.congr fun t => ?_
    by_cases h0 : z t = 0
    · simp [h0, f]
    · simp [slope, f, h0]
      field_simp
  have hbase : Tendsto (fun t => 1-z t) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hz
  have hpow : Tendsto (fun t => (1-z t)^(b t)) atTop (𝓝 (Real.exp (-a))) := by
    refine (Real.continuous_exp.continuousAt.tendsto.comp hlog).congr' ?_
    filter_upwards [hbase.eventually_const_lt (by norm_num : (0:ℝ)<1)] with t ht
    simp [f, Real.exp_natCast_mul, Real.exp_log ht]
  have hh := hpow.div (hbase.pow j) (by simp)
  simp only [one_pow, div_one] at hh
  refine hh.congr' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop j),
    hbase.eventually_const_lt (by norm_num : (0:ℝ)<1)] with t hj ht
  simp [pow_sub₀ _ ht.ne' hj, div_eq_mul_inv]

theorem occ_pointwise {b : ℕ → ℕ} {p : ℕ → ι → ℝ} {r : ι → ℝ≥0}
    (hb : Tendsto b atTop atTop)
    (hr : ∀ i, Tendsto (fun t => (b t : ℝ) * p t i) atTop (𝓝 (r i : ℝ))) (k : ι → ℕ) :
    Tendsto (fun t => occ (b t) (p t) k) atTop (𝓝 (pois r k)) := by
  classical
  have hq : Tendsto (fun t => (b t : ℝ) * q (p t)) atTop (𝓝 (∑ i, (r i : ℝ))) := by
    simpa [q, mul_sum] using tendsto_finsetSum univ (fun i _ => hr i)
  have hp := tendsto_finsetProd univ (fun i _ => (hr i).pow (k i))
  let D : ℝ := ∏ i, ((k i).factorial : ℝ)
  have hd : D ≠ 0 := by unfold D; positivity
  have hm : D * (Nat.multinomial univ k : ℝ) = (total k).factorial := by
    dsimp [D,total]
    exact_mod_cast Nat.multinomial_spec univ k
  have hh := ((((falling (total k)).comp hb).mul hp).mul (baselinePower hb hq (total
      k))).div_const D
  rw [pois_formula]
  convert hh.congr' ?_ using 1
  · simp only [one_mul, D]; rw [mul_comm (Real.exp _)]
  filter_upwards [hb.eventually (eventually_ge_atTop 1)] with t ht
  have hn : (b t : ℝ) ≠ 0 := by exact_mod_cast (by omega : b t ≠ 0)
  dsimp
  simp only [mul_pow, prod_mul_distrib, prod_pow_eq_pow_sum]
  unfold occ
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, ← hm]
  unfold total
  field_simp


end C185Poisson
