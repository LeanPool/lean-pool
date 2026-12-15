/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Poisson limits from binomial moments

If the binomial moments `E[C(Z,k)]` of a family of `ℕ`-valued random variables converge to the
Poisson values `μ ^ k / k!` for every `k`, then `P(Z = 0) → exp (-μ)`.

The proof uses the Bonferroni inequalities
`∑_{k < 2K+2} (-1)^k C(z,k) ≤ [z = 0] ≤ ∑_{k < 2K+1} (-1)^k C(z,k)`,
averaged over the (finite, uniform) probability space, and a squeeze argument using that the
partial sums of `∑ (-μ)^k / k!` converge to `exp (-μ)`.
-/

@[expose] public section

namespace SharpSingularity

open Finset Filter Topology

/-- Bonferroni inequalities for a single natural number `z`. -/
theorem bonferroni_choose (z K : ℕ) :
    (∑ k ∈ range (2 * K + 2), (-1 : ℝ) ^ k * (z.choose k : ℝ)) ≤ (if z = 0 then 1 else 0) ∧
      (if z = 0 then (1 : ℝ) else 0) ≤ ∑ k ∈ range (2 * K + 1), (-1 : ℝ) ^ k * (z.choose k : ℝ)
        := by
  cases z with
  | zero => simp [Finset.sum_range_succ']
  | succ n =>
    have hR : ∀ m, (∑ k ∈ range (m + 1), (-1 : ℝ) ^ k * ((n + 1).choose k : ℝ)) =
        (-1) ^ m * (n.choose m : ℝ) := by
      intro m
      have := @Int.alternating_sum_range_choose_eq_choose n m
      exact_mod_cast this
    simp only [Nat.add_one_ne_zero, ite_false]
    refine ⟨?_, ?_⟩
    · rw [show 2 * K + 2 = (2 * K + 1) + 1 by ring, hR, pow_succ, pow_mul]
      simp
    · rw [hR, pow_mul]
      simp

open Filter Topology in
/-- If all binomial moments `E[C(Z,k)]` converge to the Poisson values `μ^k / k!`, then
`P(Z = 0) → exp (-μ)`. Expectations are uniform averages over finite sets `S i`
(with the convention `x / 0 = 0`). -/
theorem tendsto_prob_eq_zero_of_binomial_moments {ι : Type*} {l : Filter ι}
    {β : ι → Type*} (S : ∀ i, Finset (β i)) (Z : ∀ i, β i → ℕ) (μ : ℝ)
    (h : ∀ k : ℕ, Tendsto (fun i => (∑ x ∈ S i, ((Z i x).choose k : ℝ)) / (S i).card) l
      (𝓝 (μ ^ k / k.factorial))) :
    Tendsto (fun i => (((S i).filter fun x => Z i x = 0).card : ℝ) / (S i).card) l
      (𝓝 (Real.exp (-μ))) := by
  -- averaged binomial moments and their alternating partial sums
  set A : ι → ℕ → ℝ := fun i k => (∑ x ∈ S i, ((Z i x).choose k : ℝ)) / (S i).card with hA
  set L : ι → ℕ → ℝ := fun i m => ∑ k ∈ range m, (-1 : ℝ) ^ k * A i k with hLdef
  set T : ℕ → ℝ := fun m => ∑ k ∈ range m, (-1 : ℝ) ^ k * (μ ^ k / k.factorial) with hTdef
  have hL : ∀ i m, L i m =
      (∑ x ∈ S i, ∑ k ∈ range m, (-1 : ℝ) ^ k * ((Z i x).choose k : ℝ)) / (S i).card := by
    intro i m
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← mul_div_assoc, Finset.mul_sum]
  have hP : ∀ i, (((S i).filter fun x => Z i x = 0).card : ℝ) / (S i).card =
      (∑ x ∈ S i, if Z i x = 0 then (1 : ℝ) else 0) / (S i).card := by
    intro i
    rw [Finset.natCast_card_filter]
  have hlow : ∀ i K, L i (2 * K + 2) ≤
      (((S i).filter fun x => Z i x = 0).card : ℝ) / (S i).card := by
    intro i K
    rw [hL, hP]
    gcongr with x hx
    exact (bonferroni_choose (Z i x) K).1
  have hup : ∀ i K, (((S i).filter fun x => Z i x = 0).card : ℝ) / (S i).card ≤
      L i (2 * K + 1) := by
    intro i K
    rw [hL, hP]
    gcongr with x hx
    exact (bonferroni_choose (Z i x) K).2
  -- convergence of the averaged partial sums for fixed `m`
  have hLim : ∀ m, Tendsto (fun i => L i m) l (𝓝 (T m)) := by
    intro m
    exact tendsto_finsetSum _ fun k _ => (h k).const_mul _
  -- convergence of the partial sums of the exponential series
  have hT : Tendsto T atTop (𝓝 (Real.exp (-μ))) := by
    have hs := (NormedSpace.expSeries_div_hasSum_exp (-μ)).tendsto_sum_nat
    rw [← Real.exp_eq_exp_ℝ] at hs
    refine hs.congr fun m => Finset.sum_congr rfl fun k _ => ?_
    rw [neg_pow, mul_div_assoc]
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (lt_mem_nhds ha))
    have hK : a < T (2 * N + 2) := hN _ (by omega)
    filter_upwards [(hLim (2 * N + 2)).eventually (lt_mem_nhds hK)] with i hi
    exact hi.trans_le (hlow i N)
  · obtain ⟨N, hN⟩ := eventually_atTop.1 (hT.eventually (gt_mem_nhds ha))
    have hK : T (2 * N + 1) < a := hN _ (by omega)
    filter_upwards [(hLim (2 * N + 1)).eventually (gt_mem_nhds hK)] with i hi
    exact (hup i N).trans_lt hi

end SharpSingularity
