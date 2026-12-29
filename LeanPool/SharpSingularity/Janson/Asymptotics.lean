/-
Copyright (c) 2026 Yuhao Lei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yuhao Lei
-/

module

public import LeanPool.SharpSingularity.Pairing.Pattern
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Asymptotics of pairing ratios

`pairRatio N m = pairCount (N - 2m) / pairCount N` is the probability that a fixed partial
matching of `m` pairs is contained in a uniform pairing of `N` stubs. We prove the bound
`pairRatio N m ≤ (2/N)^m` (for `4m ≤ N`), the limit `N^m · pairRatio N m → 1`, and the
main-term limit `C(L,a) C(D,b) pairRatio N (a + 2b) → λ^a/a! · (λ²)^b/b!` when
`L/N → λ` and `D/N² → λ²`.
-/

@[expose] public section

namespace SharpSingularity
open Finset Filter Topology

/-- Probability that a fixed partial matching of `m` pairs is contained in a uniform pairing
of `N` stubs. -/
noncomputable def pairRatio (N m : ℕ) : ℝ := (pairCount (N - 2 * m) : ℝ) / pairCount N

theorem pairRatio_nonneg (N m : ℕ) : 0 ≤ pairRatio N m :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- Closed form: `pairRatio N m = (∏_{j<m} (N - 1 - 2j))⁻¹` for `N` even and `2m ≤ N`. -/
theorem pairRatio_eq_inv_prod {N m : ℕ} (hN : Even N) (h : 2 * m ≤ N) :
    pairRatio N m = (∏ j ∈ range m, ((N : ℝ) - 1 - 2 * j))⁻¹ := by
  have hpos : (0 : ℝ) < pairCount (N - 2 * m) := by
    have : Even (N - 2 * m) := by
      obtain ⟨k, hk⟩ := hN
      exact ⟨k - m, by omega⟩
    exact_mod_cast pairCount_pos this
  have hcast : ((∏ j ∈ range m, (N - 1 - 2 * j) : ℕ) : ℝ) =
      ∏ j ∈ range m, ((N : ℝ) - 1 - 2 * j) := by
    rw [Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    have hj := mem_range.mp hj
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    ring
  unfold pairRatio
  rw [pairCount_eq_prod_mul h, Nat.cast_mul, hcast, div_mul_eq_div_div_swap, div_self hpos.ne',
    one_div]

theorem pairRatio_le {N m : ℕ} (hN : Even N) (h : 4 * m ≤ N) :
    pairRatio N m ≤ (2 / N) ^ m := by
  rw [pairRatio_eq_inv_prod hN (by omega), ← prod_inv_distrib]
  have hNr : (4 * m : ℝ) ≤ N := by exact_mod_cast h
  calc ∏ j ∈ range m, ((N : ℝ) - 1 - 2 * j)⁻¹ ≤ ∏ _j ∈ range m, (2 / (N : ℝ)) := by
        refine prod_le_prod₀ (fun j hj => ?_) (fun j hj => ?_)
        · have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.mp hj
          exact inv_nonneg.mpr (by linarith)
        · have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.mp hj
          have ha : (0 : ℝ) < N - 1 - 2 * j := by linarith
          have hN0 : (0 : ℝ) < N := by linarith
          rw [inv_eq_one_div, div_le_div_iff₀ ha hN0]
          linarith
    _ = (2 / N) ^ m := by rw [prod_const, card_range]

/-- Real form of a binomial coefficient: `C(n, a) = (∏_{j<a} (n - j)) / a!`. -/
theorem cast_choose_eq_prod_div (n a : ℕ) :
    (n.choose a : ℝ) = (∏ j ∈ range a, ((n : ℝ) - j)) / a.factorial := by
  rw [Nat.cast_choose_eq_descPochhammer_div, descPochhammer_eval_eq_prod_range]

/-- If `X/M → μ` with `M → ∞`, then `C(X, a)/M^a → μ^a/a!`. -/
theorem tendsto_choose_div_pow {ι : Type*} {l : Filter ι} (X : ι → ℕ) (M : ι → ℝ)
    (hM : Tendsto M l atTop) (μ : ℝ) (h : Tendsto (fun i => (X i : ℝ) / M i) l (𝓝 μ))
    (a : ℕ) :
    Tendsto (fun i => ((X i).choose a : ℝ) / M i ^ a) l (𝓝 (μ ^ a / a.factorial)) := by
  have hfun : (fun i => ((X i).choose a : ℝ) / M i ^ a) =
      fun i => (∏ j ∈ range a, ((X i : ℝ) / M i - j / M i)) / a.factorial := by
    funext i
    simp_rw [← sub_div]
    rw [cast_choose_eq_prod_div, prod_div_distrib, prod_const, card_range, div_right_comm]
  rw [hfun]
  refine Tendsto.div_const ?_ _
  have : μ ^ a = ∏ _j ∈ range a, (μ - 0) := by rw [prod_const, card_range, sub_zero]
  rw [this]
  refine tendsto_finsetProd _ fun j _ => h.sub ?_
  exact Tendsto.div_atTop tendsto_const_nhds hM

/-- For fixed `m`, `N^m · pairRatio N m → 1` as `N → ∞` through even values. -/
theorem tendsto_pow_mul_pairRatio {ι : Type*} {l : Filter ι} (N : ι → ℕ)
    (hN : ∀ i, Even (N i)) (hlim : Tendsto N l atTop) (m : ℕ) :
    Tendsto (fun i => (N i : ℝ) ^ m * pairRatio (N i) m) l (𝓝 1) := by
  have hR : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hlim
  have hev : ∀ᶠ i in l, ∏ j ∈ range m, (1 - (1 + 2 * (j : ℝ)) / N i)⁻¹ =
      (N i : ℝ) ^ m * pairRatio (N i) m := by
    filter_upwards [hlim.eventually (eventually_ge_atTop (4 * m + 1))] with i hi
    have hNr : (4 * m + 1 : ℝ) ≤ N i := by exact_mod_cast hi
    have hN0 : (N i : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N i).ne'
    rw [pairRatio_eq_inv_prod (hN i) (by omega), ← prod_inv_distrib, ← card_range m,
      ← prod_const, card_range, ← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have hj : (j : ℝ) + 1 ≤ m := by exact_mod_cast mem_range.mp hj
    have ha : (N i : ℝ) - 1 - 2 * j ≠ 0 := by
      have : (0 : ℝ) < N i - 1 - 2 * j := by linarith
      exact this.ne'
    rw [one_sub_div hN0, inv_div, div_eq_mul_inv]
    congr 2
    ring
  refine Tendsto.congr' hev ?_
  have : Tendsto (fun i => ∏ j ∈ range m, (1 - (1 + 2 * (j : ℝ)) / N i)⁻¹) l
      (𝓝 (∏ _j ∈ range m, ((1 : ℝ) - 0)⁻¹)) := by
    refine tendsto_finsetProd _ fun j _ => ?_
    refine Tendsto.inv₀ (tendsto_const_nhds.sub ?_) (by norm_num)
    exact Tendsto.div_atTop tendsto_const_nhds hR
  simpa using this

/-- Main-term limit: if `L/N → λ` and `D/N² → λ²` then
`C(L,a) C(D,b) pairRatio N (a + 2b) → λ^a/a! · (λ²)^b/b!`. -/
theorem tendsto_choose_mul_pairRatio {ι : Type*} {l : Filter ι} (N L D : ι → ℕ)
    (hN : ∀ i, Even (N i)) (hlim : Tendsto N l atTop) (lam : ℝ)
    (hL : Tendsto (fun i => (L i : ℝ) / N i) l (𝓝 lam))
    (hD : Tendsto (fun i => (D i : ℝ) / (N i : ℝ) ^ 2) l (𝓝 (lam ^ 2))) (a b : ℕ) :
    Tendsto (fun i => ((L i).choose a : ℝ) * ((D i).choose b : ℝ) * pairRatio (N i) (a + 2 * b)) l
      (𝓝 (lam ^ a / a.factorial * ((lam ^ 2) ^ b / b.factorial))) := by
  have hR : Tendsto (fun i => (N i : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hlim
  have hR2 : Tendsto (fun i => (N i : ℝ) ^ 2) l atTop :=
    (tendsto_pow_atTop two_ne_zero).comp hR
  have h1 := tendsto_choose_div_pow L _ hR lam hL a
  have h2 := tendsto_choose_div_pow D _ hR2 (lam ^ 2) hD b
  have h3 := tendsto_pow_mul_pairRatio N hN hlim (a + 2 * b)
  have hmain := (h1.mul h2).mul h3
  rw [mul_one] at hmain
  refine Tendsto.congr' ?_ hmain
  filter_upwards [hlim.eventually (eventually_ge_atTop 1)] with i hi
  have hN0 : (N i : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N i := by exact_mod_cast hi
    exact (by linarith : (0 : ℝ) < N i).ne'
  rw [pow_add, ← pow_mul]
  field_simp

end SharpSingularity
