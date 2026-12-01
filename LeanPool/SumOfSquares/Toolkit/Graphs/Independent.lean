/-
Copyright (c) 2026 Rares Buhai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rares Buhai
-/

/-
Adapted for Lean Pool from raresbuhai/sos-lean at 13b34721bc0969efa46f814a7f72c2f7605da988.
Changes include module paths, imports, and proof or lint repairs where needed.
-/

module

public import LeanPool.SumOfSquares.Toolkit.Graphs.Theta
public import LeanPool.SumOfSquares.Toolkit.Nonnegativity.Univariate
public import LeanPool.SumOfSquares.Calculus
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Independent sets

For a finite graph `G` on `V`, `n = |V|`, with independence number `α = α(G)`, the real solutions
of the independent-set system `{wᵢ² = wᵢ}ᵢ ∪ {wᵢ wⱼ = 0}_{ij ∈ E}` (`SoS.indepSetSystem`) are the
indicator vectors `1_T` of the independent sets `T` of `G`.

* **Completeness on independent sets** (`SoS.Derives.independent_set_complete`): a polynomial `g`
  with `g(1_T) ≥ 0` for every independent set `T` is a sum of squares modulo the system, in degree
  `D = max (2α) (deg g)`, with no hypotheses in any term of the proof, and size
  `(2D + 2)(1 + 8^n) ‖g‖₁`. The
  squares are of polynomials of degree at most `α`.
* **The independence number bound** (`SoS.Derives.sum_le_indepNum`): `∑ᵢ wᵢ ≤ α`, in degree
  `D = 2⌊α/2⌋ + 2` (`α + 1` for odd `α`, `α + 2` for even `α`), with no hypotheses in any term of
  the proof,
  and size `2^{D+1} (α + n + 1)^D`.
* Vanishing on independent sets: a polynomial `e` of degree at most `k` that vanishes at every
  `1_T` is a derived equality of the system, in degree `k` and size `(2k + 1) ‖e‖₁`
  (`SoS.IndepSet.derivesEq_of_eval_eq_zero`). The polynomials
  `δ_S = ∑_{T ⊇ S independent} (-1)^{|T ∖ S|} ∏_{i ∈ T} wᵢ` (`SoS.IndepSet.delta`), of degree at
  most `α`, are the indicators `δ_S(1_U) = [S = U]` on the independent sets `U`
  (`SoS.IndepSet.eval_delta`).

**Proof.**
* Vanishing: modulo `wᵢ² = wᵢ`, `e` is its multilinear part `∑ₘ eₘ ∏_{i ∈ supp m} wᵢ`
  (`SoS.DerivesEq.sub_multilinearPart_of_mem`). A monomial whose support contains an edge `ij` is
  a multiple of `wᵢ wⱼ`. The rest, `∑_U c_U ∏_{i ∈ U} wᵢ` over independent sets `U`, vanishes on
  the independent sets, where its value at `1_U` is `∑_{W ⊆ U} c_W`; so `c_U = 0` by induction on
  `|U|`.
* Completeness: for independent sets `S ⊆ U`, every `T` with `S ⊆ T ⊆ U` is independent, so
  `δ_S(1_U) = ∑_{W ⊆ U ∖ S} (-1)^{|W|} = [S = U]`; and `δ_S(1_U) = 0` unless `S ⊆ U`. Hence
  `P = ∑_{S independent} g(1_S) δ_S²` is a sum of squares of degree at most `2α` that equals `g` on
  the independent sets, and `g - P` is a derived equality in degree `D`.
* The independence number bound: with `r = 2⌊α/2⌋ + 1`, odd and at least `α`,
  `p(x) = x - x ∏_{i=1}^r (1 - x/i) ≥ 0` on `ℝ`. For `x ≤ 0` every factor is at least `1`; for
  `0 ≤ x ≤ r + 1`, `|∏ᵢ (1 - x/i)| = ∏ᵢ |i - x| / r! ≤ 1`, by induction on `r`; for `x ≥ r + 1`
  every factor is at most `0`. So `p` is a sum of squares (`SoS.Derives.univariate`); substitute
  `x = α - ∑ᵢ wᵢ`. The rest, `x ∏ᵢ (1 - x/i)`, vanishes on the independent sets, where
  `x = α - |U| ∈ {0, …, r}`, and it has degree `r + 1 = D`.

**Optimality** (not formalized). For `g = ∏_{i ∈ S} wᵢ` with `S` a maximum independent set, the
degree `2α` is needed. On the independent sets `g = [· = S]`, so every square `s²` of a
certificate vanishes at all the independent sets but `S`. If `deg s < α`, then by Möbius inversion
over the subsets of `S`, the value `s(1_S)` is the coefficient of `∏_{i ∈ S} wᵢ` in the
multilinear reduction of `s`, which is `0`; so `s` vanishes at `S` too, but `g(1_S) = 1`. The
degree of the independence number bound is sharp for the matchings of `K_{2α+1}` (the independent
sets of its line graph) [Pot19, Example 19 and Theorem 2], [AT11, Theorem 7].

## References

* [J. Gouveia, P. A. Parrilo, and R. R. Thomas, *Theta bodies for polynomial ideals*][GPT10]
* [M. Laurent, *A comparison of the Sherali–Adams, Lovász–Schrijver, and Lasserre relaxations for
  0–1 programming*][Lau03]
* [A. Potechin, *Sum of squares lower bounds from symmetry and a good story*][Pot19]
* [Y. H. Au and L. Tunçel, *Complexity analyses of Bienstock–Zuckerberg and Lasserre relaxations on
  the matching and stable set polytopes*][AT11]
* [A. Kurpisz, S. Leppänen, and M. Mastrolilli, *Sum-of-squares rank upper bounds for matching
  problems*][KLM18]
-/

@[expose] public section

namespace SoS

open MvPolynomial Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace IndepSet

omit [DecidableEq V] in
/-- `c ∏_{l ∈ U} w_l`, for a set `U` that contains an edge `ij`, is a multiple of `wᵢ wⱼ`: a
derived equality in degree `|U|` and size `|c|`. -/
private theorem derivesEq_C_mul_prod_X_of_adj (G : SimpleGraph V) {U : Finset V} {i j : V}
    (hi : i ∈ U) (hj : j ∈ U) (hij : G.Adj i j) (c : ℝ) :
    DerivesEq (indepSetSystem G) U.card |c| (C c * ∏ l ∈ U, X l) := by
  classical
  have hj' : j ∈ U.erase i := mem_erase.2 ⟨hij.ne.symm, hj⟩
  have e : C c * ∏ l ∈ U, X l = (C c * ∏ l ∈ (U.erase i).erase j, X l) * (X i * X j) := by
    rw [← mul_prod_erase U X hi, ← mul_prod_erase _ X hj']
    ring
  rw [e]
  refine (DerivesEq.ideal (X_mul_X_mem_indepSetSystem hij) _ ?_).mono_size (le_of_eq ?_)
  · have h1 := (totalDegree_C_mul_le c _).trans
      (totalDegree_prod_X_le ((U.erase i).erase j) fun l ↦ l)
    have h2 : (X i * X j : MvPolynomial V ℝ).totalDegree ≤ 2 :=
      totalDegree_mul_le_of_le (totalDegree_X i).le (totalDegree_X j).le
    have h3 := card_erase_of_mem hj'
    have h4 := card_erase_of_mem hi
    have h5 := card_pos.2 ⟨j, hj'⟩
    omega
  · rw [coeffNorm1_C_mul, coeffNorm1_prod_X, coeffNorm1_X_mul, coeffNorm1_X, mul_one, mul_one]

/-- A function on sets that vanishes off the independent sets and whose sums
`∑_{U ⊆ T} c_U` vanish on the independent sets `T` is zero: by induction on `|U|`. -/
private theorem eq_zero_of_sum_subset (G : SimpleGraph V) {c : Finset V → ℝ}
    (hc : ∀ U : Finset V, ¬G.IsIndepSet (U : Set V) → c U = 0)
    (hs : ∀ T : Finset V, G.IsIndepSet (T : Set V) → ∑ U, (if U ⊆ T then c U else 0) = 0)
    (U : Finset V) : c U = 0 := by
  induction U using Finset.strongInduction with
  | H U ih =>
    by_cases hU : G.IsIndepSet (U : Set V)
    · have h := hs U hU
      rwa [Fintype.sum_eq_single U fun W hW ↦ ?_, ite_eq_left subset_rfl] at h
      split_ifs with hWU
      · exact ih W (hWU.ssubset_of_ne hW)
      · rfl
    · exact hc U hU

/-- A polynomial `e` of degree at most `k` that vanishes at the indicator vector `1_T` of every
independent set `T` of `G` is a derived equality of the independent-set system, in degree `k` and
size `(2k + 1) ‖e‖₁`. -/
theorem derivesEq_of_eval_eq_zero (G : SimpleGraph V) {e : MvPolynomial V ℝ} {k : ℕ}
    (hk : e.totalDegree ≤ k)
    (he : ∀ T : Finset V, G.IsIndepSet (T : Set V) →
      eval (fun i ↦ if i ∈ T then (1 : ℝ) else 0) e = 0) :
    DerivesEq (indepSetSystem G) k ((2 * k + 1) * coeffNorm1 e) e := by
  classical
  -- The multilinear part `∑ₘ eₘ ∏_{i ∈ supp m} wᵢ`, split by whether `supp m` is independent.
  set N := ∑ m ∈ e.support with ¬G.IsIndepSet (m.support : Set V),
    C (e.coeff m) * ∏ i ∈ m.support, X i with hN
  set R := ∑ m ∈ e.support with G.IsIndepSet (m.support : Set V),
    C (e.coeff m) * ∏ i ∈ m.support, X i with hR
  have hM : multilinearPart e = R + N := by
    rw [hR, hN, sum_filter_add_sum_filter_not]
    exact sum_congr rfl fun m _ ↦ monomial_capExp m _
  -- `e - multilinearPart e`, from the equalities `wᵢ² = wᵢ`.
  have h₁ := DerivesEq.sub_multilinearPart_of_mem (X_sq_sub_X_mem_indepSetSystem G) e
  -- `N`, from the equalities `wᵢ wⱼ = 0` on the edges.
  have h₂ : DerivesEq (indepSetSystem G) k (coeffNorm1 e) N := by
    have hterm : ∀ m ∈ e.support.filter fun m ↦ ¬G.IsIndepSet (m.support : Set V),
        DerivesEq (indepSetSystem G) k |e.coeff m| (C (e.coeff m) * ∏ i ∈ m.support, X i) := by
      intro m hm
      obtain ⟨hm, hP⟩ := mem_filter.1 hm
      obtain ⟨i, hi, j, hj, -, hij⟩ : ∃ i ∈ m.support, ∃ j ∈ m.support, i ≠ j ∧ G.Adj i j := by
        simpa [Set.Pairwise] using hP
      exact (derivesEq_C_mul_prod_X_of_adj G hi hj hij _).mono_degree
        ((Finsupp.card_support_le_degree m).trans ((le_totalDegree hm).trans hk))
    refine (DerivesEq.sum _ hterm).mono_size ?_
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _
  -- `R = 0`: its coefficients, grouped by support, vanish.
  have h₃ : R = 0 := by
    set c : Finset V → ℝ := fun U ↦
      ∑ m ∈ e.support with G.IsIndepSet (m.support : Set V) ∧ m.support = U, e.coeff m with hc
    have hRc : R = ∑ U, C (c U) * ∏ i ∈ U, X i := by
      rw [hR, ← sum_fiberwise _ fun m ↦ m.support]
      refine sum_congr rfl fun U _ ↦ ?_
      rw [hc, map_sum, sum_mul, filter_filter]
      exact sum_congr rfl fun m hm ↦ by rw [(mem_filter.1 hm).2.2]
    have hc0 : ∀ U, c U = 0 := by
      refine eq_zero_of_sum_subset G (fun U hU ↦ ?_) fun T hT ↦ ?_
      · exact sum_eq_zero fun m hm ↦ absurd ((mem_filter.1 hm).2.2 ▸ (mem_filter.1 hm).2.1) hU
      · have hx : ∀ i, (fun i ↦ if i ∈ T then (1 : ℝ) else 0) i = 0 ∨
            (fun i ↦ if i ∈ T then (1 : ℝ) else 0) i = 1 := fun i ↦ by
          by_cases h : i ∈ T <;> simp [h]
        have hNT : eval (fun i ↦ if i ∈ T then (1 : ℝ) else 0) N = 0 := by
          rw [hN, map_sum]
          refine sum_eq_zero fun m hm ↦ ?_
          rw [map_mul, eval_prod_X_indicator, ite_eq_right fun hmT ↦ (mem_filter.1 hm).2
            (Set.Pairwise.mono (coe_subset.2 hmT) hT), mul_zero]
        have hMT : eval (fun i ↦ if i ∈ T then (1 : ℝ) else 0) (e - multilinearPart e) = 0 := by
          rw [map_sub, eval_multilinearPart e hx, sub_self]
        have h := congrArg (eval fun i ↦ if i ∈ T then (1 : ℝ) else 0)
          (show e = (e - multilinearPart e) + R + N by rw [hM]; ring)
        rw [map_add, map_add, hMT, hNT, he T hT, zero_add, add_zero, hRc, map_sum] at h
        refine (sum_congr rfl fun U _ ↦ ?_).trans h.symm
        rw [map_mul, eval_C, eval_prod_X_indicator, mul_ite, mul_one, mul_zero]
    rw [hRc]
    exact sum_eq_zero fun U _ ↦ by rw [hc0 U, C_0, zero_mul]
  refine (((h₁.mono hk le_rfl).add h₂).mono_size ?_).congr ?_
  · have hk' : (e.totalDegree : ℝ) ≤ k := by exact_mod_cast hk
    have := coeffNorm1_nonneg e
    nlinarith
  · rw [hM, h₃, zero_add, sub_add_cancel]

/-! ### Indicators of independent sets -/

open scoped Classical in
/-- `δ_S = ∑_{T ⊇ S independent} (-1)^{|T ∖ S|} ∏_{i ∈ T} wᵢ`, written with `T = S ∪ W`,
`W ⊆ V ∖ S`: on the independent sets `U` it is the indicator `[S = U]`
(`SoS.IndepSet.eval_delta`), and it has degree at most `α(G)` (`SoS.IndepSet.totalDegree_delta_le`).
-/
noncomputable def delta (G : SimpleGraph V) (S : Finset V) : MvPolynomial V ℝ :=
  ∑ W ∈ (univ \ S).powerset with G.IsIndepSet ((S ∪ W : Finset V) : Set V),
    C ((-1) ^ W.card) * ∏ i ∈ S ∪ W, X i

/-- `δ_S(1_U) = [S = U]` for an independent set `U`: for `S ⊆ U`, the sets `T = S ∪ W` with
`T ⊆ U` are those with `W ⊆ U ∖ S`, all independent, and `∑_{W ⊆ U ∖ S} (-1)^{|W|} = [U = S]`. -/
theorem eval_delta (G : SimpleGraph V) (S : Finset V) {U : Finset V}
    (hU : G.IsIndepSet (U : Set V)) :
    eval (fun i ↦ if i ∈ U then (1 : ℝ) else 0) (delta G S) = if S = U then 1 else 0 := by
  classical
  simp only [delta, map_sum, map_mul, eval_C, eval_prod_X_indicator, mul_ite, mul_one, mul_zero]
  rw [← sum_filter, filter_filter]
  by_cases hSU : S ⊆ U
  · have e : ((univ \ S).powerset.filter fun W ↦
        G.IsIndepSet ((S ∪ W : Finset V) : Set V) ∧ S ∪ W ⊆ U) = (U \ S).powerset := by
      ext W
      simp only [mem_filter, mem_powerset, subset_sdiff, union_subset_iff, subset_univ, true_and]
      constructor
      · rintro ⟨hd, -, -, hW⟩
        exact ⟨hW, hd⟩
      · rintro ⟨hW, hd⟩
        exact ⟨hd, Set.Pairwise.mono (coe_subset.2 (union_subset hSU hW)) hU, hSU, hW⟩
    rw [e]
    have h := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := U \ S))
    push_cast at h
    rw [h]
    by_cases hS : S = U
    · simp [hS]
    · rw [ite_eq_right hS, ite_eq_right fun h ↦ hS (subset_antisymm hSU
        (sdiff_eq_empty_iff_subset.1 h))]
  · rw [filter_eq_empty_iff.2 fun W _ h ↦ hSU (union_subset_iff.1 h.2).1, sum_empty,
      ite_eq_right fun h : S = U ↦ hSU (subset_of_eq h)]

/-- `δ_S` has degree at most `α(G)`: its monomials are `∏_{i ∈ T} wᵢ` for independent sets `T`. -/
theorem totalDegree_delta_le (G : SimpleGraph V) (S : Finset V) :
    (delta G S).totalDegree ≤ G.indepNum := by
  classical
  exact totalDegree_finsetSum_le fun _ hW ↦ (totalDegree_C_mul_le _ _).trans
    ((totalDegree_prod_X_le _ fun i ↦ i).trans (mem_filter.1 hW).2.card_le_indepNum)

/-- `‖δ_S‖₁ ≤ 2^n`, `n = |V|`: it has at most `2^n` monomials, with coefficients `±1`. -/
theorem coeffNorm1_delta_le (G : SimpleGraph V) (S : Finset V) :
    coeffNorm1 (delta G S) ≤ 2 ^ Fintype.card V := by
  classical
  refine (coeffNorm1_sum_le_card_mul _ _ (b := 1) fun W _ ↦ ?_).trans ?_
  · rw [coeffNorm1_C_mul, coeffNorm1_prod_X]
    simp
  · rw [mul_one]
    have h : ((univ \ S).powerset.filter fun W ↦
        G.IsIndepSet ((S ∪ W : Finset V) : Set V)).card ≤ 2 ^ Fintype.card V :=
      (card_filter_le _ _).trans (by
        rw [card_powerset]
        exact Nat.pow_le_pow_right two_pos (card_le_univ _))
    exact_mod_cast h

/-! ### The univariate bound -/

/-- `∏_{i < r} |i + 1 - t| ≤ r!` for `0 ≤ t ≤ r + 1`: for `t ≤ r`, split off the last factor,
`|r - t| ≤ r`; for `t ≥ 1`, the first, `|1 - t| ≤ r`, and shift `t` by `1`. -/
private theorem prod_abs_sub_le_factorial : ∀ (r : ℕ) {t : ℝ}, 0 ≤ t → t ≤ r + 1 →
    ∏ i ∈ range r, |(i + 1 : ℝ) - t| ≤ r.factorial
  | 0, _, _, _ => by simp
  | r + 1, t, h0, h1 => by
    push_cast at h1
    rw [Nat.factorial_succ, Nat.cast_mul, mul_comm]
    by_cases ht : t ≤ r + 1
    · rw [prod_range_succ]
      refine mul_le_mul (prod_abs_sub_le_factorial r h0 ht) ?_ (abs_nonneg _) (by positivity)
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · rw [prod_range_succ']
      have e : ∏ i ∈ range r, |((i + 1 : ℕ) : ℝ) + 1 - t| =
          ∏ i ∈ range r, |(i + 1 : ℝ) - (t - 1)| :=
        prod_congr rfl fun i _ ↦ by push_cast; ring_nf
      rw [e]
      refine mul_le_mul (prod_abs_sub_le_factorial r (by linarith) (by linarith)) ?_
        (abs_nonneg _) (by positivity)
      push_cast
      exact abs_le.2 ⟨by linarith, by linarith⟩

/-- `|∏_{i < r} (1 - t/(i + 1))| = ∏_{i < r} |i + 1 - t| / r! ≤ 1` for `0 ≤ t ≤ r + 1`. -/
private theorem abs_prod_one_sub_le_one {r : ℕ} {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ r + 1) :
    |∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * t)| ≤ 1 := by
  have e : ∀ i : ℕ, |1 - (i + 1 : ℝ)⁻¹ * t| = (i + 1 : ℝ)⁻¹ * |(i + 1 : ℝ) - t| := fun i ↦ by
    have hi : (0 : ℝ) < i + 1 := by positivity
    rw [show 1 - (i + 1 : ℝ)⁻¹ * t = (i + 1 : ℝ)⁻¹ * ((i + 1 : ℝ) - t) by
      rw [mul_sub, inv_mul_cancel₀ hi.ne'], abs_mul, abs_of_pos (inv_pos.2 hi)]
  have hf : ∏ i ∈ range r, ((i : ℝ) + 1) = r.factorial := by
    rw [← prod_range_add_one_eq_factorial]
    push_cast
    rfl
  rw [abs_prod, prod_congr rfl fun i _ ↦ e i, prod_mul_distrib, prod_inv_distrib, hf,
    inv_mul_le_iff₀ (by positivity), mul_one]
  exact prod_abs_sub_le_factorial r h0 h1

/-- `t - t ∏_{i < r} (1 - t/(i + 1)) ≥ 0` for odd `r`: for `t ≤ 0` every factor is at least `1`;
for `0 ≤ t ≤ r + 1` the product is at most `1` in absolute value; for `t ≥ r + 1` every factor is
at most `0`. -/
private theorem sub_mul_prod_nonneg {r : ℕ} (hr : Odd r) (t : ℝ) :
    0 ≤ t - t * ∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * t) := by
  rcases le_total t 0 with ht | ht
  · have h : 1 ≤ ∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * t) := by
      calc (1 : ℝ) = ∏ _i ∈ range r, (1 : ℝ) := prod_const_one.symm
        _ ≤ _ := prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦ by
          have : 0 ≤ (i + 1 : ℝ)⁻¹ := by positivity
          nlinarith
    nlinarith
  · have h : ∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * t) ≤ 1 := by
      rcases le_total t (r + 1) with ht' | ht'
      · exact (le_abs_self _).trans (abs_prod_one_sub_le_one ht ht')
      · have e : ∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * t) =
            -∏ i ∈ range r, ((i + 1 : ℝ)⁻¹ * t - 1) := by
          calc ∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * t) =
              ∏ i ∈ range r, -((i + 1 : ℝ)⁻¹ * t - 1) := prod_congr rfl fun i _ ↦ by ring
            _ = _ := by rw [prod_neg, card_range, hr.neg_one_pow, neg_one_mul]
        have hp : 0 ≤ ∏ i ∈ range r, ((i + 1 : ℝ)⁻¹ * t - 1) := prod_nonneg fun i hi ↦ by
          have hi' : (i : ℝ) + 1 ≤ r := by exact_mod_cast mem_range.1 hi
          rw [sub_nonneg, le_inv_mul_iff₀ (by positivity), mul_one]
          linarith
        linarith
    nlinarith

/-- `j ∏_{i < r} (1 - j/(i + 1)) = 0` for `j ≤ r`: the factor `i = j - 1` vanishes. -/
private theorem mul_prod_eq_zero {r j : ℕ} (hj : j ≤ r) :
    (j : ℝ) * ∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * j) = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · simp
  · refine mul_eq_zero_of_right _ (prod_eq_zero (i := j - 1) (mem_range.2 (by omega)) ?_)
    rw [Nat.cast_pred hj0, sub_add_cancel, inv_mul_cancel₀ (Nat.cast_pos.2 hj0).ne', sub_self]

/-- `∏_{i < r} (1 - p/(i + 1))`, of degree at most `r` for `deg p ≤ 1`. -/
private noncomputable def prodSub {σ : Type*} (r : ℕ) (p : MvPolynomial σ ℝ) :
    MvPolynomial σ ℝ :=
  ∏ i ∈ range r, (1 - C (i + 1 : ℝ)⁻¹ * p)

omit [Fintype V] [DecidableEq V] in
private theorem eval_prodSub (x : V → ℝ) (r : ℕ) (p : MvPolynomial V ℝ) :
    eval x (prodSub r p) = ∏ i ∈ range r, (1 - (i + 1 : ℝ)⁻¹ * eval x p) := by
  simp [prodSub, map_prod]

omit [Fintype V] [DecidableEq V] in
private theorem aeval_prodSub {σ : Type*} (φ : σ → MvPolynomial V ℝ) (r : ℕ)
    (p : MvPolynomial σ ℝ) : aeval φ (prodSub r p) = prodSub r (aeval φ p) := by
  simp [prodSub, map_prod]

omit [Fintype V] [DecidableEq V] in
private theorem totalDegree_prodSub_le (r : ℕ) {p : MvPolynomial V ℝ} (hp : p.totalDegree ≤ 1) :
    (prodSub r p).totalDegree ≤ r :=
  (totalDegree_prod_le_of_le (d := 1) _ fun _ _ ↦ (totalDegree_sub_le_of_le totalDegree_one.le
    ((totalDegree_C_mul_le _ _).trans hp)).trans (by simp)).trans_eq (by simp)

omit [Fintype V] [DecidableEq V] in
private theorem coeffNorm1_prodSub_le (r : ℕ) {p : MvPolynomial V ℝ} {b : ℝ}
    (hp : coeffNorm1 p ≤ b) : coeffNorm1 (prodSub r p) ≤ (1 + b) ^ r := by
  refine (coeffNorm1_prod_le _ _).trans ((prod_le_prod₀ (fun _ _ ↦ coeffNorm1_nonneg _)
    fun i _ ↦ ?_).trans_eq (by rw [prod_const, card_range] : ∏ _i ∈ range r, (1 + b) = _))
  refine coeffNorm1_sub_le_of_le coeffNorm1_one.le ?_
  rw [coeffNorm1_C_mul, abs_of_pos (by positivity)]
  have hi : (i + 1 : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by simp)
  calc (i + 1 : ℝ)⁻¹ * coeffNorm1 p ≤ 1 * b :=
        mul_le_mul hi hp (coeffNorm1_nonneg _) (by norm_num)
    _ = b := one_mul b

end IndepSet

namespace Derives

/-- **Completeness on independent sets**: a polynomial `g` with `g(1_T) ≥ 0` at the indicator
vector `1_T` of every independent set `T` of `G` is a sum of squares modulo the independent-set
system, in degree `D = max (2α) (deg g)`, `α = α(G)`, with no hypotheses in any term of the proof,
and size
`(2D + 2)(1 + 8^n) ‖g‖₁`, `n = |V|`.

Extends [GPT10, §3.1] (a linear `g` nonnegative on the independent sets is a sum of squares of
polynomials of degree at most `α(G)` modulo the ideal of the system, with no bound on the degree of
the ideal part) and [Lau03, Proposition 21] (the Lasserre hierarchy reaches the stable set polytope
in degree `2α`): every `g`, with every term of the proof of degree at most `D`. -/
theorem independent_set_complete (G : SimpleGraph V) {g : MvPolynomial V ℝ}
    (hg : ∀ T : Finset V, G.IsIndepSet (T : Set V) →
      0 ≤ eval (fun i ↦ if i ∈ T then (1 : ℝ) else 0) g) :
    Derives (indepSetSystem G) (max (2 * G.indepNum) g.totalDegree) 0
      ((2 * max (2 * G.indepNum) g.totalDegree + 2) * (1 + 8 ^ Fintype.card V) * coeffNorm1 g)
      g := by
  classical
  set D := max (2 * G.indepNum) g.totalDegree
  set n := Fintype.card V with hn
  set I : Finset (Finset V) := univ.filter fun S ↦ G.IsIndepSet (S : Set V)
  -- The sum of squares `P = ∑_{S independent} g(1_S) δ_S²`.
  set P : MvPolynomial V ℝ := ∑ S ∈ I,
    C (eval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) g) * IndepSet.delta G S ^ 2 with hP
  have hg0 := coeffNorm1_nonneg g
  have hPsos : IsSumSq P :=
    IsSumSq.sum fun S hS ↦ isSumSq_C_mul (hg S (mem_filter.1 hS).2) (IsSumSq.sq _)
  have hPdeg : P.totalDegree ≤ 2 * G.indepNum := totalDegree_finsetSum_le fun S _ ↦
    (totalDegree_C_mul_le _ _).trans
      (totalDegree_pow_le_of_le 2 (IndepSet.totalDegree_delta_le G S))
  have hPn : coeffNorm1 P ≤ 8 ^ n * coeffNorm1 g := by
    have hterm : ∀ S ∈ I, coeffNorm1 (C (eval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) g) *
        IndepSet.delta G S ^ 2) ≤ coeffNorm1 g * 4 ^ n := fun S _ ↦ by
      rw [coeffNorm1_C_mul]
      have h1 : |eval (fun i ↦ if i ∈ S then (1 : ℝ) else 0) g| ≤ coeffNorm1 g := by
        simpa using abs_eval_le (p := g) le_rfl fun i ↦ by split_ifs <;> simp
      have h2 : coeffNorm1 (IndepSet.delta G S ^ 2) ≤ 4 ^ n := by
        refine (coeffNorm1_pow_le_of_le (IndepSet.coeffNorm1_delta_le G S) 2).trans_eq ?_
        rw [← hn, ← pow_mul, mul_comm, pow_mul]
        norm_num
      exact mul_le_mul h1 h2 (coeffNorm1_nonneg _) hg0
    refine (coeffNorm1_sum_le_card_mul I _ hterm).trans ?_
    have hIc : (I.card : ℝ) ≤ 2 ^ n := by
      have : I.card ≤ 2 ^ n := (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_finset])
      exact_mod_cast this
    calc (I.card : ℝ) * (coeffNorm1 g * 4 ^ n) ≤ 2 ^ n * (coeffNorm1 g * 4 ^ n) := by gcongr
      _ = 8 ^ n * coeffNorm1 g := by
          rw [show (8 : ℝ) = 2 * 4 by norm_num, mul_pow]
          ring
  -- `P = g` on the independent sets.
  have hPeval : ∀ U : Finset V, G.IsIndepSet (U : Set V) →
      eval (fun i ↦ if i ∈ U then (1 : ℝ) else 0) P =
        eval (fun i ↦ if i ∈ U then (1 : ℝ) else 0) g := by
    intro U hU
    simp only [hP, map_sum, map_mul, map_pow, eval_C, IndepSet.eval_delta G _ hU]
    rw [sum_eq_single U (fun S _ hSU ↦ by simp [hSU])
      (fun h ↦ absurd (mem_filter.2 ⟨mem_univ U, hU⟩) h)]
    simp
  -- `g - P` vanishes on the independent sets.
  have hR := IndepSet.derivesEq_of_eval_eq_zero G (e := g - P) (k := D)
    ((totalDegree_sub_le_of_le le_rfl hPdeg).trans (by omega)) fun U hU ↦ by
      rw [map_sub, hPeval U hU, sub_self]
  have h₁ := of_isSumSq (k := D) (q := 0) (indepSetSystem G) hPsos (hPdeg.trans (le_max_left _ _))
    hPn
  refine ((h₁.add (hR.derives (q := 0))).mono_size ?_).congr (add_sub_cancel _ _)
  have hsub : coeffNorm1 (g - P) ≤ (1 + 8 ^ n) * coeffNorm1 g := by
    linarith [coeffNorm1_sub_le g P]
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  calc 8 ^ n * coeffNorm1 g + (2 * D + 1) * coeffNorm1 (g - P)
      ≤ (1 + 8 ^ n) * coeffNorm1 g + (2 * D + 1) * ((1 + 8 ^ n) * coeffNorm1 g) := by
        gcongr
        linarith
    _ = (2 * D + 2) * (1 + 8 ^ n) * coeffNorm1 g := by ring

omit [DecidableEq V] in
/-- **The independence number bound**: `∑ᵢ wᵢ ≤ α` on the independent-set system of `G`,
`α = α(G)`, in degree `D = 2⌊α/2⌋ + 2`, with no hypotheses in any term of the proof, and size
`2^{D+1} (α + n + 1)^D`, `n = |V|`.

Extends, for `∑ᵢ wᵢ ≤ α`, the degree `2α` of [GPT10, §3.1] and [Lau03, Proposition 21]: degree
`2⌊α/2⌋ + 2`, through a univariate sum of squares in `α - ∑ᵢ wᵢ`. -/
theorem sum_le_indepNum (G : SimpleGraph V) :
    Derives (indepSetSystem G) (2 * (G.indepNum / 2) + 2) 0
      (2 ^ (2 * (G.indepNum / 2) + 3) *
        ((G.indepNum : ℝ) + Fintype.card V + 1) ^ (2 * (G.indepNum / 2) + 2))
      (C (G.indepNum : ℝ) - ∑ i, X i) := by
  classical
  set α := G.indepNum
  set n := Fintype.card V with hn
  set r := 2 * (α / 2) + 1 with hr
  rw [show 2 * (α / 2) + 2 = r + 1 by omega, show 2 * (α / 2) + 3 = r + 2 by omega]
  have hro : Odd r := ⟨α / 2, rfl⟩
  set L : ℝ := α + n + 1 with hL
  have hα0 : (0 : ℝ) ≤ α := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  set t : MvPolynomial V ℝ := C (α : ℝ) - ∑ i, X i with ht
  have htd : t.totalDegree ≤ 1 := (totalDegree_sub_le_of_le (totalDegree_C _).le
    (totalDegree_finsetSum_le fun i _ ↦ (totalDegree_X i).le)).trans (by simp)
  have htn : coeffNorm1 t ≤ α + n := coeffNorm1_sub_le_of_le
    (by rw [coeffNorm1_C, abs_of_nonneg hα0])
    ((coeffNorm1_sum_le_card_mul univ _ (b := 1) fun i _ ↦ (coeffNorm1_X i).le).trans_eq
      (by simp [hn]))
  -- The univariate certificate of `x - x ∏_{i < r} (1 - x/(i + 1)) ≥ 0`, at `x = α - ∑ᵢ wᵢ`.
  set u : MvPolynomial (Fin 1) ℝ := X 0 - X 0 * IndepSet.prodSub r (X 0) with hu
  have hu0 : ∀ x : Fin 1 → ℝ, 0 ≤ eval x u := fun x ↦ by
    simpa [hu, IndepSet.eval_prodSub] using IndepSet.sub_mul_prod_nonneg hro (x 0)
  have hud : u.totalDegree ≤ r + 1 := (totalDegree_sub_le_of_le (totalDegree_X 0).le
    (totalDegree_mul_le_of_le (totalDegree_X 0).le
      (IndepSet.totalDegree_prodSub_le r (totalDegree_X 0).le))).trans (by omega)
  have hun : coeffNorm1 u ≤ 1 + 2 ^ r := coeffNorm1_sub_le_of_le (coeffNorm1_X 0).le
    ((coeffNorm1_mul_le_of_le (coeffNorm1_X 0).le
      (IndepSet.coeffNorm1_prodSub_le r (coeffNorm1_X 0).le)).trans_eq (by norm_num))
  have h₁ := ((univariate hu0).mono hud hun).subst (fun _ ↦ t) (e := 1) (fun _ ↦ htd)
    (L := L) (by linarith) fun _ ↦ by linarith
  rw [mul_one] at h₁
  replace h₁ := h₁.of_subset (B := indepSetSystem G) (by
    rw [System.map_empty]
    exact System.empty_subset)
  -- The rest, `t ∏_{i < r} (1 - t/(i + 1))`, vanishes on the independent sets.
  have h₂ := IndepSet.derivesEq_of_eval_eq_zero G (e := t * IndepSet.prodSub r t) (k := r + 1)
    ((totalDegree_mul_le_of_le htd (IndepSet.totalDegree_prodSub_le r htd)).trans
      (by omega)) fun U hU ↦ by
      have hUc : U.card ≤ α := hU.card_le_indepNum
      have hev : eval (fun i ↦ if i ∈ U then (1 : ℝ) else 0) t = ((α - U.card : ℕ) : ℝ) := by
        simp [ht, Nat.cast_sub hUc]
      rw [map_mul, IndepSet.eval_prodSub, hev]
      exact IndepSet.mul_prod_eq_zero (by omega)
  have hen : coeffNorm1 (t * IndepSet.prodSub r t) ≤ L ^ (r + 1) := by
    refine (coeffNorm1_mul_le_of_le (htn.trans (show (α : ℝ) + n ≤ L by linarith))
      (IndepSet.coeffNorm1_prodSub_le r htn)).trans_eq ?_
    rw [pow_succ, hL]
    ring
  refine ((h₁.add (h₂.derives (q := 0))).mono_size ?_).congr ?_
  · have hL0 : 0 ≤ L ^ (r + 1) := by positivity
    have h2r : (r : ℝ) + 1 ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hro.pos
    calc L ^ (r + 1) * (1 + 2 ^ r) + (2 * ((r + 1 : ℕ) : ℝ) + 1) *
          coeffNorm1 (t * IndepSet.prodSub r t)
        ≤ L ^ (r + 1) * (1 + 2 ^ r) + (2 * ((r + 1 : ℕ) : ℝ) + 1) * L ^ (r + 1) := by
          gcongr
      _ = (2 ^ r + 2 * r + 4) * L ^ (r + 1) := by
          push_cast
          ring
      _ ≤ 2 ^ (r + 2) * L ^ (r + 1) := by
          gcongr
          rw [pow_add 2 r 2]
          linarith
  · simp only [hu, map_sub, map_mul, aeval_X, IndepSet.aeval_prodSub]
    ring

end Derives

end SoS
