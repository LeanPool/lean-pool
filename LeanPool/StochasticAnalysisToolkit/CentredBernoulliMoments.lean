/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import LeanPool.StochasticAnalysisToolkit.HoeffdingProducts
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Fin.Tuple.Finset

/-!
# Moments of polynomials in centred independent `{0,1}` variables

For independent `{0,1}`-valued `Y_i` of means `r_i` and a polynomial
`X = ∑_{j ∈ J} c_j ∏_{i ∈ T_j} (Y_i - r_i)` in the centred variables, the `k`-th moment expands
over `k`-tuples `(j_1, …, j_k)` of `J`. A tuple contributes nothing as soon as one variable
`i` lies in exactly one of the `T_{j_l}` (its centred first moment vanishes), and otherwise at
most `∏_l |c_{j_l}| ∏_{i ∈ ⋃_l T_{j_l}} r_i` (every centred moment of order `≥ 2` of a
`{0,1}` variable of mean `r` lies in `[-r, r]`). This is the usual first step of the moment
method for subgraph counts, stated for an arbitrary index set.

A second, purely combinatorial lemma bounds sums `∑_{(j_1, …, j_k)} x^{|⋃_l a_{j_l}|}` over
tuples by a product of one-step sums, by adding the sets one at a time.

## Main results

* `integral_pow_sum_prod_sub_le`: the expansion bound on `E X^k`;
* `abs_integral_sub_pow_le_of_zero_one`: the centred moments of a `{0,1}` variable;
* `Finset.sum_piFinset_pow_card_union_biUnion_le`: the counting lemma;
* `Finset.sum_powersetCard_pow_card_sdiff_le`: `∑_{|α| = m} x^{|α \ U|} ≤ exp(|U| + n x)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace ProbabilityTheory

section Expansion

variable {ι κ L : Type*} [DecidableEq ι]

/-- A product of products over the sets `T l`, as one product over their union, each factor
raised to the number of sets containing its index. -/
theorem _root_.Finset.prod_prod_eq_prod_biUnion_pow (s : Finset L) (T : L → Finset ι) (g : ι → ℝ) :
    ∏ l ∈ s, ∏ i ∈ T l, g i = ∏ i ∈ s.biUnion T, g i ^ (s.filter fun l => i ∈ T l).card := by
  have h1 : ∀ l ∈ s, ∏ i ∈ T l, g i = ∏ i ∈ s.biUnion T, if i ∈ T l then g i else 1 := by
    intro l hl
    rw [prod_ite_mem, inter_eq_right.2 (subset_biUnion_of_mem T hl)]
  rw [prod_congr rfl h1, prod_comm]
  refine prod_congr rfl fun i _ => ?_
  rw [prod_ite, prod_const_one, mul_one, prod_const]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every centred moment of order `m ≥ 2` of a `{0,1}` variable of mean `r` lies in
`[-r, r]`: it is `r (1 - r)^m + (1 - r) (-r)^m`. -/
theorem abs_integral_sub_pow_le_of_zero_one [IsProbabilityMeasure μ] {Y : Ω → ℝ} (mY : Measurable Y)
    (h01 : ∀ ω, Y ω = 0 ∨ Y ω = 1) {r : ℝ} (hr : ∫ ω, Y ω ∂μ = r) {m : ℕ} (hm : 2 ≤ m) :
    |∫ ω, (Y ω - r) ^ m ∂μ| ≤ r := by
  have hpt : ∀ ω, (Y ω - r) ^ m = ((1 - r) ^ m - (-r) ^ m) * Y ω + (-r) ^ m := fun ω => by
    rcases h01 ω with h | h <;> simp [h]
  have hY : Integrable Y μ := Integrable.of_bound mY.aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rcases h01 ω with h | h <;> simp [h])
  have hr0 : 0 ≤ r := hr ▸ integral_nonneg fun ω => by rcases h01 ω with h | h <;> simp [h]
  have hr1 : r ≤ 1 := by
    rw [← hr]
    calc ∫ ω, Y ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ :=
          integral_mono hY (integrable_const 1) fun ω => by rcases h01 ω with h | h <;> simp [h]
      _ = 1 := by simp
  simp_rw [hpt]
  rw [integral_add (hY.const_mul _) (integrable_const _), integral_const_mul, hr,
    integral_const, probReal_univ, one_smul]
  have e : ((1 - r) ^ m - (-r) ^ m) * r + (-r) ^ m = r * (1 - r) ^ m + (1 - r) * (-r) ^ m := by
    ring
  rw [e]
  have h1 : (1 - r) ^ m ≤ 1 - r := pow_le_of_le_one (by linarith) (by linarith) (by omega)
  have h2 : |(-r) ^ m| ≤ r ^ 2 := by
    rw [abs_pow, abs_neg, abs_of_nonneg hr0]
    exact pow_le_pow_of_le_one hr0 hr1 hm
  have h3 : 0 ≤ (1 - r) ^ m := pow_nonneg (by linarith) _
  calc |r * (1 - r) ^ m + (1 - r) * (-r) ^ m|
        ≤ |r * (1 - r) ^ m| + |(1 - r) * (-r) ^ m| := abs_add_le _ _
    _ = r * (1 - r) ^ m + (1 - r) * |(-r) ^ m| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg h3,
          abs_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - r)]
    _ ≤ r * (1 - r) + (1 - r) * r ^ 2 := by
        gcongr
    _ ≤ r := by nlinarith

/-- **Moments of a polynomial in centred independent `{0,1}` variables.** For independent
`{0,1}`-valued `Y_i` of means `r_i`, `E[(∑_{j ∈ J} c_j ∏_{i ∈ T_j} (Y_i - r_i))^k]` is at most
the sum, over the `k`-tuples `f` of `J` in which no variable occurs in exactly one `T_{f l}`, of
`∏_l |c_{f l}| ∏_{i ∈ ⋃_l T_{f l}} r_i`. -/
theorem integral_pow_sum_prod_sub_le {Y : ι → Ω → ℝ} {r : ι → ℝ} (hY : iIndepFun Y μ)
    (mY : ∀ i, Measurable (Y i)) (h01 : ∀ i ω, Y i ω = 0 ∨ Y i ω = 1)
    (hr : ∀ i, ∫ ω, Y i ω ∂μ = r i) (J : Finset κ) (T : κ → Finset ι) (c : κ → ℝ) (k : ℕ) :
    ∫ ω, (∑ j ∈ J, c j * ∏ i ∈ T j, (Y i ω - r i)) ^ k ∂μ ≤
      ∑ f ∈ Fintype.piFinset fun _ : Fin k => J,
        if ∀ i ∈ univ.biUnion (fun l => T (f l)), (univ.filter fun l => i ∈ T (f l)).card ≠ 1
        then
          (∏ l, |c (f l)|) * ∏ i ∈ univ.biUnion (fun l => T (f l)), r i
        else 0 := by
  have := hY.isProbabilityMeasure
  have hr0 (i : ι) : 0 ≤ r i := hr i ▸ integral_nonneg fun ω => by
    rcases h01 i ω with h | h <;> simp [h]
  have hY1 (i : ι) : Integrable (Y i) μ := Integrable.of_bound (mY i).aestronglyMeasurable 1
    (ae_of_all _ fun ω => by rcases h01 i ω with h | h <;> simp [h])
  have hr1 (i : ι) : r i ≤ 1 := by
    rw [← hr i]
    calc ∫ ω, Y i ω ∂μ ≤ ∫ _, (1 : ℝ) ∂μ := integral_mono (hY1 i) (integrable_const 1)
          fun ω => by rcases h01 i ω with h | h <;> simp [h]
      _ = 1 := by simp
  have hb (i : ι) (ω : Ω) : |Y i ω - r i| ≤ 1 := by
    rcases h01 i ω with h | h <;> rw [h, abs_le] <;> constructor <;> linarith [hr0 i, hr1 i]
  set cnt : (Fin k → κ) → ι → ℕ := fun f i => (univ.filter fun l => i ∈ T (f l)).card
  set U : (Fin k → κ) → Finset ι := fun f => univ.biUnion fun l => T (f l)
  have hexp (ω : Ω) : (∑ j ∈ J, c j * ∏ i ∈ T j, (Y i ω - r i)) ^ k =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => J),
        (∏ l, c (f l)) * ∏ i ∈ U f, (Y i ω - r i) ^ cnt f i := by
    rw [← Fin.prod_const, prod_univ_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [prod_mul_distrib, prod_prod_eq_prod_biUnion_pow]
  have hint (f : Fin k → κ) : Integrable (fun ω => (∏ l, c (f l)) *
      ∏ i ∈ U f, (Y i ω - r i) ^ cnt f i) μ := by
    refine (integrable_finset_prod_of_bound (U f) (f := fun i ω => (Y i ω - r i) ^ cnt f i)
      (fun i => ((mY i).sub_const _).pow_const _) (fun _ => 1) fun i ω => ?_).const_mul _
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (hb i ω)
  simp_rw [hexp]
  rw [integral_finsetSum _ fun f _ => hint f]
  refine sum_le_sum fun f _ => ?_
  rw [integral_const_mul, hY.integral_finset_prod_comp mY _
    (fun i x => (x - r i) ^ cnt f i) fun i => (measurable_id.sub_const _).pow_const _]
  split_ifs with hg
  · refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_prod, abs_prod]
    refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => ?_)
      (prod_nonneg fun _ _ => abs_nonneg _)
    have h1 : 1 ≤ cnt f i := by
      obtain ⟨l, -, hl⟩ := mem_biUnion.1 hi
      exact card_pos.2 ⟨l, mem_filter.2 ⟨mem_univ _, hl⟩⟩
    exact abs_integral_sub_pow_le_of_zero_one (mY i) (h01 i) (hr i)
      (by have := hg i hi; simp only [cnt] at h1 ⊢; omega)
  · push Not at hg
    obtain ⟨i, hiU, hi⟩ := hg
    have hz : ∫ ω, (Y i ω - r i) ^ cnt f i ∂μ = 0 := by
      simp only [cnt] at hi ⊢
      rw [hi]
      simp only [pow_one]
      rw [integral_sub (hY1 i) (integrable_const _), hr i, integral_const,
        probReal_univ, one_smul, sub_self]
    rw [prod_eq_zero hiU hz, mul_zero]

end Expansion

section Counting

variable {κ W : Type*} [DecidableEq W]

/-- **Counting tuples by the size of their union.** If adding one set `a_j`, `j ∈ J`, of size
at most `m` to a set `U` of size at most `R` costs `∑_{j ∈ J} x^{|a_j \ U|} ≤ D`, then
`∑_{(j_1, …, j_k) ∈ J^k} x^{|U ∪ ⋃_l a_{j_l}|} ≤ D^k x^{|U|}` whenever `|U| + m k ≤ R`. -/
theorem _root_.Finset.sum_piFinset_pow_card_union_biUnion_le (J : Finset κ) (a : κ → Finset W)
    {x D : ℝ} (hx : 0 ≤ x) {m R : ℕ} (ha : ∀ j ∈ J, (a j).card ≤ m)
    (hD : ∀ U : Finset W, U.card ≤ R → ∑ j ∈ J, x ^ (a j \ U).card ≤ D) :
    ∀ (k : ℕ) (U : Finset W), U.card + m * k ≤ R →
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => J),
        x ^ (U ∪ univ.biUnion fun l => a (f l)).card ≤ D ^ k * x ^ U.card := by
  have hD0 : 0 ≤ D := le_trans (sum_nonneg fun j _ => pow_nonneg hx _) (hD ∅ (by simp))
  intro k
  induction k with
  | zero =>
    intro U _
    simp
  | succ k ih =>
    intro U hU
    have hsplit : (Fintype.piFinset fun _ : Fin (k + 1) => J) =
        ((Fintype.piFinset fun _ : Fin (k + 1) => J).filter fun _ => True) :=
      (filter_true_of_mem fun _ _ => trivial).symm
    rw [hsplit, filter_piFinset_eq_map_consEquiv (fun _ : Fin (k + 1) => J)
      (fun _ => True), sum_map, sum_product, filter_true_of_mem fun _ _ => trivial]
    have hstep (j : κ) (hj : j ∈ J) : ∑ g ∈ Fintype.piFinset (Fin.tail fun _ : Fin (k + 1) => J),
        x ^ (U ∪ univ.biUnion fun l => a ((Fin.consEquiv fun _ : Fin (k + 1) => κ).toEmbedding
          (j, g) l)).card ≤ D ^ k * x ^ (U ∪ a j).card := by
      have e (g : Fin k → κ) : (U ∪ univ.biUnion fun l => a ((Fin.consEquiv
          fun _ : Fin (k + 1) => κ).toEmbedding (j, g) l)) =
          (U ∪ a j) ∪ univ.biUnion fun l => a (g l) := by
        ext y
        simp [Fin.exists_fin_succ]
      simp_rw [e]
      refine ih (U ∪ a j) ?_
      have := card_union_le U (a j)
      have := ha j hj
      rw [Nat.mul_succ] at hU
      omega
    calc _ ≤ ∑ j ∈ J, D ^ k * x ^ (U ∪ a j).card := sum_le_sum hstep
      _ = D ^ k * x ^ U.card * ∑ j ∈ J, x ^ (a j \ U).card := by
          rw [mul_sum]
          refine sum_congr rfl fun j _ => ?_
          rw [union_comm, ← card_sdiff_add_card, pow_add]
          ring
      _ ≤ D ^ k * x ^ U.card * D :=
          mul_le_mul_of_nonneg_left (hD U (by omega)) (by positivity)
      _ = D ^ (k + 1) * x ^ U.card := by ring

/-- `∑_{α ⊆ W, |α| = m} x^{|α \ U|} ≤ exp(|U| + |W| x)` for `x ≥ 0`: the left side is at most
`∏_{y ∈ W} (1 + w_y)`, with `w_y = 1` on `U` and `x` off `U`. -/
theorem _root_.Finset.sum_powersetCard_pow_card_sdiff_le [Fintype W] (m : ℕ) (U : Finset W) {x : ℝ}
    (hx : 0 ≤ x) :
    ∑ α ∈ (univ : Finset W).powersetCard m, x ^ (α \ U).card ≤
      Real.exp (U.card + Fintype.card W * x) := by
  set w : W → ℝ := fun y => if y ∈ U then 1 else x
  have hw0 (y : W) : 0 ≤ w y := by simp only [w]; split_ifs <;> linarith
  have hα (α : Finset W) : x ^ (α \ U).card = ∏ y ∈ α, w y := by
    simp only [w]
    rw [prod_ite, prod_const_one, one_mul, prod_const, sdiff_eq_filter]
  calc ∑ α ∈ (univ : Finset W).powersetCard m, x ^ (α \ U).card
        = ∑ α ∈ (univ : Finset W).powersetCard m, ∏ y ∈ α, w y := sum_congr rfl fun α _ => hα α
    _ ≤ ∑ t ∈ (univ : Finset W).powerset, ∏ y ∈ t, w y :=
        sum_le_sum_of_subset_of_nonneg
          (fun t ht => mem_powerset.2 (mem_powersetCard.1 ht).1)
          fun t _ _ => prod_nonneg fun y _ => hw0 y
    _ = ∏ y, (1 + w y) := (prod_one_add _).symm
    _ ≤ Real.exp (∑ y, w y) := Real.prod_one_add_le_exp_sum _ hw0
    _ ≤ Real.exp (U.card + Fintype.card W * x) := by
        refine Real.exp_le_exp.2 ?_
        simp only [w]
        rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
          filter_mem_eq_inter, univ_inter]
        have : ((univ.filter fun y => y ∉ U).card : ℝ) ≤ Fintype.card W := by
          exact_mod_cast card_le_univ _
        nlinarith

end Counting

end ProbabilityTheory
