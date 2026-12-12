/-
Copyright (c) 2026 Michel Hua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michel Hua
-/
module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Order.Filter.AtTopBot.Finset

/-!
# Hoeffding products of independent bounded variables

Algebraic and probabilistic facts behind the Hoeffding (chaos) expansion of sums of products
`∑_{H ∈ 𝓗} ∏_{α ∈ H} X_α` of independent random variables, as used for motif (subgraph) counts.

## Main results

* `Finset.sum_prod_eq_sum_powerset_prod_sub`, `Finset.sum_prod_eq_sum_coeff_prod_sub`: the
  algebraic Hoeffding expansion of a sum of products `∑_{H ∈ 𝓗} ∏_{α ∈ H} x_α` around
  centring values, and its version with the two sums interchanged (each `J` weighted by the
  number of `H ∈ 𝓗` containing it);
* `Finset.prod_eq_ite_of_mem_zero_one`, `Finset.prod_prod_eq_prod_biUnion_of_mem_zero_one`:
  products of `{0,1}`-valued numbers, where repeated factors do not matter;
* `ProbabilityTheory.integrable_finset_prod_of_bound`: integrability of bounded finite products;
* `ProbabilityTheory.iIndepFun.integral_finset_prod_comp`: the expectation of a product over a
  sub-finset of independent variables factorises, without integrability assumptions;
* `ProbabilityTheory.integral_prod_centered_mul_prod_centered`: the products
  `∏_{i ∈ I} (X_i - E X_i)` are orthogonal in `L²` for independent bounded variables;
* `ProbabilityTheory.integral_sq_sum_coeff_prod_centered`: the resulting Parseval identity;
* `ProbabilityTheory.integral_comp_of_mem_zero_one`: `E[f(X)] = (1-p) f(0) + p f(1)` for a
  `{0,1}`-valued `X` of mean `p`;
* `Filter.tendsto_atTop_finset_inf'_iff`: a finite minimum of sequences tends to `+∞` iff each of
  them does.

## References

* W. Hoeffding, *A class of statistics with asymptotically normal distribution*,
  Ann. Math. Statist. 19 (1948) 293–325, doi:10.1214/aoms/1177730196.
-/

@[expose] public section

open MeasureTheory Filter

namespace Finset

variable {ι R : Type*} [CommRing R]

/-- Expanding each product `∏_{α ∈ H} x_α = ∏_{α ∈ H} (m_α + (x_α - m_α))` over the subsets
`J ⊆ H` (inclusion–exclusion / Hoeffding expansion of a sum of products). -/
theorem sum_prod_eq_sum_powerset_prod_sub [DecidableEq ι] (𝓗 : Finset (Finset ι))
    (x m : ι → R) :
    ∑ H ∈ 𝓗, ∏ α ∈ H, x α =
      ∑ H ∈ 𝓗, ∑ J ∈ H.powerset, (∏ α ∈ H \ J, m α) * ∏ α ∈ J, (x α - m α) := by
  exact sum_congr rfl fun H _ => by simpa [mul_comm] using prod_add (fun α => x α - m α) m H

/-- The Hoeffding expansion of `∑_{H ∈ 𝓗} ∏_{α ∈ H} x_α` around a constant `p` when all
`H ∈ 𝓗` have the same cardinality `e`, with the sums interchanged: each `J` receives the weight
`p ^ (e - |J|)` times the number of `H ∈ 𝓗` containing `J`. -/
theorem sum_prod_eq_sum_coeff_prod_sub [Fintype ι] [DecidableEq ι] (𝓗 : Finset (Finset ι))
    {e : ℕ} (h𝓗 : ∀ H ∈ 𝓗, H.card = e) (x : ι → R) (p : R) :
    ∑ H ∈ 𝓗, ∏ α ∈ H, x α =
      ∑ J : Finset ι, (p ^ (e - J.card) * (#{H ∈ 𝓗 | J ⊆ H} : R)) *
        ∏ α ∈ J, (x α - p) := by
  rw [sum_prod_eq_sum_powerset_prod_sub 𝓗 x (fun _ => p)]
  have step : ∀ H ∈ 𝓗, ∑ J ∈ H.powerset, (∏ _α ∈ H \ J, p) * ∏ α ∈ J, (x α - p) =
      ∑ J : Finset ι, if J ⊆ H then p ^ (e - J.card) * ∏ α ∈ J, (x α - p) else 0 := by
    intro H hH
    rw [← sum_filter]
    refine sum_congr (by ext J; simp) fun J hJ => ?_
    rw [prod_const, card_sdiff_of_subset (mem_filter.1 hJ).2, h𝓗 H hH]
  rw [sum_congr rfl step, sum_comm]
  refine sum_congr rfl fun J _ => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  ring

/-- A product of `{0,1}`-valued numbers is `1` if all factors are `1`, and `0` otherwise. -/
theorem prod_eq_ite_of_mem_zero_one (s : Finset ι) (z : ι → R) (hz : ∀ i, z i = 0 ∨ z i = 1)
    [Decidable (∀ i ∈ s, z i = 1)] :
    ∏ i ∈ s, z i = if ∀ i ∈ s, z i = 1 then 1 else 0 := by
  split_ifs with h
  · exact prod_eq_one h
  · push Not at h
    obtain ⟨i, hi, hi1⟩ := h
    exact prod_eq_zero hi ((hz i).resolve_right hi1)

/-- For `{0,1}`-valued numbers (idempotent factors), a product of products over the blocks
`t α`, `α ∈ S`, equals the product over the union of the blocks: repetitions do not matter. -/
theorem prod_prod_eq_prod_biUnion_of_mem_zero_one {κ : Type*} [DecidableEq ι] (S : Finset κ)
    (t : κ → Finset ι) (z : ι → R) (hz : ∀ i, z i = 0 ∨ z i = 1) :
    ∏ α ∈ S, ∏ i ∈ t α, z i = ∏ i ∈ S.biUnion t, z i := by
  classical
  have h1 : ∀ α, ∏ i ∈ t α, z i = 0 ∨ ∏ i ∈ t α, z i = 1 := fun α => by
    rw [prod_eq_ite_of_mem_zero_one _ z hz]
    split_ifs <;> simp
  rw [prod_eq_ite_of_mem_zero_one S (fun α => ∏ i ∈ t α, z i) h1,
    prod_eq_ite_of_mem_zero_one _ z hz]
  have key : (∀ α ∈ S, ∏ i ∈ t α, z i = 1) ↔ ∀ i ∈ S.biUnion t, z i = 1 := by
    simp only [mem_biUnion, forall_exists_index, and_imp]
    exact ⟨fun h i α hα hi => (hz i).elim
      (fun h0 => h0.trans ((prod_eq_zero hi h0).symm.trans (h α hα))) id,
      fun h α hα => prod_eq_one fun i hi => h i α hα hi⟩
  simp only [key]

end Finset

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- For independent real random variables, the expectation of `∏_{i ∈ s} g_i (X_i)` factorises,
for any measurable `g_i` (no integrability needed: `0 * ∞` conventions of the Bochner integral
are handled by Mathlib's `iIndepFun.integral_fun_prod_comp`). -/
theorem iIndepFun.integral_finset_prod_comp [Finite ι] {X : ι → Ω → ℝ}
    (hX : iIndepFun X μ) (mX : ∀ i, Measurable (X i)) (s : Finset ι) (g : ι → ℝ → ℝ)
    (hg : ∀ i, Measurable (g i)) :
    ∫ ω, ∏ i ∈ s, g i (X i ω) ∂μ = ∏ i ∈ s, ∫ ω, g i (X i ω) ∂μ := by
  classical
  have := Fintype.ofFinite ι
  have := hX.isProbabilityMeasure
  have h := hX.integral_fun_prod_comp (f := fun i x => if i ∈ s then g i x else 1)
    (fun i => (mX i).aemeasurable)
    fun i => by
      by_cases hi : i ∈ s <;> simp [hi, (hg i).aestronglyMeasurable, aestronglyMeasurable_const]
  simp only [Fintype.prod_ite_mem] at h
  rw [h, ← Fintype.prod_ite_mem s]
  exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ s <;> simp [hi]

/-- A finite product of measurable functions bounded by constants is integrable. -/
theorem integrable_finset_prod_of_bound [IsFiniteMeasure μ] (s : Finset ι)
    {f : ι → Ω → ℝ} (hf : ∀ i, Measurable (f i)) (B : ι → ℝ) (hB : ∀ i ω, |f i ω| ≤ B i) :
    Integrable (fun ω => ∏ i ∈ s, f i ω) μ := by
  refine Integrable.of_bound (Finset.measurable_prod s fun i _ => hf i).aestronglyMeasurable
    (∏ i ∈ s, B i) (ae_of_all _ fun ω => ?_)
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hB i ω)

/-- **Orthogonality of the Hoeffding (Walsh) products.** For independent bounded real random
variables `X_i` with means `m_i`, the products `∏_{i ∈ I} (X_i - m_i)` and
`∏_{i ∈ J} (X_i - m_i)` are orthogonal in `L²` when `I ≠ J`, and the square of such a product has
expectation `∏_{i ∈ I} Var(X_i)`. -/
theorem integral_prod_centered_mul_prod_centered [Finite ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    (hX : iIndepFun X μ) (mX : ∀ i, Measurable (X i)) (C : ℝ) (hC : ∀ i ω, |X i ω| ≤ C)
    (m : ι → ℝ) (hm : ∀ i, ∫ ω, X i ω ∂μ = m i) (I J : Finset ι) :
    ∫ ω, (∏ i ∈ I, (X i ω - m i)) * ∏ i ∈ J, (X i ω - m i) ∂μ =
      if I = J then ∏ i ∈ I, ∫ ω, (X i ω - m i) ^ 2 ∂μ else 0 := by
  have := Fintype.ofFinite ι
  have := hX.isProbabilityMeasure
  set g : ι → ℝ → ℝ := fun i x =>
    (if i ∈ I then x - m i else 1) * (if i ∈ J then x - m i else 1) with hg_def
  have hg : ∀ i, Measurable (g i) := fun i => by
    simp only [hg_def]
    split_ifs <;> fun_prop
  have hpt (ω : Ω) : (∏ i ∈ I, (X i ω - m i)) * ∏ i ∈ J, (X i ω - m i) =
      ∏ i ∈ Finset.univ, g i (X i ω) := by
    simp only [hg_def, Finset.prod_mul_distrib, Fintype.prod_ite_mem]
  simp_rw [hpt]
  rw [hX.integral_finset_prod_comp mX Finset.univ g hg]
  have hint : ∀ i, Integrable (X i) μ := fun i =>
    Integrable.of_bound (mX i).aestronglyMeasurable C (ae_of_all _ fun ω => hC i ω)
  have hcent (i : ι) : ∫ ω, (X i ω - m i) ∂μ = 0 := by
    simp [integral_sub (hint i) (integrable_const _), hm i]
  split_ifs with hIJ
  · subst hIJ
    rw [← Fintype.prod_ite_mem I]
    exact Finset.prod_congr rfl fun i _ => by by_cases hi : i ∈ I <;> simp [hg_def, hi, sq]
  · obtain ⟨i, hi⟩ : ∃ i, (i ∈ I ∧ i ∉ J) ∨ (i ∉ I ∧ i ∈ J) := by
      by_contra! h
      exact hIJ (Finset.ext fun i => by have := h i; tauto)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rcases hi with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [hg_def, h1, h2, hcent i]

/-- **Parseval identity for the Hoeffding decomposition** with respect to independent bounded
variables: `E[(∑_{J ∈ T} a_J ∏_{i ∈ J} (X_i - m_i))²] = ∑_{J ∈ T} a_J² ∏_{i ∈ J} Var(X_i)`. -/
theorem integral_sq_sum_coeff_prod_centered [Finite ι] {X : ι → Ω → ℝ}
    (hX : iIndepFun X μ) (mX : ∀ i, Measurable (X i)) (C : ℝ) (hC : ∀ i ω, |X i ω| ≤ C)
    (m : ι → ℝ) (hm : ∀ i, ∫ ω, X i ω ∂μ = m i) (T : Finset (Finset ι)) (a : Finset ι → ℝ) :
    ∫ ω, (∑ J ∈ T, a J * ∏ i ∈ J, (X i ω - m i)) ^ 2 ∂μ =
      ∑ J ∈ T, a J ^ 2 * ∏ i ∈ J, ∫ ω, (X i ω - m i) ^ 2 ∂μ := by
  classical
  have := hX.isProbabilityMeasure
  have hb : ∀ i ω, |X i ω - m i| ≤ C + |m i| := fun i ω =>
    (abs_sub _ _).trans (by linarith [hC i ω])
  have hI : ∀ I : Finset ι, Integrable (fun ω => ∏ i ∈ I, (X i ω - m i)) μ := fun I =>
    integrable_finset_prod_of_bound I (fun i => (mX i).sub_const _) _ hb
  have hbdd : ∀ I : Finset ι, ∀ ω, ‖∏ i ∈ I, (X i ω - m i)‖ ≤ ∏ i ∈ I, (C + |m i|) :=
    fun I ω => by
      rw [Real.norm_eq_abs, Finset.abs_prod]
      exact Finset.prod_le_prod₀ (fun i _ => abs_nonneg _) (fun i _ => hb i ω)
  have hIJ : ∀ I J : Finset ι, Integrable (fun ω => a I * a J *
      ((∏ i ∈ I, (X i ω - m i)) * ∏ i ∈ J, (X i ω - m i))) μ := fun I J =>
    ((hI J).bdd_mul (hI I).aestronglyMeasurable (ae_of_all _ (hbdd I))).const_mul _
  have hexp (ω : Ω) : (∑ J ∈ T, a J * ∏ i ∈ J, (X i ω - m i)) ^ 2 =
      ∑ I ∈ T, ∑ J ∈ T, a I * a J * ((∏ i ∈ I, (X i ω - m i)) * ∏ i ∈ J, (X i ω - m i)) := by
    rw [sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  simp_rw [hexp]
  rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hIJ I J]
  refine Finset.sum_congr rfl fun I hIT => ?_
  rw [integral_finsetSum _ fun J _ => hIJ I J]
  simp_rw [integral_const_mul,
    integral_prod_centered_mul_prod_centered hX mX C hC m hm, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq T I]
  simp [hIT, sq]

/-- For a random variable with values in `{0, 1}` and mean `p`, `E[f(X)] = (1-p) f(0) + p f(1)`
for every `f : ℝ → ℝ`. -/
theorem integral_comp_of_mem_zero_one [IsProbabilityMeasure μ] {X : Ω → ℝ}
    (mX : Measurable X) (h01 : ∀ ω, X ω = 0 ∨ X ω = 1) {p : ℝ} (hp : ∫ ω, X ω ∂μ = p)
    (f : ℝ → ℝ) :
    ∫ ω, f (X ω) ∂μ = (1 - p) * f 0 + p * f 1 := by
  have hpt : ∀ ω, f (X ω) = f 0 + (f 1 - f 0) * X ω := fun ω => by
    rcases h01 ω with h | h <;> simp [h]
  have hint : Integrable X μ :=
    Integrable.of_bound mX.aestronglyMeasurable 1 (ae_of_all _ fun ω => by
      rcases h01 ω with h | h <;> simp [h])
  simp_rw [hpt]
  rw [integral_add (integrable_const _) (hint.const_mul _), integral_const_mul, hp,
    integral_const]
  simp
  ring

end ProbabilityTheory

namespace Filter

/-- A finite minimum of real sequences tends to `+∞` if and only if each of them does. -/
theorem tendsto_atTop_finset_inf'_iff {α β : Type*} [Preorder β] {s : Finset α}
    (hs : s.Nonempty) (f : α → β → ℝ) :
    Tendsto (fun n => s.inf' hs (f · n)) atTop atTop ↔ ∀ a ∈ s, Tendsto (f a) atTop atTop := by
  refine ⟨fun h a ha => tendsto_atTop_mono (fun n => Finset.inf'_le _ ha) h,
    fun h => tendsto_atTop.2 fun b => ?_⟩
  filter_upwards [(eventually_all_finset s).2 fun a ha => tendsto_atTop.1 (h a ha) b] with n hn
  exact (Finset.le_inf'_iff hs _).2 hn

end Filter
