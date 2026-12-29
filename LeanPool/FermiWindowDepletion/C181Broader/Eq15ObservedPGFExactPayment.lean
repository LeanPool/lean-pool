/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15BernoulliPrefixChosenAtom
public import LeanPool.FermiWindowDepletion.C181Broader.Eq15ChosenAtomLogPayment
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16ActualCountPGFNatIndex
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16BernoulliPrefixLimitPGF
public import LeanPool.FermiWindowDepletion.C181Broader.Eq16PGFCoeffUnique
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Eq15 Observed PGF Exact Payment -/

public section
noncomputable section
open Set Filter MeasureTheory
open scoped Topology

namespace C181Broader

/-- One native success pattern paid at the exact observed singleton,
using only the already identified PGF and the existing finite coefficient
limit. Neither the observed law nor its index ordering is replaced. -/
theorem eq15_observed_pgf_pattern (ρ : Measure ℕ) [IsProbabilityMeasure ρ] (p : ℕ → ℝ)
    (hSummP : Summable p) (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1)
    (hPGF : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Integrable (fun k : ℕ => z^k) ρ ∧
      HasProd (fun i => 1-p i + z * p i) (∫ k : ℕ, z^k ∂ρ)) (J : Finset ℕ) :
    (∏' i : ℕ, if i ∈ J then p i else 1-p i) ≤ ρ.real {J.card} := by
  classical
  obtain ⟨q, hq, hBounds, _⟩ := eq16_bernoulli_prefix_coeff_limit p hp₀ hp₁ hSummP
  let bs (k : ℕ) := ρ.real {k}
  have hb (k : ℕ) : 0 ≤ bs k ∧ bs k ≤ 1 := ⟨measureReal_nonneg, measureReal_le_one⟩
  have hEq : q = bs := by
    apply eq16_pgf_coeff_unique q bs hBounds hb
    intro z hz₀ hz₁
    have hz := hPGF z hz₀.le hz₁.le
    exact eq16_bernoulli_prefix_limit_pgf_natural p q hp₀ hp₁ hBounds hq ρ hz₀.le hz₁
      hz.1 hz.2
  have hLimit : Tendsto (fun n : ℕ => (eq16BernoulliPrefix p n).coeff J.card)
      atTop (𝓝 (ρ.real {J.card})) := by
    simpa only [hEq] using hq J.card
  let f (i : ℕ) := if i ∈ J then p i - 1 else -(p i)
  have hSumF : Summable f := by
    apply hSummP.neg.congr_cofinite
    filter_upwards [J.finite_toSet.compl_mem_cofinite] with i hi
    have hn : i ∉ J := hi
    simp only [f, ite_eq_right hn]
  have hm : Multipliable (fun i : ℕ => if i ∈ J then p i else 1-p i) := by
    apply (Real.multipliable_one_add_of_summable hSumF).congr
    intro i
    by_cases hi : i ∈ J
    · simp only [f, ite_eq_left hi]
      ring
    · simp only [f, ite_eq_right hi, sub_eq_add_neg]
  apply le_of_tendsto_of_tendsto hm.hasProd.tendsto_prod_nat hLimit
  filter_upwards [eventually_ge_atTop (J.sup id + 1)] with n hn
  apply eq15_bernoulli_prefix_chosen_atom p hp₀ hp₁ n J
  intro i hi
  have hle : i ≤ J.sup id := Finset.le_sup (f:=id) hi
  exact Finset.mem_range.mpr ((Nat.lt_succ_of_le hle).trans_le hn)

/-- Payment on the genuine left-profile high index set. Zero-padding
embeds this very spectrum into ℕ and preserves both multiplicity and
total trace. The return uses the original unpadded left high modes. -/
theorem eq15_observed_left_pattern_log_payment {I : Type*} [DecidableEq I] (ell : I → ℝ)
    (hSum : Summable ell) (h₀ : ∀ i, 0 ≤ ell i) (h₁ : ∀ i, ell i < 1)
    (H : Finset I) (hH : ∀ i, i ∈ H ↔ (1 : ℝ) / 2 ≤ ell i) (J : Finset H)
    (ρ : Measure ℕ) (hPGF : ∀ z : ℝ, 0 ≤ z → z ≤ 1 → Integrable (fun k : ℕ => z^k) ρ ∧
      HasProd (fun i => 1-ell i + z * ell i) (∫ k : ℕ, z^k ∂ρ)) :
    0 < ρ.real {J.card} ∧ -Real.log (ρ.real {J.card}) ≤
      (∑ i ∈ Finset.univ \ J, -Real.log (1-ell i.val)) + (J.card : ℝ) * Real.log 2 + 2 * (∑' i,
        ell i)
        := by
  classical
  obtain ⟨hPr, emb, hSumP, hP01, hNatPGF⟩ := eq16_actual_count_pgf_nat_index ell h₀
    (fun i => (h₁ i).le) hSum ρ hPGF
  let : IsProbabilityMeasure ρ := hPr
  let p := Function.extend (fun i => emb i) (fun i : Function.support ell => ell i.val) 0
  have hSup (i : H) : i.val ∈ Function.support ell :=
    ne_of_gt ((by norm_num : (0 : ℝ) < 1 / 2).trans_le ((hH i).1 i.property))
  let e : H ↪ ℕ :=
    ⟨fun i => emb ⟨i.val, hSup i⟩, fun _ _ h => Subtype.ext (congrArg (fun p : Function.support
      ell => (p : I)) (emb.injective h))⟩
  let HN := Finset.univ.map e
  let JN := J.map e
  have hJN : JN ⊆ HN := Finset.map_subset_map.mpr (Finset.subset_univ _)
  have hE (i : H) : p (e i) = ell i.val :=
    emb.injective.extend_apply _ _ ⟨i.val, hSup i⟩
  have hCut (i : ℕ) : i ∈ HN ↔ (1 : ℝ) / 2 ≤ p i := by
    constructor
    · intro hi
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 hi
      rw [hE]
      exact (hH j).1 j.property
    · intro hi
      by_cases h : ∃ k : Function.support ell, emb k = i
      · obtain ⟨k, rfl⟩ := h
        have hEq : p (emb k) = ell k.val := emb.injective.extend_apply _ _ k
        have hk : k.val ∈ H := (hH k.val).2 (hEq ▸ hi)
        exact Finset.mem_map.2 ⟨⟨k.val, hk⟩, Finset.mem_univ _, rfl⟩
      · rw [show p i = 0 from Function.extend_apply' _ _ _ h] at hi
        norm_num at hi
  have hP1 (i : ℕ) : p i < 1 := by
    by_cases h : ∃ k : Function.support ell, emb k = i
    · obtain ⟨k, rfl⟩ := h
      rw [show p (emb k) = ell k.val from emb.injective.extend_apply _ _ k]
      exact h₁ k.val
    · rw [show p i = 0 from Function.extend_apply' _ _ _ h]
      exact zero_lt_one
  have hTrace : (∑' i, p i) = ∑' i, ell i := by
    have hSub : HasSum (fun i : Function.support ell => ell i.val) (∑' i, ell i) :=
      (hasSum_subtype_iff_of_support_subset (Set.Subset.refl _)).2 hSum.hasSum
    exact ((hasSum_extend_zero emb.injective).2 hSub).tsum_eq
  have hA := eq15_observed_pgf_pattern ρ p hSumP (fun i => (hP01 i).1) (fun i => (hP01 i).2)
    hNatPGF JN
  have hPay := eq15_chosen_atom_log_payment p hSumP (fun i => (hP01 i).1) hP1
    HN JN hCut hJN hA
  have hDiff : HN \ JN = (Finset.univ \ J).map e := by
    ext n
    constructor
    · intro hn
      obtain ⟨hnH, hnJ⟩ := Finset.mem_sdiff.1 hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hnH
      have hNot : i ∉ J := fun h => hnJ (Finset.mem_map.2 ⟨i, h, rfl⟩)
      exact Finset.mem_map.2 ⟨i, Finset.mem_sdiff.2 ⟨hi, hNot⟩, rfl⟩
    · intro hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hn
      refine Finset.mem_sdiff.2 ⟨Finset.mem_map.2 ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
      intro hh
      obtain ⟨j, hj, he⟩ := Finset.mem_map.1 hh
      exact (Finset.mem_sdiff.1 hi).2 (e.injective he ▸ hj)
  have hCard : JN.card = J.card := Finset.card_map e
  rw [hCard, hTrace, hDiff, Finset.sum_map] at hPay
  simpa only [hE] using hPay

end C181Broader
