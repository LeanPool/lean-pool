/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.PrimeTwist.Comparison

/-!
# The spectral input to the labelled path lemma

The threshold on the ambient scale is independent of the finite type of
vertices. The estimate holds for every prescribed subset of edges.
Separation implies a unit interval multiplicity of at most two.
-/

@[expose] public noncomputable section

open Complex MeasureTheory Filter Topology
open scoped ArithmeticFunction.vonMangoldt

namespace Chowla.PrimeTwist.Spectrum
open Finset
open scoped ComplexConjugate

open ErdosGRH Chowla.Paths

theorem tendsto_dyadic_card (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    Tendsto (fun Q : ℝ => ((dyadicPrimes Q).card : ℝ)) atTop atTop := by
  refine tendsto_atTop.mpr fun A => ?_
  let B := max A 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hsmall := Real.isLittleO_log_id_atTop.def (show 0 < 1 / (8 * B) by positivity)
  filter_upwards [eventually_ge_atTop 2, eventually_dyadic_lower hGRH, hsmall] with Q hQ hN h
  have hQ₀ : 0 < Q := by linarith
  have hlog : 0 < Real.log Q := Real.log_pos (by linarith)
  change ‖Real.log Q‖ ≤ 1 / (8 * B) * ‖Q‖ at h
  rw [Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hQ₀.le, div_mul_eq_mul_div,
    one_mul, le_div_iff₀ (by positivity)] at h
  have hh : 8 * B ≤ Q / Real.log Q := (le_div_iff₀ hlog).mpr (by linarith)
  exact (le_max_left A 1).trans (by linarith [hh.trans hN] : B ≤ ((dyadicPrimes Q).card : ℝ))

theorem eventually_absorb_discrepancy (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Q : ℝ in atTop, 0 < ((dyadicPrimes Q).card : ℝ) ∧
      discrepancyConst * 2 * ((dyadicPrimes Q).card : ℝ) ^ (-(2 : ℝ) / 3) ≤
        ((dyadicPrimes Q).card : ℝ) ^ (-(1 : ℝ) / 3) := by
  have ht := tendsto_dyadic_card hGRH
  have hp := (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 3 by norm_num)).comp ht
  filter_upwards [ht.eventually (eventually_gt_atTop 0),
    hp.eventually (eventually_ge_atTop (discrepancyConst * 2))] with Q hQ h
  refine ⟨hQ, ?_⟩
  let n := ((dyadicPrimes Q).card : ℝ)
  change discrepancyConst * 2 ≤ n ^ ((1 : ℝ) / 3) at h
  refine (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ n ^ (-(2 : ℝ) / 3))).trans ?_
  rw [← Real.rpow_add (show 0 < n from hQ), show (1 : ℝ) / 3 + -2 / 3 = -1 / 3 by ring]

theorem separation_localBound {ι : Type*} (S : Finset ι) {x : ι → ℝ}
    (hsep : ∀ i j, i ≠ j → 1 ≤ |x i - x j|) : LocalBound S x 2 := by
  classical
  have hhalf : ∀ a : ℝ, (S.filter fun i => a ≤ x i ∧ x i ≤ a + 1 / 2).card ≤ 1 := by
    intro a
    refine card_le_one.mpr ?_
    intro i hi j hj
    obtain ⟨_, hi₁, hi₂⟩ := mem_filter.mp hi
    obtain ⟨_, hj₁, hj₂⟩ := mem_filter.mp hj
    by_contra hij
    have hlt : |x i - x j| < 1 := by rw [abs_lt]; constructor <;> linarith
    exact (hsep i j hij).not_gt hlt
  intro a
  let L := S.filter fun i => a ≤ x i ∧ x i ≤ a + 1 / 2
  let R := S.filter fun i => a + 1 / 2 ≤ x i ∧ x i ≤ a + 1 / 2 + 1 / 2
  have hsub : S.filter (fun i => a ≤ x i ∧ x i ≤ a + 1) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨hi, hi₁, hi₂⟩ := mem_filter.mp hi
    rcases le_total (x i) (a + 1 / 2) with h | h
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hi, hi₁, h⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨hi, h, by linarith⟩))
  exact_mod_cast (card_le_card hsub).trans
    ((card_union_le L R).trans (Nat.add_le_add (hhalf a) (hhalf (a + 1 / 2))))

/-- Any one-separated configuration in the ambient band admits the prescribed
comparison. The normalization matches the kernels in the path argument. -/
theorem eventually_majorant (hGRH : GRH.DirichletLNonvanishingRightOfHalf) :
    ∀ᶠ Y : ℝ in atTop, ∀ Q : ℝ, Real.log Y ^ 44 ≤ Q → Q ≤ Y →
      ∀ {ι : Type*} [Fintype ι] (x : ι → ℝ) (E : ι → ι → Finset (ℕ × ℕ)),
      (∀ i, Y / 10 ≤ x i ∧ x i ≤ 10 * Y) →
      (∀ i j, i ≠ j → 1 ≤ |x i - x j|) →
      (∀ ⦃i j p q⦄, (p, q) ∈ E i j → p ∈ dyadicPrimes Q ∧ q ∈ dyadicPrimes Q) →
      (∀ ⦃i j p q⦄, (p, q) ∈ E i j → |(p : ℝ) * x i - q * x j| ≤ Q) →
      Majorant (1 / Y) arithmeticConst (((dyadicPrimes Q).card : ℝ) ^ (-(1 : ℝ) / 3))
        (fun i j => ((E i j).card : ℝ) * Y / ((dyadicPrimes Q).card : ℝ) ^ 2) := by
  obtain ⟨Q₀, hQ₀⟩ := eventually_atTop.mp (eventually_absorb_discrepancy hGRH)
  filter_upwards [eventually_ge_atTop 2,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 2),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop Q₀),
    eventually_norm_twisted_prime_expansion hGRH 2 (by norm_num)] with Y hY hYlog hY₀ hprime
  intro Q hQmin hQmax ι inst x E hscale hsep hl he
  have hQlog : Real.log Y ≤ Q := by
    refine le_trans ?_ hQmin
    simpa using pow_le_pow_right₀ (show 1 ≤ Real.log Y by linarith) (show 1 ≤ 44 by decide)
  have hQ : 2 ≤ Q := hYlog.trans hQlog
  obtain ⟨hN, hε⟩ := hQ₀ Q (hY₀.trans hQlog)
  have hY₁ : 1 ≤ Y := by linarith
  obtain ⟨hm, _, hm₂, htime⟩ :=
    grid_control hY₁ (show Y⁻¹ ≤ 1 by exact inv_le_one_of_one_le₀ hY₁) le_rfl
  have hx : Configuration univ x Y 2 := ⟨fun i _ => hscale i, separation_localBound _ hsep⟩
  have hE : Located univ univ E x x Q 1 := by
    intro i _ j _ p q h
    exact ⟨(hl h).1, (hl h).2, by simpa only [one_mul] using he h⟩
  have hb : PrimeBound 1 ⌈Y / 1⌉₊ (dyadicPrimes Q)
      (576000 * ((dyadicPrimes Q).card : ℝ) ^ ((2 : ℝ) / 3)) := by
    intro χ z hz
    have h₁ : ((1 : ℕ) : ℝ) ≤ Y ^ (2 : ℝ) := by
      rw [Nat.cast_one]
      exact Real.one_le_rpow hY₁ (by norm_num)
    exact hprime Q hQmin hQmax 1 h₁ χ (time z) (by rw [Real.rpow_two]; exact htime z hz)
  rw [mul_one] at hm₂
  have h := majorant_of_prime_bound (by linarith) (by linarith) hm hm₂ hx hN hE hb
  obtain ⟨A, hA, hsmall⟩ := h.error
  refine ⟨h.Cpos, by positivity, A, hA, fun f => ?_⟩
  exact (hsmall f).trans (mul_le_mul_of_nonneg_right hε
    (dot_nonneg (by positivity : 0 ≤ 1 / Y) univ f))

end Chowla.PrimeTwist.Spectrum
