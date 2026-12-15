/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect.FirstBudget
public import LeanPool.FPPFluctuations.CurvatureVariance.Statements.Weights.AssumptionW
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Lattice.PowTest
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A measurable event with simultaneous large-radius tests in a deterministic box. -/

public section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace FPPLattice

open CurvatureVariance

/-- Tolerance for the first local test at longitudinal scale `s`. -/
@[expose] noncomputable def powFirstTestDelta (n : ℕ) (s : ℝ) : ℝ :=
  (Real.log n / s) ^ (1 / 10 : ℝ)

private theorem pow_direct_first_test_at_radius {n : ℕ} {s : ℝ}
    (hL : 1 ≤ Real.log n) (hU : 1 ≤ Real.log (Real.log n)) (hs : powFirstTestRadius n ≤ s) :
    0 < s ∧ s ^ (-(1 / 10) : ℝ) ≤ powFirstTestDelta n s ∧
      powFirstTestDelta n s ≤ (Real.log (Real.log n))⁻¹ ∧
      Real.log n * Real.log (Real.log n) ^ (6 : ℕ) ≤ powFirstTestDelta n s ^ (4 : ℕ) * s := by
  let L := Real.log n
  let U := Real.log L
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hU₀ : 0 < U := zero_lt_one.trans_le hU
  have hT : 0 < powFirstTestRadius n := by unfold powFirstTestRadius; positivity
  have hs₀ := hT.trans_le hs
  change 0 < s ∧ s ^ (-(1 / 10) : ℝ) ≤ (L / s) ^ (1 / 10 : ℝ) ∧
    (L / s) ^ (1 / 10 : ℝ) ≤ U⁻¹ ∧ L * U ^ (6 : ℕ) ≤ ((L / s) ^ (1 / 10 : ℝ)) ^ (4 : ℕ) * s
  refine ⟨hs₀, ?_, ?_, ?_⟩
  · have he : (1 / s) ^ (1 / 10 : ℝ) = s ^ (-(1 / 10) : ℝ) := by
      rw [Real.div_rpow zero_le_one hs₀.le, Real.one_rpow, one_div, Real.rpow_neg hs₀.le]
    rw [← he]
    exact Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right hL hs₀.le) (by norm_num)
  · calc
      _ ≤ (L / (L * U ^ (10 : ℕ))) ^ (1 / 10 : ℝ) :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hL₀.le hT hs) (by norm_num)
      _ = _ := by
        rw [div_mul_eq_div_div, div_self hL₀.ne', one_div, Real.inv_rpow (by positivity),
          ← Real.rpow_natCast_mul hU₀.le]
        norm_num
  · have he : ((L / s) ^ (1 / 10 : ℝ)) ^ (4 : ℕ) * s = L ^ (2 / 5 : ℝ) * s ^ (3 / 5 : ℝ) := by
      rw [← Real.rpow_mul_natCast (by positivity), show (1 / 10 : ℝ) * (4 : ℕ) = 2 / 5 by norm_num,
        Real.div_rpow hL₀.le hs₀.le, div_mul_eq_mul_div, mul_div_assoc,
        show (3 / 5 : ℝ) = 1 - 2 / 5 by norm_num, Real.rpow_sub hs₀, Real.rpow_one]
    rw [he]
    calc
      _ = L ^ (2 / 5 : ℝ) * (L * U ^ (10 : ℕ)) ^ (3 / 5 : ℝ) := by
        rw [Real.mul_rpow hL₀.le (by positivity), ← Real.rpow_natCast_mul hU₀.le, ← mul_assoc,
          ← Real.rpow_add hL₀]
        norm_num [Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hT.le hs (by norm_num)) (by positivity)

/-- The regular centers are tested at every integer radius in the specified finite range.
The radius upper bound and the box have sizes proportional to the strip width. -/
theorem pow_direct_exists_first_test_event
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hW : AssumptionW 1 F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (K : ℕ) (A : ℝ), 1 ≤ K ∧ 0 < A ∧
      ∀ B : ℝ, 1 ≤ B → ∀ q : ℝ, 0 < q → ∃ n₀ : ℕ, 2 ≤ n₀ ∧ ∀ n : ℕ, n₀ ≤ n →
        ∃ G : Set (Config 1), MeasurableSet G ∧ P Gᶜ ≤ ENNReal.ofReal ((n : ℝ) ^ (-q)) ∧
          ∀ ω ∈ G, ∀ x ∈ stripCompareBox 0 ⌈(B + 1) * (n : ℝ)⌉₊,
            ∀ s : ℕ, powFirstTestRadius n ≤ s → (s : ℝ) ≤ 6 * B * n →
              powFirstTestDelta n s ≤ 1 / (60 * B) ∧
              PowLocalTest μ n x s K A (powFirstTestDelta n s) ω := by
  classical
  obtain ⟨K, r₀, A, c, C, δ₀, hK, _, hA, hc, hC, hδ₀, _, htest, _⟩ :=
    pow_measure_localTest_fail_of_exp F hexp hW P hP μ hμ
  refine ⟨K, A, (by decide : 1 ≤ 2).trans hK, hA, ?_⟩
  intro B hB q _hq
  let J := (2 * B + 5) ^ (2 : ℕ) * (6 * B + 2)
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hloglog : Tendsto (fun n : ℕ => Real.log (Real.log n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hlog
  let W := max 1 (max δ₀⁻¹ (max (60 * B) ((q + 4) / c)))
  have he : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ J * C ≤ (n : ℝ) ∧
      max 1 (r₀ : ℝ) ≤ Real.log n ∧ W ≤ Real.log (Real.log n) := by
    filter_upwards [eventually_ge_atTop 2, tendsto_natCast_atTop_atTop.eventually_ge_atTop (J * C),
      hlog.eventually_ge_atTop (max 1 (r₀ : ℝ)), hloglog.eventually_ge_atTop W] with n hn hJn hL hU
    exact ⟨hn, hJn, hL, hU⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp he
  refine ⟨max 2 N, le_max_left _ _, ?_⟩
  intro n hn
  obtain ⟨hn₂, hJn, hL, hU⟩ := hN n ((le_max_right _ _).trans hn)
  let L := Real.log n
  let U := Real.log L
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
  have hU₁ : 1 ≤ U := (le_max_left _ _).trans hU
  have hU₀ : 0 < U := zero_lt_one.trans_le hU₁
  have hn₁ : 1 ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hn₀ : 0 < (n : ℝ) := zero_lt_one.trans_le hn₁
  let S := stripCompareBox 0 ⌈(B + 1) * (n : ℝ)⌉₊
  let I := Finset.Icc ⌈powFirstTestRadius n⌉₊ ⌈6 * B * (n : ℝ)⌉₊
  let V := S ×ˢ I
  let E (v : Vertex 1 × ℕ) : Set (Config 1) :=
    {ω | ¬ PowLocalTest μ n v.1 v.2 K A (powFirstTestDelta n v.2) ω}
  let H := ⋃ v ∈ V, E v
  have hR (s : ℕ) (hs : powFirstTestRadius n ≤ s) :
      r₀ ≤ s ∧ (s : ℝ) ^ (-1 / 10 : ℝ) ≤ powFirstTestDelta n s ∧
      powFirstTestDelta n s ≤ min δ₀ (1 / (60 * B)) ∧
      (q + 4) * L ≤ c * powFirstTestDelta n s ^ (4 : ℕ) * (s : ℝ) := by
    obtain ⟨hs₀, hsmall, hδ, htail⟩ := pow_direct_first_test_at_radius hL₁ hU₁ hs
    have hr : r₀ ≤ s := by
      have hh := (le_max_right _ _).trans (hL.trans
        ((le_mul_of_one_le_right (zero_le_one.trans hL₁) (one_le_pow₀ hU₁)).trans hs))
      exact_mod_cast hh
    have hd' : δ₀⁻¹ ≤ U := ((le_max_left _ _).trans (le_max_right _ _)).trans hU
    have hb' : 60 * B ≤ U :=
      (((le_max_left _ _).trans (le_max_right δ₀⁻¹ _)).trans (le_max_right 1 _)).trans hU
    have hq' : (q + 4) / c ≤ U :=
      (((le_max_right _ _).trans (le_max_right δ₀⁻¹ _)).trans (le_max_right 1 _)).trans hU
    refine ⟨hr, (by simpa only [neg_div] using hsmall), le_min
      (hδ.trans (inv_le_comm₀ hU₀ hδ₀ |>.mpr hd'))
      (hδ.trans (by rw [one_div]; exact inv_anti₀ (by positivity) hb')), ?_⟩
    have hU₆ : U ≤ U ^ (6 : ℕ) := by
      simpa only [pow_one] using (pow_le_pow_right₀ hU₁ (by decide : 1 ≤ 6))
    have hcU : q + 4 ≤ c * U := by linarith only [(div_le_iff₀ hc).mp hq']
    calc
      _ ≤ (c * U) * L := mul_le_mul_of_nonneg_right hcU (zero_le_one.trans hL₁)
      _ = c * (L * U) := by ring
      _ ≤ c * (powFirstTestDelta n s ^ (4 : ℕ) * (s : ℝ)) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hU₆ (zero_le_one.trans hL₁)).trans
        htail) hc.le
      _ = _ := by ring
  have hspec (v : Vertex 1 × ℕ) (hv : v ∈ V) :
      MeasurableSet (E v) ∧ P (E v) ≤ ENNReal.ofReal (C * (n : ℝ) ^ (-(q + 4))) := by
    have hi := (Finset.mem_product.mp hv).2
    have hs : powFirstTestRadius n ≤ (v.2 : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (Finset.mem_Icc.mp hi).1)
    obtain ⟨hr, hδ, hδ', ht⟩ := hR v.2 hs
    obtain ⟨hm, hp⟩ := htest v.2 hr _ hδ (hδ'.trans (min_le_left _ _)) n hn₂ v.1
    refine ⟨hm, hp.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hC.le))⟩
    rw [Real.rpow_def_of_pos hn₀]
    exact Real.exp_le_exp.mpr (by linarith only [ht])
  have hcard : (V.card : ℝ) ≤ J * (n : ℝ) ^ (3 : ℕ) := by
    have hS : (S.card : ℝ) ≤ ((2 * B + 5) * n) ^ (2 : ℕ) := by
      have hb := stripCompare_card_box_le (0 : Vertex 1) ⌈(B + 1) * (n : ℝ)⌉₊
      have hb' : (S.card : ℝ) ≤ (2 * (⌈(B + 1) * (n : ℝ)⌉₊ : ℕ) + 1 : ℝ) ^ (2 : ℕ) := by
        exact_mod_cast hb
      refine hb'.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      linarith only [Nat.ceil_lt_add_one (by positivity : 0 ≤ (B + 1) * (n : ℝ)), hn₁]
    have hI : (I.card : ℝ) ≤ (6 * B + 2) * n := by
      have hi : I.card ≤ ⌈6 * B * (n : ℝ)⌉₊ + 1 := by
        dsimp only [I]
        rw [Nat.card_Icc]
        exact Nat.sub_le _ _
      have hi' : (I.card : ℝ) ≤ (⌈6 * B * (n : ℝ)⌉₊ : ℕ) + 1 := by exact_mod_cast hi
      linarith only [hi', Nat.ceil_lt_add_one (by positivity : 0 ≤ 6 * B * (n : ℝ)), hn₁]
    change ((S ×ˢ I).card : ℝ) ≤ _
    rw [Finset.card_product, Nat.cast_mul]
    exact (mul_le_mul hS hI (Nat.cast_nonneg _) (by positivity)).trans_eq (by dsimp only [J]; ring)
  refine ⟨Hᶜ, (V.measurableSet_biUnion fun v hv => (hspec v hv).1).compl, ?_, ?_⟩
  · rw [compl_compl]
    refine (measure_biUnion_finset_le V E).trans ((Finset.sum_le_sum fun v hv => (hspec v
    hv).2).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
    positivity)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (J * (n : ℝ) ^ (3 : ℕ)) * (C * (n : ℝ) ^ (-(q + 4))) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = (J * C) * ((n : ℝ) ^ (3 : ℕ) * (n : ℝ) ^ (-(q + 4))) := by ring
      _ ≤ _ := by
        refine (mul_le_mul_of_nonneg_right hJn (by positivity)).trans_eq ?_
        rw [← Real.rpow_natCast, ← Real.rpow_add hn₀]
        nth_rw 1 [← Real.rpow_one (n : ℝ)]
        rw [← Real.rpow_add hn₀]
        congr 1
        push_cast
        ring
  · intro ω hω x hx s hs hs'
    have hV : (x, s) ∈ V := Finset.mem_product.mpr ⟨hx, Finset.mem_Icc.mpr
      ⟨Nat.ceil_le.mpr hs, (by exact_mod_cast hs'.trans (Nat.le_ceil (6 * B * (n : ℝ))))⟩⟩
    exact ⟨(hR s hs).2.2.1.trans (min_le_right _ _), not_not.mp
      (fun he => hω (mem_iUnion₂.mpr ⟨(x, s), hV, he⟩))⟩

end FPPLattice
