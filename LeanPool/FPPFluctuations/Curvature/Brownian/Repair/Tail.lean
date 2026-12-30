/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Defs.Layers
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Lattice.PassageTime
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Chords
import LeanPool.FPPFluctuations.Curvature.Brownian.Repair.Finiteness
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.Strip.PassageTime
import LeanPool.FPPFluctuations.Lattice.StripCompare.Boxes
import LeanPool.FPPFluctuations.Lattice.StripCompare.LocalTests
import LeanPool.FPPFluctuations.Lattice.StripCompare.PathTests
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The cost of imposing cuts along a free geodesic, with a uniform stretched-exponential tail
(pl:3058–3071). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance FPPLattice
open scoped NNReal ENNReal Topology

namespace FPPCurvature

private theorem repair_polynomial_absorbed {c α : ℝ} (hc : 0 < c) (hα : 0 < α) :
    ∀ᶠ k : ℝ in atTop, 81 * k ^ (84 : ℕ) * Real.exp (-(c * k ^ α)) ≤ 1 := by
  have hlim := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (84 / α) c hc).comp
    (tendsto_rpow_atTop hα)).const_mul 81
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (eventually_le_nhds zero_lt_one), eventually_ge_atTop (0 : ℝ)]
    with k hk hk₀
  change 81 * ((k ^ α) ^ (84 / α) * Real.exp (-c * k ^ α)) ≤ 1 at hk
  rw [← Real.rpow_mul hk₀, mul_div_cancel₀ _ hα.ne', Real.rpow_ofNat, neg_mul, ← mul_assoc] at hk
  exact hk

private theorem repair_width_le {k A : ℝ} (hk : 1 ≤ k) (hA : 0 ≤ A) :
    A * (4 * (k ^ (20 : ℕ)) ^ (101 / 100 : ℝ)) ≤ 4 * A * k ^ (41 / 2 : ℝ) := by
  rw [← Real.rpow_natCast_mul (zero_le_one.trans hk)]
  have he : (20 : ℝ) * (101 / 100) ≤ 41 / 2 := by norm_num
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hk he)
    (show 0 ≤ 4 * A by positivity)
  simpa only [Nat.cast_ofNat, mul_left_comm A 4, mul_assoc] using h

private theorem repair_cutoff_error (K k : ℝ) (hK : 0 ≤ K) (hk : 1 ≤ k) :
    K * (2 * k ^ (21 : ℕ)) ^ (3 / 4 : ℝ) ≤ 2 * K * k ^ (16 : ℕ) := by
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity),
    ← Real.rpow_natCast_mul (zero_le_one.trans hk)]
  have h₂ : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (3 / 4 : ℝ) ≤ 1)
  have hk' : k ^ ((21 : ℕ) * (3 / 4 : ℝ)) ≤ k ^ (16 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hk (by norm_num)
  rw [mul_comm 2 K, mul_assoc K 2]
  exact mul_le_mul_of_nonneg_left (mul_le_mul h₂ hk' (by positivity) (by norm_num)) hK

private theorem repair_strip_tests (P : Measure (Config 1)) (S : Finset (Vertex 1))
    (L : ℕ) (hL : 2 ≤ L) (v B : ℝ) (hv : 0 ≤ v)
    (hpair : ∀ x z : Vertex 1, x.1 + (L : ℤ) = z.1 →
      |((z.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * L →
      P {ω | v < (stripTime x.1 z.1 ω x z).toReal - (passageTime ω x z : ℝ)} ≤
        ENNReal.ofReal B) :
    P {ω | ∃ x ∈ S, ∃ z ∈ S, x.1 + (L : ℤ) = z.1 ∧ |((z.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * L ∧
        (passageTime ω x z : ℝ≥0∞) + ENNReal.ofReal v < stripTime x.1 z.1 ω x z} ≤
      ENNReal.ofReal ((S.card : ℝ) ^ 2 * B) := by
  let Bad (xz : Vertex 1 × Vertex 1) : Set (Config 1) :=
    {ω | xz.1.1 + (L : ℤ) = xz.2.1 ∧ |((xz.2.2 0 - xz.1.2 0 : ℤ) : ℝ)| ≤ 3 * L ∧
      v < (stripTime xz.1.1 xz.2.1 ω xz.1 xz.2).toReal - (passageTime ω xz.1 xz.2 : ℝ)}
  have hsub : {ω | ∃ x ∈ S, ∃ z ∈ S, x.1 + (L : ℤ) = z.1 ∧
      |((z.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * L ∧
      (passageTime ω x z : ℝ≥0∞) + ENNReal.ofReal v < stripTime x.1 z.1 ω x z} ⊆
      ⋃ xz ∈ S ×ˢ S, Bad xz := by
    rintro ω ⟨x, hx, z, hz, hwidth, hslope, hbad⟩
    have hab : x.1 + 2 ≤ z.1 := by omega
    have hfaces : x.1 ≤ z.1 := by omega
    have hfin := stripTime_lt_top hab ω ⟨le_rfl, hfaces⟩ ⟨hfaces, le_rfl⟩
    have hreal := (ENNReal.toReal_lt_toReal
      (ENNReal.add_ne_top.mpr ⟨ENNReal.coe_ne_top, ENNReal.ofReal_ne_top⟩) hfin.ne).mpr hbad
    rw [ENNReal.toReal_add ENNReal.coe_ne_top ENNReal.ofReal_ne_top,
      ENNReal.coe_toReal, ENNReal.toReal_ofReal hv] at hreal
    exact mem_iUnion₂.mpr ⟨(x, z), Finset.mem_product.mpr ⟨hx, hz⟩,
      hwidth, hslope, by linarith only [hreal]⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  calc
    _ ≤ ∑ _xz ∈ S ×ˢ S, ENNReal.ofReal B := by
      apply Finset.sum_le_sum
      rintro ⟨x, z⟩ _
      by_cases hw : x.1 + (L : ℤ) = z.1
      · by_cases hs : |((z.2 0 - x.2 0 : ℤ) : ℝ)| ≤ 3 * L
        · exact (measure_mono (s := Bad (x, z)) fun _ h => h.2.2).trans (hpair x z hw hs)
        · rw [show Bad (x, z) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ h => hs h.2.1,
            measure_empty]
          exact zero_le
      · rw [show Bad (x, z) = ∅ from Set.eq_empty_iff_forall_notMem.mpr fun _ h => hw h.1,
          measure_empty]
        exact zero_le
    _ = _ := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by
        positivity)]
      simp only [Finset.card_product, Nat.cast_mul, pow_two]

private theorem repair_card_sq_le (x : Vertex 1) {k : ℕ} (hk : 1 ≤ k) :
    ((stripCompareBox x (k ^ 21)).card : ℝ) ^ 2 ≤ 81 * (k : ℝ) ^ (84 : ℕ) := by
  have ha : (1 : ℝ) ≤ (k : ℝ) ^ (21 : ℕ) := one_le_pow₀ (by exact_mod_cast hk)
  have hcard : ((stripCompareBox x (k ^ 21)).card : ℝ) ≤ (2 * (k : ℝ) ^ (21 : ℕ) + 1) ^ (2 : ℕ) :=
    by
    exact_mod_cast stripCompare_card_box_le x (k ^ 21)
  calc
    _ ≤ ((3 * (k : ℝ) ^ (21 : ℕ)) ^ (2 : ℕ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hcard.trans
        (pow_le_pow_left₀ (by positivity) (by linarith only [ha]) _)) _
    _ = _ := by ring

/-- The statement assumed as `h_strictConvex_timeConstant_of_useful` in
`layeredTime_sub_passageTime_le_of_useful_of_inputs`. -/
private abbrev StrictConvexTimeConstantOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1}

/-- The statement assumed as `h_measure_stripTime_sub_passageTime_stretched_of_useful` in
`layeredTime_sub_passageTime_le_of_useful_of_inputs`. -/
private abbrev MeasureStripTimeSubPassageTimeStretchedOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (M : ℝ),
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
          |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
          P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ)))

/-- The conclusion of `layeredTime_sub_passageTime_le_of_useful_of_inputs`. -/
private abbrev LayeredTimeSubPassageTimeLeOfUsefulOfInputsConclusion
    (P : Measure (Config 1)) (A : ℝ) : Prop :=
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ i j : ℤ, i < j →
      ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
        (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
        (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
          layeredTime (k ^ 19) i j ω y w) ∧
        P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
              ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
            layeredTime (k ^ 19) i j ω y w} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ)))

private theorem layeredTime_sub_passageTime_le_of_useful_of_inputs_core_hqs (_M : ℕ) (β : ℝ) :
    let α : ℝ := min 1 (19 / 64 * β)
    ∀ (N : ℕ) (k : ℕ) (_hk : max 2 N ≤ k) (_i : ℤ) (_j : ℤ) (_hk₂ : 2 ≤ k) (_hk₁ : 1 ≤ k)
      (_hkR : 1 ≤ (↑k : ℝ)) (_hk₀ : 0 ≤ (↑k : ℝ)),
    let r : ℕ := k ^ 21
    let q : ℝ := (↑k : ℝ) ^ α
    q ≤ √(2 * (↑r : ℝ)) := by
  intro α N k hk i j hk₂ hk₁ hkR hk₀ r q
  rw [Real.sqrt_eq_rpow]
  have hpow : q ≤ ((k : ℝ) ^ (21 : ℕ)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast_mul hk₀]
    exact Real.rpow_le_rpow_of_exponent_le hkR ((min_le_left _ _).trans (by norm_num))
  have hr_cast : (r : ℝ) = (k : ℝ) ^ (21 : ℕ) := by
    dsimp only [r]
    exact Nat.cast_pow _ _
  have hpow_nonneg := pow_nonneg hk₀ 21
  apply hpow.trans (Real.rpow_le_rpow hpow_nonneg _ (by norm_num))
  rw [hr_cast]
  linarith only [hpow_nonneg]

/-- The proof of `layeredTime_sub_passageTime_le_of_useful_of_inputs`, stated with names for its
long hypotheses and its conclusion. -/
private theorem layeredTime_sub_passageTime_le_of_useful_of_inputs_core
    (h_strictConvex_timeConstant_of_useful : StrictConvexTimeConstantOfUsefulInput)
    (h_measure_stripTime_sub_passageTime_stretched_of_useful :
      MeasureStripTimeSubPassageTimeStretchedOfUsefulInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A : ℝ) (hA : 1 ≤ A) :
    LayeredTimeSubPassageTimeLeOfUsefulOfInputsConclusion P A := by
  unfold LayeredTimeSubPassageTimeLeOfUsefulOfInputsConclusion
  classical
  obtain ⟨δ, hδ, hrepair⟩ := exists_layeredTime_repair_bound μ
    (h_strictConvex_timeConstant_of_useful F hU P hP μ hμ)
  obtain ⟨M, D, d, hM, hD, hd, hgeo⟩ := exists_measure_no_short_geodesic_le F hU.assumptionW 2
  obtain ⟨K, hK, hfree⟩ := measure_exists_abs_passageTime_sub_timeConstant_gt_of_mem_finset_le
    F hU.assumptionW
  obtain ⟨b, B, β, hb, hB, hβ, hstrip⟩ :=
    h_measure_stripTime_sub_passageTime_stretched_of_useful F hU P hP μ hμ 3
  let α := min 1 ((19 / 64 : ℝ) * β)
  let c := min d (min 1 b) / 2
  let C := D + 1 + B
  have hα : 0 < α := lt_min zero_lt_one (by positivity)
  have hc : 0 < c := div_pos (lt_min hd (lt_min zero_lt_one hb)) (by norm_num)
  have hC : 1 ≤ C := by dsimp [C]; linarith only [hD, hB]
  have hsmall : ∀ᶠ k : ℝ in atTop, 8 * K < δ * k ^ (3 : ℕ) := by
    have h := (tendsto_rpow_atTop (show (0 : ℝ) < 3 by norm_num)).eventually
      (eventually_gt_atTop (8 * K / δ))
    filter_upwards [h] with k hk
    have hh := (div_lt_iff₀ hδ).mp hk
    rw [Real.rpow_ofNat] at hh
    simpa only [mul_comm δ] using hh
  have hwidth : ∀ᶠ k : ℝ in atTop, 4 * A * (M : ℝ) ≤ k ^ (1 / 2 : ℝ) :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).eventually (eventually_ge_atTop _)
  obtain ⟨R, hR⟩ := eventually_atTop.mp
    (hsmall.and (hwidth.and (repair_polynomial_absorbed hc hα)))
  obtain ⟨N, hN⟩ := exists_nat_ge R
  refine ⟨c, C, α / 20, hc, zero_lt_one.trans_le hC, by positivity, max 2 N, le_max_left _ _, ?_⟩
  intro k hk i j hij hs y w hsl
  have hk₂ : 2 ≤ k := (le_max_left _ _).trans hk
  have hk₁ : 1 ≤ k := by omega
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk₁
  have hk₀ : (0 : ℝ) ≤ k := zero_le_one.trans hkR
  obtain ⟨herr, hfit, habsorb⟩ := hR (k : ℝ) (hN.trans (by
    exact_mod_cast (le_max_right 2 N).trans hk))
  let L : ℕ := k ^ 19
  let a : ℤ := i * L
  let n : ℕ := ((j - i) * (L : ℤ)).toNat
  let x := cutSite L i y
  let z := cutSite L j w
  let r : ℕ := k ^ 21
  let S := stripCompareBox x r
  let v : ℝ := ((k : ℝ) ^ (19 : ℕ)) ^ (1 / 64 : ℝ)
  let q : ℝ := (k : ℝ) ^ α
  have hL : 2 ≤ L := hk₂.trans (le_self_pow₀ hk₁ (by decide : 19 ≠ 0))
  have hLcast : (L : ℝ) = (k : ℝ) ^ (19 : ℕ) := Nat.cast_pow _ _
  have hnInt : (n : ℤ) = (j - i) * (L : ℤ) :=
    Int.toNat_of_nonneg (mul_nonneg (by omega) (Nat.cast_nonneg L))
  have hn : (n : ℝ) = ((j - i : ℤ) : ℝ) * (k : ℝ) ^ (19 : ℕ) := by
    rw [← Int.cast_natCast, hnInt, Int.cast_mul, Int.cast_natCast, hLcast]
  have hz : z = vtx (a + n) w := by
    change vtx (j * L) w = vtx (i * L + n) w
    apply congrArg (fun a : ℤ => vtx a w)
    rw [hnInt]
    ring
  have hvr : 1 ≤ v := Real.one_le_rpow (one_le_pow₀ hkR) (by norm_num)
  have hrl : 1 ≤ (r : ℝ) := by exact_mod_cast (one_le_pow₀ hk₁ : 1 ≤ k ^ (21 : ℕ))
  have hrlen : M * n ≤ r := by
    have h := (hs.trans (repair_width_le hkR (zero_le_one.trans hA)))
    rw [← hn] at h
    have h' := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg M : (0 : ℝ) ≤ M)
    have h'' := mul_le_mul_of_nonneg_right hfit (Real.rpow_nonneg hk₀ (41 / 2))
    have hsum : (k : ℝ) ^ (1 / 2 : ℝ) * (k : ℝ) ^ (41 / 2 : ℝ) = (r : ℝ) := by
      rw [← Real.rpow_add (zero_lt_one.trans_le hkR), show (1 / 2 + 41 / 2 : ℝ) = 21 by norm_num,
        Real.rpow_ofNat, Nat.cast_pow]
    rw [hsum] at h''
    have hreal : (M : ℝ) * n ≤ r := calc
      _ ≤ (M : ℝ) * (4 * A * (k : ℝ) ^ (41 / 2 : ℝ)) := h'
      _ = (4 * A * M) * (k : ℝ) ^ (41 / 2 : ℝ) := by ring
      _ ≤ _ := h''
    exact_mod_cast hreal
  have hE : 4 * (2 * K * (k : ℝ) ^ (16 : ℕ)) < δ * (L : ℝ) := by
    have h := mul_lt_mul_of_pos_right herr (pow_pos (zero_lt_one.trans_le hkR) 16)
    rw [hLcast, show (19 : ℕ) = 3 + 16 by decide, pow_add]
    linarith only [h]
  let G : Set (Config 1) := {ω | ¬ ∃ p : (latticeGraph 1).Walk x z,
    walkCost ω p = passageTime ω x z ∧ p.length ≤ M * n}
  let T : Set (Config 1) := {ω | ∃ u ∈ S, ∃ u' ∈ S,
    K * (max (2 * (r : ℝ)) ‖point u' - point u‖) ^ (3 / 4 : ℝ) <
      |(passageTime ω u u' : ℝ) - μ.val (point u' - point u)|}
  let H : Set (Config 1) := {ω | ∃ u ∈ S, ∃ u' ∈ S,
    u.1 + (L : ℤ) = u'.1 ∧ |((u'.2 0 - u.2 0 : ℤ) : ℝ)| ≤ 3 * L ∧
      (passageTime ω u u' : ℝ≥0∞) + ENNReal.ofReal v < stripTime u.1 u'.1 ω u u'}
  have hG : P G ≤ ENNReal.ofReal (D * Real.exp (-(d * n))) := by
    unfold G
    rw [hz]
    apply hgeo P hP n a y w
    rw [hn, ← Int.cast_sub]
    exact hsl
  have hT := hfree P hP μ hμ (2 * (r : ℝ)) (by linarith only [hrl]) S
  have hH : P H ≤ ENNReal.ofReal ((S.card : ℝ) ^ 2 * (B * Real.exp (-(b * v ^ β)))) := by
    refine repair_strip_tests P S L hL v _ (zero_le_one.trans hvr) ?_
    intro u u' hwidth' hsl'
    apply hstrip u u' (by omega) _ v hvr
    rw [show u'.1 - u.1 = (L : ℤ) by omega, Int.cast_natCast]
    exact hsl'
  have hsub : {ω | (passageTime ω x z : ℝ≥0∞) +
      ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * v) < layeredTime L i j ω y w} ⊆ G ∪ T ∪ H := by
    intro ω hω
    by_contra hout
    rw [mem_union, not_or, mem_union, not_or] at hout
    obtain ⟨p, hp, hlen⟩ : ∃ p : (latticeGraph 1).Walk x z,
        walkCost ω p = passageTime ω x z ∧ p.length ≤ M * n := not_not.mp hout.1.1
    have hnear (u : Vertex 1) (hu : u ∈ p.support) : ‖point u - point x‖ ≤ (r : ℝ) :=
      (CurvatureVariance.Infra.FPP.norm_point_sub_le_length_of_mem p hu).trans
        (by exact_mod_cast hlen.trans hrlen)
    have hmem (u : Vertex 1) (hu : u ∈ p.support) : u ∈ S := stripCompare_mem_box (hnear u hu)
    have htest (u : Vertex 1) (hu : u ∈ p.support) (u' : Vertex 1) (hu' : u' ∈ p.support) :
        |(passageTime ω u u' : ℝ) - μ.val (point u' - point u)| ≤ 2 * K * (k : ℝ) ^ (16 : ℕ) := by
      have hh := le_of_not_gt fun h => hout.1.2 ⟨u, hmem u hu, u', hmem u' hu', h⟩
      have hd' : ‖point u' - point u‖ ≤ 2 * (r : ℝ) := by
        rw [← sub_sub_sub_cancel_right (point u') (point u) (point x)]
        exact (norm_sub_le _ _).trans (by linarith only [hnear u hu, hnear u' hu'])
      rw [max_eq_left hd'] at hh
      exact hh.trans (by simpa only [r, Nat.cast_pow] using repair_cutoff_error K k hK.le hkR)
    have hp' := hrepair hL hij (by simpa only [hLcast] using hsl) ω p hp _ hE (ENNReal.ofReal v)
      htest (fun u hu u' hu' hw hs' => le_of_not_gt fun h =>
        hout.2 ⟨u, hmem u hu, u', hmem u' hu', hw, hs', h⟩)
    have hcost : ((j - i).toNat : ℝ≥0∞) * ENNReal.ofReal v ≤
        ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * v) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
        ← Int.cast_natCast, Int.toNat_of_nonneg (by omega : 0 ≤ j - i)]
      apply ENNReal.ofReal_le_ofReal
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left
        (by exact_mod_cast (show 0 ≤ j - i by omega)) hC) (zero_le_one.trans hvr)
    exact (not_lt_of_ge (hp'.trans (add_le_add_right hcost _))) hω
  have hq₀ : 0 ≤ q := Real.rpow_nonneg hk₀ _
  have hqn : q ≤ n := by
    rw [hn]
    have hji : (1 : ℝ) ≤ ((j - i : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ j - i by omega)
    exact (by
      dsimp only [q]
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hkR ((min_le_left _ _).trans (by norm_num))
      : q ≤ (k : ℝ) ^ (19 : ℕ)).trans (le_mul_of_one_le_left (by positivity) hji)
  have hqs : q ≤ Real.sqrt (2 * (r : ℝ)) := by
    exact layeredTime_sub_passageTime_le_of_useful_of_inputs_core_hqs M β N k hk i j hk₂ hk₁ hkR
      hk₀
  have hqv : q ≤ v ^ β := by
    rw [show v ^ β = (k : ℝ) ^ ((19 / 64 : ℝ) * β) by
      dsimp only [v]
      rw [← Real.rpow_natCast_mul hk₀, ← Real.rpow_mul hk₀]
      norm_num]
    exact Real.rpow_le_rpow_of_exponent_le hkR (min_le_right _ _)
  have hrate {a t : ℝ} (ha : min d (min 1 b) ≤ a) (ht : q ≤ t) :
      Real.exp (-(a * t)) ≤ Real.exp (-(c * q)) * Real.exp (-(c * q)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul ha ht hq₀
      ((le_of_lt (lt_min hd (lt_min zero_lt_one hb))).trans ha)
    dsimp [c]
    linarith only [h]
  have hcard : (S.card : ℝ) ^ 2 * Real.exp (-(c * q)) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (repair_card_sq_le x hk₁) (Real.exp_nonneg _)).trans habsorb
  have he : Real.exp (-(c * q)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hc.le hq₀))
  have hG' := hG.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((hrate (min_le_left _ _) hqn).trans (mul_le_of_le_one_left (Real.exp_nonneg _) he)) hD.le))
  have hbound {a t B' : ℝ} (ha : min d (min 1 b) ≤ a) (ht : q ≤ t) (hB' : 0 ≤ B') :
      (S.card : ℝ) ^ 2 * (B' * Real.exp (-(a * t))) ≤ B' * Real.exp (-(c * q)) := by
    calc
      _ ≤ (S.card : ℝ) ^ 2 * (B' * (Real.exp (-(c * q)) * Real.exp (-(c * q)))) := by
        gcongr
        exact hrate ha ht
      _ = ((S.card : ℝ) ^ 2 * Real.exp (-(c * q))) * (B' * Real.exp (-(c * q))) := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) hcard
  have hT' : P T ≤ ENNReal.ofReal (1 * Real.exp (-(c * q))) := by
    refine hT.trans (ENNReal.ofReal_le_ofReal ?_)
    simpa only [one_mul] using hbound (B' := 1) (le_trans (min_le_right _ _) (min_le_left _ _))
      hqs zero_le_one
  have hH' := hH.trans (ENNReal.ofReal_le_ofReal (hbound
    (le_trans (min_le_right _ _) (min_le_right _ _)) hqv hB.le))
  refine ⟨fun ω => layeredTime_lt_top hL hij ω y w, fun ω => layeredTime_ge_passageTime ω y w, ?_⟩
  calc
    _ ≤ (P G + P T) + P H := (measure_mono hsub).trans
      ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
    _ ≤ ENNReal.ofReal (D * Real.exp (-(c * q))) + ENNReal.ofReal (1 * Real.exp (-(c * q))) +
        ENNReal.ofReal (B * Real.exp (-(c * q))) := add_le_add (add_le_add hG' hT') hH'
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul, ← add_mul]
      change ENNReal.ofReal (C * Real.exp (-(c * q))) =
        ENNReal.ofReal (C * Real.exp (-(c * (((k : ℝ) ^ (20 : ℕ)) ^ (α / 20)))))
      rw [← Real.rpow_natCast_mul hk₀]
      norm_num [mul_div_cancel₀, q, show (20 : ℝ) * (α / 20) = α by ring]

/-- h:repair / h:pinned (pl:3058–3062), with the exact CC-ANGLE and CE-STRIP inputs. -/
theorem layeredTime_sub_passageTime_le_of_useful_of_inputs
    (h_strictConvex_timeConstant_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        StrictConvex ℝ {x : Pt 1 | μ.val x ≤ 1})
    (h_measure_stripTime_sub_passageTime_stretched_of_useful :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (M : ℝ),
        ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∀ x y : Vertex 1, x.1 + 2 ≤ y.1 →
          |((y.2 0 - x.2 0 : ℤ) : ℝ)| ≤ M * ((y.1 - x.1 : ℤ) : ℝ) → ∀ v : ℝ, 1 ≤ v →
          P {ω | v < (stripTime x.1 y.1 ω x y).toReal - (passageTime ω x y : ℝ)} ≤
            ENNReal.ofReal (C * Real.exp (-(c * v ^ θ))))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (A : ℝ) (hA : 1 ≤ A) :
    ∃ c C θ : ℝ, 0 < c ∧ 0 < C ∧ 0 < θ ∧ ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k : ℕ, k₀ ≤ k →
      ∀ i j : ℤ, i < j →
      ((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19 ≤ A * (4 * ((k : ℝ) ^ 20) ^ (101 / 100 : ℝ)) →
      ∀ y w : ℤ, |((w - y : ℤ) : ℝ)| ≤ 2 * (((j - i : ℤ) : ℝ) * (k : ℝ) ^ 19) →
        (∀ ω, layeredTime (k ^ 19) i j ω y w < ⊤) ∧
        (∀ ω, ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) ≤
          layeredTime (k ^ 19) i j ω y w) ∧
        P {ω | ((passageTime ω (cutSite (k ^ 19) i y) (cutSite (k ^ 19) j w) : ℝ≥0) : ℝ≥0∞) +
              ENNReal.ofReal (C * ((j - i : ℤ) : ℝ) * ((k : ℝ) ^ 19) ^ (1 / 64 : ℝ)) <
            layeredTime (k ^ 19) i j ω y w} ≤
          ENNReal.ofReal (C * Real.exp (-(c * ((k : ℝ) ^ 20) ^ θ))) :=
  layeredTime_sub_passageTime_le_of_useful_of_inputs_core h_strictConvex_timeConstant_of_useful
    h_measure_stripTime_sub_passageTime_stretched_of_useful F hU P hP μ hμ A hA

end FPPCurvature
