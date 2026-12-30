/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApTight.Kernel
import LeanPool.FPPFluctuations.Lattice.ApLarge
import LeanPool.FPPFluctuations.Lattice.ApCells.Size
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.ApTight.Global
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import LeanPool.FPPFluctuations.Lattice.StrictCmp.HighEdges

/-! Uniform strip approximation on compact endpoint windows (aperture.tex, lines 482–487). -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

/-- The statement assumed as `h_exists_measure_stripTime_gt_passageTime_add_le_of_bounds` in
`apertureRecord_stripKernel_close_of_inputs`. -/
private abbrev ExistsMeasureStripTimeGtPassageTimeAddLeOfBoundsInput : Prop :=
    ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t₀ : ℝ) (_ht₀ : |t₀| ≤ 1)
      (d₀ D₀ b₀ δ r : ℝ) (_hd₀ : 0 < d₀) (_hD₀ : 0 < D₀) (_hδ : 1 / 2 < δ) (_hδ₁ : δ ≤
        1) (_hr : 0 < r)
      (_hG : ∀ v : ℝ, |v| ≤ r →
        d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
          slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
      (α L : ℝ) (_hα : 0 < α) (_hL : 0 < L),
      ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
        ∀ n : ℕ, 2 ≤ n → ∀ a i j : ℤ, |((j : ℝ) - i) / n - t₀| ≤ L * (n : ℝ) ^ (-α) →
          P {ω | (passageTime ω (vtx a i) (vtx (a + n) j) : ℝ≥0∞) +
              ENNReal.ofReal (C * Real.log n ^ C) < stripTime a (a + n) ω (vtx a i) (vtx (a + n)
                j)} ≤
            ENNReal.ofReal (Cq * (n : ℝ) ^ (-q))

private theorem apertureRecord_stripKernel_close_of_inputs_core_hcard (N : ℕ → ℤ) (B : ℝ)
    (_hB : (0 : ℝ) < B) :
    let M : ℝ := B + (2 : ℝ)
    ∀ (j : ℕ) (_hNj : (2 : ℝ) ≤ (↑(N j) : ℝ)),
    let m : ℕ := (N j).toNat
    ∀ (_hN2 : (2 : ℤ) ≤ N j) (_hm : (↑m : ℤ) = N j) (_hm2 : (2 : ℕ) ≤ m),
    let R : ℤ := ⌈M * (↑m : ℝ)⌉
    let I : Finset ℤ := Finset.Icc (-R) R
    ∀ (_hR : (0 : ℤ) ≤ R),
    (↑I.card : ℝ) ≤ ((2 : ℝ) * M + (3 : ℝ)) * (↑m : ℝ) := by
  intro M j hNj m hN2 hm hm2 R I hR
  dsimp only [I]
  rw [← Int.cast_natCast, Int.card_Icc_of_le (a := -R) (b := R) (by omega)]
  push_cast
  have hb := Int.ceil_lt_add_one (M * (m : ℝ))
  change (R : ℝ) < M * m + 1 at hb
  have hm1 : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  linarith only [hb, hm1]

private theorem apertureRecord_stripKernel_close_of_inputs_core_part2 (N : ℕ → ℤ) (B K : ℝ) :
    let M : ℝ := B + (2 : ℝ)
    ∀ (j : ℕ) (_hNj : (2 : ℝ) ≤ (↑(N j) : ℝ)),
    let m : ℕ := (N j).toNat
    ∀ (_hN2 : (2 : ℤ) ≤ N j) (_hm : (↑m : ℤ) = N j) (_hmR : (↑m : ℝ) = (↑(N j) : ℝ))
      (_hmp : (0 : ℝ) < (↑m : ℝ)),
    ENNReal.ofReal ((((2 : ℝ) * M + (3 : ℝ)) * (↑m : ℝ)) ^ (2 : ℕ) * (K * (↑m : ℝ) ^ (-3 : ℝ))) =
        ENNReal.ofReal (((2 : ℝ) * M + (3 : ℝ)) ^ (2 : ℕ) * K * (↑(N j) : ℝ) ^ (-1 : ℝ)) := by
  intro M j hNj m hN2 hm hmR hmp
  congr 1
  rw [← hmR, mul_pow]
  calc
    _ = (2 * M + 3) ^ 2 * K * ((m : ℝ) ^ 2 * (m : ℝ) ^ (-3 : ℝ)) := by ring
    _ = _ := by
      congr 1
      rw [← Real.rpow_natCast, show (↑(2 : ℕ) : ℝ) = 2 by norm_num, ← Real.rpow_add hmp]
      norm_num

/-- The proof of `apertureRecord_stripKernel_close_of_inputs`, stated with names for its long
hypotheses. -/
private theorem apertureRecord_stripKernel_close_of_inputs_core
    (h_exists_measure_stripTime_gt_passageTime_add_le_of_bounds :
      ExistsMeasureStripTimeGtPassageTimeAddLeOfBoundsInput) (F : Measure ℝ≥0)
    [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j) (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h)
    (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h)) (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    Tendsto (fun j => let c := S.chart hQ j
      P {ω | ∃ i k : ℤ, |(c.coords μ (vtx 0 i)).2| ≤ B ∧
        |(c.coords μ (vtx (N j) k)).2| ≤ B ∧
        (((c.freeKernel μ (N j) ω i k + ε : ℝ) : EReal) < c.stripKernel μ (N j) ω i k)})
      atTop (𝓝 0) := by
  let c := S.chart hQ
  let n (j : ℕ) : ℝ := S.n j
  let ℓ := min (h / 2) 1
  let H := h + 1
  have hℓ : 0 < ℓ := lt_min (half_pos hh) one_pos
  have hH : 0 < H := by dsimp [H]; positivity
  have hn : Tendsto n atTop atTop := tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  have hscale : ∀ᶠ j in atTop, ℓ * n j ≤ (N j : ℝ) ∧ (N j : ℝ) ≤ H * n j := by
    refine (hN.eventually (Ioo_mem_nhds (show ℓ < h from (min_le_left _ _).trans_lt (by linarith))
      (show h < H by dsimp [H]; linarith))).mono ?_
    intro j hj
    have hp : 0 < (S.n j : ℝ) := (c j).length_pos
    exact ⟨by simpa only [mul_comm] using (lt_div_iff₀ hp).mp hj.1 |>.le,
      (div_lt_iff₀ hp).mp hj.2 |>.le⟩
  have hM : Tendsto (fun j => (N j : ℝ)) atTop atTop :=
    tendsto_atTop_mono' _ (hscale.mono fun _ hj => hj.1) (hn.const_mul_atTop hℓ)
  obtain ⟨_, _, hsizes⟩ :=
    apertureRecord_sizes_of_bounds F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ
      hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨_, _, _, _, _, _, _, _, hpower⟩ := hsizes S hQ
  obtain ⟨σ, hσ, hpoly⟩ := hpower
    (bddAbove_apertureRecord_x F hexp (zero_atom_lt_bondCriticalProb_of_minWeight hatom) P hP μ hμ
      t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S)
  let L := (1 + 2 * B / ℓ) * H ^ σ
  have hL : 0 < L := by dsimp [L]; positivity
  obtain ⟨C, hC, htail⟩ := h_exists_measure_stripTime_gt_passageTime_add_le_of_bounds
    F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG σ L hσ hL
  obtain ⟨K, hK, htail⟩ := htail 3 (by norm_num)
  have hQlow : ∀ᶠ j in atTop, (n j) ^ (1 / 3 : ℝ) ≤ (c j).Q := by
    filter_upwards [S.tendsto.eventually_ge_atTop (1 : ℝ)] with j hj
    have hz : 1 ≤ S.z j := one_le_mul_of_one_le_of_one_le hj (S.one_le_x j)
    change (n j) ^ (1 / 3 : ℝ) ≤ apertureQ t₀ (n j) (c j).slope (S.z j)
    unfold apertureQ
    have hp := (c j).length_pos
    exact (le_mul_of_one_le_right (Real.rpow_nonneg hp.le _) hz).trans (le_add_of_nonneg_right
      (by have := zero_lt_one.trans_le hz; positivity))
  let p : ℝ := 1 / 3
  have hp : 0 < p := by norm_num [p]
  have hlog : ∀ᶠ j in atTop, C * Real.log (N j) ^ C ≤ ε * (c j).Q := by
    have hsmall := (isLittleO_log_rpow_rpow_atTop C hp).bound
      (show 0 < ε / (C * H ^ p) by positivity)
    filter_upwards [hM.eventually hsmall, hM.eventually_ge_atTop 2, hscale, hQlow] with j hj hNj
      hjscale hQj
    have hx : 0 < (N j : ℝ) := by linarith
    have hpow := Real.rpow_le_rpow hx.le hjscale.2 hp.le
    have hnp : 0 ≤ n j := (c j).length_pos.le
    rw [Real.mul_rpow hH.le hnp] at hpow
    have hlog' := (le_abs_self (Real.log (N j) ^ C)).trans (by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hx.le _)] using hj)
    calc
      _ ≤ C * (ε / (C * H ^ p) * (N j : ℝ) ^ p) := mul_le_mul_of_nonneg_left hlog' hC.le
      _ ≤ C * (ε / (C * H ^ p) * (H ^ p * (n j) ^ p)) := by gcongr
      _ = ε * (n j) ^ p := by field_simp
      _ ≤ ε * (c j).Q := mul_le_mul_of_nonneg_left hQj hε.le
  let M := B + 2
  have hlim : Tendsto (fun j => ENNReal.ofReal ((2 * M + 3) ^ 2 * K * (N j : ℝ) ^ (-1 : ℝ)))
      atTop (𝓝 0) := by
    have hl := ((tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 by norm_num)).comp hM).const_mul
      ((2 * M + 3) ^ 2 * K)
    have hcomp : Tendsto (fun j => ENNReal.ofReal ((2 * M + 3) ^ 2 * K * (N j : ℝ) ^ (-1 : ℝ)))
        atTop (𝓝 (ENNReal.ofReal (((2 * M + 3) ^ 2 * K) * 0))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hl
    simpa only [mul_zero, ENNReal.ofReal_zero] using hcomp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (.of_forall fun _ => zero_le) ?_
  have hdecay : Tendsto (fun j => (n j) ^ (-σ)) atTop (𝓝 0) := (tendsto_rpow_neg_atTop hσ).comp hn
  filter_upwards [hlog, hpoly, hscale, hM.eventually_ge_atTop 2, hdecay.eventually_le_const hℓ]
    with j hlogj hpolyj hsj hNj huj
  let m := (N j).toNat
  have hN2 : 2 ≤ N j := by exact_mod_cast hNj
  have hm : (m : ℤ) = N j := Int.toNat_of_nonneg (by omega)
  have hmR : (m : ℝ) = N j := by exact_mod_cast hm
  have hm2 : 2 ≤ m := by omega
  have hmp : 0 < (m : ℝ) := by rw [hmR]; linarith
  let t := (c j).slope
  let w := (c j).width μ
  let u := (c j).widthSlope μ
  have hw : w = n j * u := rfl
  have hnp : 0 < n j := (c j).length_pos
  have hwp : 0 < w := (c j).width_pos μ
  have hu : 0 ≤ u := (symWidth_spec μ _ (div_pos (c j).Q_pos (c j).length_pos)).1.le
  have hpolyj' : |t - t₀| + u ≤ (n j) ^ (-σ) := hpolyj
  have hwN : w ≤ (m : ℝ) := by
    rw [hw, hmR]
    exact (mul_le_mul_of_nonneg_left
      ((le_add_of_nonneg_left (abs_nonneg (t - t₀))).trans (hpolyj'.trans huj))
      hnp.le).trans (by simpa only [mul_comm] using hsj.1)
  have ht : |t| ≤ 2 := by
    have htadd := abs_add_le (t - t₀) t₀
    rw [sub_add_cancel] at htadd
    linarith only [htadd, ht₀, hpolyj', hu, huj, min_le_right (h / 2) (1 : ℝ)]
  have hratio : w / (m : ℝ) ≤ u / ℓ := by
    apply (div_le_div_iff₀ hmp hℓ).2
    rw [hw, hmR]
    simpa only [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hsj.1 hu
  have hpow : (n j) ^ (-σ) ≤ H ^ σ * (m : ℝ) ^ (-σ) := by
    have hle : (m : ℝ) / H ≤ n j := (div_le_iff₀ hH).2 (by rw [hmR, mul_comm]; exact hsj.2)
    calc
      _ ≤ ((m : ℝ) / H) ^ (-σ) := Real.rpow_le_rpow_of_nonpos (div_pos hmp hH) hle (neg_nonpos.mpr
        hσ.le)
      _ = _ := by rw [Real.div_rpow hmp.le hH.le, Real.rpow_neg hH.le, div_inv_eq_mul, mul_comm]
  let R := ⌈M * (m : ℝ)⌉
  let I := Finset.Icc (-R) R
  let E (ik : ℤ × ℤ) := {ω : Config 1 |
    (passageTime ω (vtx 0 ik.1) (vtx (N j) ik.2) : ℝ≥0∞) +
      ENNReal.ofReal (C * Real.log (m : ℝ) ^ C) < stripTime 0 (N j) ω (vtx 0 ik.1) (vtx (N j) ik.2)}
  let G (ik : ℤ × ℤ) := |((ik.2 : ℝ) - ik.1) / m - t₀| ≤ L * (m : ℝ) ^ (-σ)
  let J := (I ×ˢ I).filter G
  have hmem {i : ℤ} (hi : |(i : ℝ)| ≤ M * (m : ℝ)) : i ∈ I := by
    have hb := abs_le.mp (hi.trans (Int.le_ceil _))
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hb.1, by exact_mod_cast hb.2⟩
  have hsub : {ω | ∃ i k : ℤ, |((c j).coords μ (vtx 0 i)).2| ≤ B ∧
        |((c j).coords μ (vtx (N j) k)).2| ≤ B ∧
        ((((c j).freeKernel μ (N j) ω i k + ε : ℝ) : EReal) < (c j).stripKernel μ (N j) ω i k)}
      ⊆ ⋃ ik ∈ J, E ik := by
    rintro ω ⟨i, k, hi, hk, hcost⟩
    change |((i : ℝ) - t * (0 : ℤ)) / w| ≤ B at hi
    change |((k : ℝ) - t * (N j : ℝ)) / w| ≤ B at hk
    rw [Int.cast_zero, mul_zero, sub_zero, abs_div, abs_of_pos hwp, div_le_iff₀ hwp] at hi
    rw [abs_div, abs_of_pos hwp, div_le_iff₀ hwp, ← hmR] at hk
    have hBw := mul_le_mul_of_nonneg_left hwN hB.le
    have htm : |t * (m : ℝ)| ≤ 2 * m := by
      rw [abs_mul, abs_of_pos hmp]
      exact mul_le_mul_of_nonneg_right ht hmp.le
    have hki : |(k : ℝ)| ≤ M * (m : ℝ) := by
      have hb := abs_add_le ((k : ℝ) - t * (m : ℝ)) (t * (m : ℝ))
      rw [sub_add_cancel] at hb
      dsimp only [M]
      linarith only [hb, hk, hBw, htm]
    have hres : |(k : ℝ) - i - t * (m : ℝ)| ≤ 2 * B * w := by
      rw [show (k : ℝ) - i - t * (m : ℝ) = ((k : ℝ) - t * m) - i by ring]
      linarith only [abs_sub ((k : ℝ) - t * m) (i : ℝ), hi, hk]
    have hsl : |((k : ℝ) - i) / m - t₀| ≤ L * (m : ℝ) ^ (-σ) := calc
      _ ≤ |((k : ℝ) - i - t * m) / m| + |t - t₀| := by
        convert abs_add_le (((k : ℝ) - i - t * m) / m) (t - t₀) using 2
        field_simp
        ring
      _ ≤ 2 * B * (u / ℓ) + |t - t₀| := by
        rw [abs_div, abs_of_pos hmp]
        apply add_le_add_left
        exact (div_le_div_of_nonneg_right hres hmp.le).trans (by
          rw [mul_div_assoc]; gcongr)
      _ ≤ (1 + 2 * B / ℓ) * (n j) ^ (-σ) := by
        rw [add_mul, one_mul, add_comm ((n j) ^ (-σ)), div_mul_eq_mul_div, ← mul_div_assoc]
        have ha : |t - t₀| ≤ (n j) ^ (-σ) := by linarith only [hpolyj', hu]
        have hb : u ≤ (n j) ^ (-σ) := by linarith only [hpolyj', abs_nonneg (t - t₀)]
        gcongr
      _ ≤ _ := by dsimp only [L]; rw [mul_assoc]; gcongr
    refine mem_iUnion₂.mpr ⟨(i, k), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hmem ?_, hmem hki⟩, hsl⟩, ?_⟩
    · dsimp only [M]; linarith only [hi, hBw, hmp]
    · have hlogm : C * Real.log (m : ℝ) ^ C ≤ ε * (c j).Q := hmR.symm ▸ hlogj
      exact (c j).stripTime_add_lt_of_freeKernel_add_lt μ hN2 ω i k
        (mul_nonneg hC.le (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)) hlogm hcost
  have hbound (ik : ℤ × ℤ) (hik : ik ∈ J) : P (E ik) ≤
      ENNReal.ofReal (K * (m : ℝ) ^ (-3 : ℝ)) := by
    have hi := (Finset.mem_filter.mp hik).2
    simpa only [zero_add, hm] using htail m hm2 0 ik.1 ik.2 hi
  have hR : 0 ≤ R := by
    exact_mod_cast (show (0 : ℝ) ≤ (R : ℝ) from (by dsimp only [M]; positivity : 0 ≤
      M * (m : ℝ)).trans (Int.le_ceil _))
  have hcard : (I.card : ℝ) ≤ (2 * M + 3) * m := by
    exact apertureRecord_stripKernel_close_of_inputs_core_hcard N B hB j hNj hN2 hm hm2 hR
  have hcardJ : (J.card : ℝ) ≤ ((2 * M + 3) * m) ^ 2 := by
    have hh := Finset.card_filter_le (I ×ˢ I) G
    rw [Finset.card_product, ← sq] at hh
    exact (by exact_mod_cast hh : (J.card : ℝ) ≤ (I.card : ℝ) ^ 2).trans
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2)
  change P _ ≤ _
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le J E).trans ?_)
  calc
    _ ≤ ∑ ik ∈ J, ENNReal.ofReal (K * (m : ℝ) ^ (-3 : ℝ)) := Finset.sum_le_sum hbound
    _ = (J.card : ℝ≥0∞) * ENNReal.ofReal (K * (m : ℝ) ^ (-3 : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (((2 * M + 3) * m) ^ 2 * (K * (m : ℝ) ^ (-3 : ℝ))) := by
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcardJ (by positivity))
    _ = _ := by
      exact apertureRecord_stripKernel_close_of_inputs_core_part2 N B K j hNj hN2 hm hmR hmp

/-- Uniform compact strip approximation, conditional on the single-pair estimate from P-DIRS. -/
theorem apertureRecord_stripKernel_close_of_inputs
    (h_exists_measure_stripTime_gt_passageTime_add_le_of_bounds : ∀ (F : Measure ℝ≥0)
      [IsProbabilityMeasure F]
      (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
      (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
      (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (t₀ : ℝ) (_ht₀ : |t₀| ≤ 1)
      (d₀ D₀ b₀ δ r : ℝ) (_hd₀ : 0 < d₀) (_hD₀ : 0 < D₀) (_hδ : 1 / 2 < δ) (_hδ₁ : δ ≤
        1) (_hr : 0 < r)
      (_hG : ∀ v : ℝ, |v| ≤ r →
        d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
          slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
      (α L : ℝ) (_hα : 0 < α) (_hL : 0 < L),
      ∃ C : ℝ, 0 < C ∧ ∀ q : ℝ, 0 < q → ∃ Cq : ℝ, 0 < Cq ∧
        ∀ n : ℕ, 2 ≤ n → ∀ a i j : ℤ, |((j : ℝ) - i) / n - t₀| ≤ L * (n : ℝ) ^ (-α) →
          P {ω | (passageTime ω (vtx a i) (vtx (a + n) j) : ℝ≥0∞) +
              ENNReal.ofReal (C * Real.log n ^ C) < stripTime a (a + n) ω (vtx a i) (vtx (a + n)
                j)} ≤
            ENNReal.ofReal (Cq * (n : ℝ) ^ (-q)))
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (B ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    Tendsto (fun j => let c := S.chart hQ j
      P {ω | ∃ i k : ℤ, |(c.coords μ (vtx 0 i)).2| ≤ B ∧
        |(c.coords μ (vtx (N j) k)).2| ≤ B ∧
        (((c.freeKernel μ (N j) ω i k + ε : ℝ) : EReal) < c.stripKernel μ (N j) ω i k)})
      atTop (𝓝 0) :=
  apertureRecord_stripKernel_close_of_inputs_core
    h_exists_measure_stripTime_gt_passageTime_add_le_of_bounds F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀
    b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG S hQ N h hh hN B ε hB hε

/-- Splitting a walk at a visit gives two free lower comparisons with telescoping centering. -/
theorem ApertureChart.reduced_free_add_le_walkCost (c : ApertureChart) (μ : PtNorm 1) (b : ℝ)
    (ω : Config 1) {x z y : Vertex 1} (γ : (latticeGraph 1).Walk x y) (hz : z ∈ γ.support) :
    c.reduced μ b x z (passageTime ω x z : ℝ) + c.reduced μ b z y (passageTime ω z y : ℝ) ≤
      c.reduced μ b x y (walkCost ω γ : ℝ) := by
  classical
  have hc : walkCost ω (γ.takeUntil z hz) + walkCost ω (γ.dropUntil z hz) = walkCost ω γ := by
    rw [← walkCost_append, γ.take_spec hz]
  have hsum : (passageTime ω x z : ℝ) + (passageTime ω z y : ℝ) ≤ walkCost ω γ := by
    exact_mod_cast hc ▸ add_le_add (passageTime_le_walkCost ω (γ.takeUntil z hz))
      (passageTime_le_walkCost ω (γ.dropUntil z hz))
  unfold ApertureChart.reduced ApertureChart.linear
  rw [← add_div]
  apply (div_le_div_iff_of_pos_right c.Q_pos).mpr
  linarith only [hsum, show
    ((y.1 : ℝ) - x.1) * slopeCost μ c.slope + b * (((vtxY y : ℝ) - vtxY x) - c.slope * ((y.1 : ℝ) -
      x.1)) =
    (((z.1 : ℝ) - x.1) * slopeCost μ c.slope + b * (((vtxY z : ℝ) - vtxY x) - c.slope * ((z.1 : ℝ)
      - x.1))) +
    (((y.1 : ℝ) - z.1) * slopeCost μ c.slope + b * (((vtxY y : ℝ) - vtxY z) - c.slope * ((y.1 : ℝ)
      - z.1))) by ring]

/-- All visits in the slab of every bounded-cost walk stay in a common transverse window. -/
theorem apertureRecord_path_window (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ))
    (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j)
    (N : ℕ → ℤ) (h : ℝ) (hh : 0 < h) (hN : Tendsto (fun j => (N j : ℝ) / S.n j) atTop (𝓝 h))
    (B T ε : ℝ) (hB : 0 < B) (hε : 0 < ε) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ j in atTop, let c := S.chart hQ j
      P {ω | ∃ i k : ℤ, |(c.coords μ (vtx 0 i)).2| ≤ B ∧
        |(c.coords μ (vtx (N j) k)).2| ≤ B ∧
        ∃ γ : (latticeGraph 1).Walk (vtx 0 i) (vtx (N j) k),
          c.reduced μ (c.secant μ) (vtx 0 i) (vtx (N j) k) (walkCost ω γ : ℝ) ≤ T ∧
          ∃ z ∈ γ.support, InStrip 0 (N j) z ∧ L < |(c.coords μ z).2|} ≤ ENNReal.ofReal ε := by
  let H := h + 1
  have hH : 0 < H := by dsimp [H]; positivity
  obtain ⟨K, R, hK, hR, htail⟩ :=
    apertureRecord_lowChordEvent_tail F hexp hatom P hP μ hμ t₀ ht₀ d₀ D₀ b₀ δ r
      hd₀ hD₀ hδ hδ₁ hr hG S hQ H hH.le
  let c := S.chart hQ
  let A := max R (Real.sqrt (K / ε))
  have hA : 1 ≤ A := hR.trans (le_max_left _ _)
  have hbudget : K / (1 + A) ^ 2 ≤ ε := by
    apply (div_le_iff₀ (by positivity)).mpr
    have hh := pow_le_pow_left₀ (Real.sqrt_nonneg (K / ε))
      ((le_max_right R _).trans (by linarith only [hA] : A ≤ 1 + A)) 2
    rw [Real.sq_sqrt (div_nonneg hK hε.le)] at hh
    simpa only [mul_comm ε] using (div_le_iff₀ hε).mp hh
  let L := 1 + |T| + 3 * B + 2 * A
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨L, hL, ?_⟩
  filter_upwards [htail, hN.eventually (gt_mem_nhds (show h < H by dsimp [H]; linarith))]
    with j hj hNj
  have hN' : (N j : ℝ) ≤ H * (c j).length :=
    ((div_lt_iff₀ (c j).length_pos).mp hNj).le
  refine ((measure_mono ?_).trans (hj A (le_max_left _ _))).trans (ENNReal.ofReal_le_ofReal hbudget)
  rintro ω ⟨i, k, hi, hk, γ, hγ, z, hz, hzN, hzL⟩
  by_contra hb
  let x := vtx 0 i
  let y := vtx (N j) k
  let X := ((c j).coords μ x).2
  let Y := ((c j).coords μ y).2
  let Z := ((c j).coords μ z).2
  obtain ⟨hz₀, hz₁⟩ := hzN
  have hzH : (z.1 : ℝ) ≤ H * (c j).length := by
    exact (show (z.1 : ℝ) ≤ (N j : ℝ) by exact_mod_cast hz₁).trans hN'
  have hl : |Z - X| - (|X| + |Z|) / 4 - A ≤
      (c j).reduced μ ((c j).secant μ) x z (passageTime ω x z : ℝ) :=
    le_of_not_gt fun h => hb ⟨x, z, le_rfl, hz₀, hzH, trivial, h⟩
  have hr : |Y - Z| - (|Z| + |Y|) / 4 - A ≤
      (c j).reduced μ ((c j).secant μ) z y (passageTime ω z y : ℝ) :=
    le_of_not_gt fun h => hb ⟨z, y, hz₀, hz₁, hN', trivial, h⟩
  have hsum := ((c j).reduced_free_add_le_walkCost μ ((c j).secant μ) ω γ hz).trans hγ
  change (c j).reduced μ ((c j).secant μ) x z (passageTime ω x z : ℝ) +
    (c j).reduced μ ((c j).secant μ) z y (passageTime ω z y : ℝ) ≤ T at hsum
  have hX : |X| ≤ B := hi
  have hY : |Y| ≤ B := hk
  have hZ : L < |Z| := hzL
  have hZX : |Z| - |X| ≤ |Z - X| := abs_sub_abs_le_abs_sub _ _
  have hZY : |Z| - |Y| ≤ |Y - Z| := (abs_sub_abs_le_abs_sub Z Y).trans_eq (abs_sub_comm _ _)
  dsimp only [L] at hZ
  have hcost : 3 * |Z| / 2 - 5 * B / 2 - 2 * A ≤ T := by
    linarith only [hl, hr, hsum, hX, hY, hZX, hZY]
  linarith only [hcost, hZ, le_abs_self T, abs_nonneg T, hB, hA]

end FPPLattice
