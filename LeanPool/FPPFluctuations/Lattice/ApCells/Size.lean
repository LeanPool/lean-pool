/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ApCells.Defs
import LeanPool.FPPFluctuations.Lattice.ApGeom.Bounds
import LeanPool.FPPFluctuations.Lattice.ApGeom.Width
import LeanPool.FPPFluctuations.Lattice.ApRecord.Admissible
import LeanPool.FPPFluctuations.Lattice.ApRecord.Passage
import LeanPool.FPPFluctuations.Lattice.ApRecord.Sizes
import LeanPool.FPPFluctuations.Lattice.Convex.Basic
import LeanPool.FPPFluctuations.Lattice.ThmD
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-!
# Asymptotic sizes along aperture records

The failed trial gives the upper bounds in aperture.tex, lines 337–351.
The symmetric second difference then controls the transverse chart width
as in lines 360–370.
-/

public section

namespace FPPLattice

open CurvatureVariance MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

private theorem apCells_third_Q_le (t₀ t n z : ℝ) (hn : 0 ≤ n) (hz : 0 ≤ z) :
    (1 / 3 : ℝ) * apertureQ t₀ n t z ≤ apertureQ t₀ n t (z / 2) := by
  have hp : (1 / 3 : ℝ) ≤ (1 / 2 : ℝ) ^ ((7 : ℝ) / 10) := by
    calc
      _ ≤ (1 / 2 : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]; norm_num
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
  rw [show z / 2 = z * (1 / 2) by ring, apertureQ, apertureQ,
    Real.mul_rpow hz (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_add]
  have ha : 0 ≤ n ^ ((1 : ℝ) / 3) * z := by positivity
  have hb : 0 ≤ n ^ ((8 : ℝ) / 15) * |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10) := by
    positivity
  calc
    _ ≤ (n ^ ((1 : ℝ) / 3) * z) * (1 / 2) +
        (n ^ ((8 : ℝ) / 15) * |t - t₀| ^ ((3 : ℝ) / 5) * z ^ ((7 : ℝ) / 10)) *
          (1 / 2 : ℝ) ^ ((7 : ℝ) / 10) := by
      rw [mul_comm (1 / 3 : ℝ) (n ^ ((1 : ℝ) / 3) * z), mul_comm (1 / 3 : ℝ) (_ * _ * _)]
      exact add_le_add (mul_le_mul_of_nonneg_left (by norm_num) ha)
        (mul_le_mul_of_nonneg_left hp hb)
    _ = _ := by ring

private theorem apCells_first_term {n x A t t₀ : ℝ} (hn : 0 ≤ n) (hx : 0 ≤ x)
    (hA : 1 ≤ A) : n ^ ((1 : ℝ) / 3) * x ≤ apertureQ t₀ n t (A * x) := by
  calc
    _ ≤ n ^ ((1 : ℝ) / 3) * (A * x) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hx hA) (Real.rpow_nonneg hn _)
    _ ≤ _ := le_add_of_nonneg_right (by positivity)

private theorem apCells_log_le {n : ℝ} (hn : 1 ≤ n) :
    Real.log (2 + n) ≤ 180 * n ^ ((1 : ℝ) / 60) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hp : 0 < 2 + n := by positivity
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hp ((1 : ℝ) / 60))
  rw [Real.log_rpow hp] at hlog
  have hpow : (2 + n) ^ ((1 : ℝ) / 60) ≤ 3 * n ^ ((1 : ℝ) / 60) := calc
    _ ≤ (3 * n) ^ ((1 : ℝ) / 60) :=
      Real.rpow_le_rpow hp.le (by linarith only [hn]) (by norm_num)
    _ = (3 : ℝ) ^ ((1 : ℝ) / 60) * n ^ ((1 : ℝ) / 60) :=
      Real.mul_rpow (by norm_num) hn₀.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hn₀.le _)
      calc
        _ ≤ (3 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = _ := Real.rpow_one 3
  linarith only [hlog, hpow]

private theorem apCells_Q_le {n x Q C : ℝ} (hn : 1 ≤ n) (hx : 0 ≤ x) (hC : 0 < C)
    (hlarge : 4 * C ≤ n ^ ((1 : ℝ) / 3))
    (hfirst : n ^ ((1 : ℝ) / 3) * x ≤ Q)
    (hconc : Q ≤ C * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x)) :
    Q ≤ (360 * C + 2 * C ^ 2) * n ^ ((2 : ℝ) / 3) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hlog : Real.sqrt n * Real.log (2 + n) ≤ 180 * n ^ ((2 : ℝ) / 3) := calc
    _ ≤ Real.sqrt n * (180 * n ^ ((1 : ℝ) / 6)) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg n)
      exact (apCells_log_le hn).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hn (by norm_num)) (by norm_num))
    _ = _ := by
      rw [Real.sqrt_eq_rpow, mul_left_comm, ← Real.rpow_add hn₀]
      norm_num
  have hex : C * x ≤ Q / 4 := by
    have h := (mul_le_mul_of_nonneg_right hlarge hx).trans hfirst
    linarith only [h]
  let B := n ^ ((1 : ℝ) / 3)
  have hB : 0 ≤ B := Real.rpow_nonneg hn₀.le _
  have hB2 : B ^ 2 = n ^ ((2 : ℝ) / 3) := by
    dsimp [B]
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hB3 : B ^ 3 = n := by
    dsimp [B]
    rw [← Real.rpow_mul_natCast hn₀.le]
    norm_num
  have hroot : Real.sqrt (n * x) = B * Real.sqrt (B * x) := calc
    _ = Real.sqrt (B ^ 2 * (B * x)) := by rw [← mul_assoc, ← pow_succ, hB3]
    _ = _ := by rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB]
  have hroot' := Real.sq_sqrt (mul_nonneg hB hx)
  have hbound : C * Real.sqrt (n * x) ≤ Q / 4 + C ^ 2 * n ^ ((2 : ℝ) / 3) := by
    rw [hroot, ← hB2]
    nlinarith only [hroot', hfirst, sq_nonneg (Real.sqrt (B * x) / 2 - C * B)]
  linarith only [hconc, mul_le_mul_of_nonneg_left hlog hC.le, hex, hbound]

private theorem apCells_slope_le {n x Q D C : ℝ} (hn : 1 ≤ n) (hx : 1 ≤ x) (hxn : x ≤ n)
    (hD : 0 ≤ D) (hC : 0 < C)
    (hterm : n ^ ((8 : ℝ) / 15) * D ^ ((3 : ℝ) / 5) * x ^ ((7 : ℝ) / 10) ≤ Q)
    (hconc : Q ≤ C * (Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x)) :
    D ≤ (182 * C) ^ ((5 : ℝ) / 3) * n ^ (-((1 : ℝ) / 36)) := by
  have hn₀ := zero_lt_one.trans_le hn
  have hx₀ := zero_lt_one.trans_le hx
  have hroot : Real.sqrt x ≤ x ^ ((7 : ℝ) / 10) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hxroot : x ≤ Real.sqrt (n * x) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [mul_le_mul_of_nonneg_right hxn hx₀.le])
  have hroot' : Real.sqrt (n * x) ≤ Real.sqrt n * x ^ ((7 : ℝ) / 10) := by
    rw [Real.sqrt_mul hn₀.le]
    exact mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg n)
  have hpow : 1 ≤ n ^ ((1 : ℝ) / 60) := Real.one_le_rpow hn (by norm_num)
  have hxpow : 1 ≤ x ^ ((7 : ℝ) / 10) := Real.one_le_rpow hx (by norm_num)
  have hlog : Real.log (2 + n) ≤ 180 * n ^ ((1 : ℝ) / 60) * x ^ ((7 : ℝ) / 10) :=
    (apCells_log_le hn).trans (le_mul_of_one_le_right (by positivity) hxpow)
  have hroot'' : Real.sqrt (n * x) ≤ Real.sqrt n * (n ^ ((1 : ℝ) / 60) * x ^ ((7 : ℝ) / 10)) :=
    hroot'.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      (Real.rpow_nonneg hx₀.le _) hpow) (Real.sqrt_nonneg n))
  have hall : Q ≤ (182 * C) * (Real.sqrt n * n ^ ((1 : ℝ) / 60)) * x ^ ((7 : ℝ) / 10) := by
    have hl := mul_le_mul_of_nonneg_left hlog (Real.sqrt_nonneg n)
    have hsum : Real.sqrt n * Real.log (2 + n) + Real.sqrt (n * x) + x ≤
        182 * (Real.sqrt n * n ^ ((1 : ℝ) / 60)) * x ^ ((7 : ℝ) / 10) := by
      linarith only [hl, hroot'', hxroot]
    linarith only [hconc, mul_le_mul_of_nonneg_left hsum hC.le]
  have hbase := le_of_mul_le_mul_right (hterm.trans hall)
    (Real.rpow_pos_of_pos hx₀ ((7 : ℝ) / 10))
  have hpower : D ^ ((3 : ℝ) / 5) ≤ (182 * C) * n ^ (-((1 : ℝ) / 60)) := by
    rw [mul_comm (n ^ ((8 : ℝ) / 15))] at hbase
    have h := (le_div_iff₀ (Real.rpow_pos_of_pos hn₀ ((8 : ℝ) / 15))).2 hbase
    rwa [mul_div_assoc, Real.sqrt_eq_rpow, ← Real.rpow_add hn₀, ← Real.rpow_sub hn₀,
      show (1 / 2 : ℝ) + 1 / 60 - 8 / 15 = -(1 / 60) by norm_num] at h
  have h := Real.rpow_le_rpow (Real.rpow_nonneg hD _) hpower (by norm_num : (0 : ℝ) ≤ 5 / 3)
  rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hn₀.le _), ← Real.rpow_mul hD,
    ← Real.rpow_mul hn₀.le, show (3 / 5 : ℝ) * (5 / 3) = 1 by norm_num, Real.rpow_one,
    show (-(1 / 60) : ℝ) * (5 / 3) = -(1 / 36) by norm_num] at h
  exact h

private theorem apCells_width_le {μ : PtNorm 1} {c : ApertureChart} {t₀ k r M : ℝ}
    (hM : 5 ≤ M) (hMk : 1 ≤ k * M ^ 2)
    (hcurv : ∀ t u : ℝ, 5 * |t - t₀| ≤ u → u ≤ r → k * u ^ 2 ≤ secondDiff μ t u)
    (hr : M * max (Real.sqrt (c.Q / c.length)) |c.slope - t₀| ≤ r) :
    c.widthSlope μ ≤ M * max (Real.sqrt (c.Q / c.length)) |c.slope - t₀| := by
  let V := max (Real.sqrt (c.Q / c.length)) |c.slope - t₀|
  have hV : 0 ≤ V := (abs_nonneg _).trans (le_max_right _ _)
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have hD : 5 * |c.slope - t₀| ≤ M * V :=
    mul_le_mul hM (le_max_right _ _) (abs_nonneg _) hM₀
  have hq := div_pos c.Q_pos c.length_pos
  have hsq : c.Q / c.length ≤ V ^ 2 := by
    rw [← Real.sq_sqrt hq.le]
    exact (sq_le_sq₀ (Real.sqrt_nonneg _) hV).2 (le_max_left _ _)
  have hq' : c.Q / c.length ≤ secondDiff μ c.slope (M * V) := calc
    _ ≤ V ^ 2 := hsq
    _ ≤ k * (M * V) ^ 2 := by
      rw [mul_pow, ← mul_assoc]
      exact le_mul_of_one_le_left (sq_nonneg V) hMk
    _ ≤ _ := hcurv _ _ hD hr
  have hu : 0 < M * V := mul_pos (by linarith only [hM])
    ((Real.sqrt_pos.2 hq).trans_le (le_max_left _ _))
  exact (symWidth_mono μ c.slope hq hq').trans_eq
    (symWidth_unique μ c.slope (hq.trans_le hq') hu rfl).symm

private theorem apCells_mul_max_width (c : ApertureChart) (t₀ : ℝ) :
    c.length * max (Real.sqrt (c.Q / c.length)) |c.slope - t₀| =
      max (Real.sqrt (c.length * c.Q)) (c.length * |c.slope - t₀|) := by
  rw [mul_max_of_nonneg _ _ c.length_pos.le]
  congr 1
  calc
    _ = Real.sqrt (c.length ^ 2) * Real.sqrt (c.Q / c.length) := by
      rw [Real.sqrt_sq c.length_pos.le]
    _ = _ := by
      rw [← Real.sqrt_mul (sq_nonneg c.length)]
      congr 1
      field_simp

private theorem apCells_Q_le_width (μ : PtNorm 1) (c : ApertureChart) :
    c.Q ≤ μ.val (pt2 0 1) * c.width μ := by
  obtain ⟨hu, heq⟩ := symWidth_spec μ c.slope (div_pos c.Q_pos c.length_pos)
  change 0 < c.widthSlope μ at hu
  change secondDiff μ c.slope (c.widthSlope μ) = c.Q / c.length at heq
  have h := secondDiff_le_mul_abs μ c.slope (c.widthSlope μ)
  rw [heq, abs_of_pos hu, div_le_iff₀ c.length_pos] at h
  simpa only [ApertureChart.width, mul_left_comm, mul_comm (c.widthSlope μ) c.length, mul_assoc]
    using h

private theorem apCells_squeeze_rpow {n f : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {K p : ℝ} (hp : 0 < p) (h₀ : ∀ᶠ j in atTop, 0 ≤ f j)
    (hle : ∀ᶠ j in atTop, f j ≤ K * n j ^ (-p)) : Tendsto f atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop hp).comp hn).const_mul K
  exact squeeze_zero' h₀ hle (by simpa only [mul_zero, Function.comp_apply] using h)

/-- The conclusion of `apertureRecord_sizes_of_bounds`. -/
private abbrev ApertureRecordSizesOfBoundsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) (t₀ : ℝ) (b₀ δ : ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j),
      let c := S.chart hQ
      Tendsto (fun j => S.x j / S.n j) atTop (𝓝 0) ∧
      Tendsto (fun j => (c j).Q / (c j).length) atTop (𝓝 0) ∧
      Tendsto (fun j => (c j).slope) atTop (𝓝 t₀) ∧
      Tendsto (fun j => (c j).Q) atTop atTop ∧
      Tendsto (fun j => (c j).width μ) atTop atTop ∧
      Tendsto (fun j => (c j).widthSlope μ) atTop (𝓝 0) ∧
      Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop,
        let W := max (Real.sqrt ((c j).length * (c j).Q)) ((c j).length * |(c j).slope - t₀|)
        (c j).width μ ≤ C * W ∧
        |(c j).secant μ - b₀| + (c j).Q / (c j).width μ ≤
          C * (|(c j).slope - t₀| + (c j).widthSlope μ) ^ δ) ∧
      (BddAbove (Set.range S.x) → ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ j in atTop,
        |(c j).slope - t₀| + (c j).widthSlope μ ≤ (c j).length ^ (-σ))

/-- The proof of `apertureRecord_sizes_of_bounds`, stated with names for its long hypotheses and
its conclusion. -/
private theorem apertureRecord_sizes_of_bounds_core (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
    [IsProbabilityMeasure P] (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (t₀ : ℝ) (_ht₀ : |t₀| ≤ 1) (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ)
    (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ApertureRecordSizesOfBoundsConclusion P μ t₀ b₀ δ := by
  unfold ApertureRecordSizesOfBoundsConclusion
  have hW := (⟨hexp, hzero⟩ : AssumptionW 1 F)
  obtain ⟨A₀, _, htrial⟩ := exists_apertureA_le F hW
  obtain ⟨K, hK, hmeasure⟩ := exists_measure_le_of_lt F hW (1 / 3) (by norm_num)
  obtain ⟨k, r₁, hk, hr₁, hcurv⟩ :=
    exists_mul_sq_le_secondDiff_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  obtain ⟨L, r₂, hL, hr₂, hsec⟩ :=
    exists_abs_symmSecant_sub_add_le_of_bounds μ t₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁ hr hG
  let M := max 5 (Real.sqrt (1 / k))
  have hM : 5 ≤ M := le_max_left _ _
  have hM₀ : 0 ≤ M := by linarith only [hM]
  have hMk : 1 ≤ k * M ^ 2 := by
    have h := (sq_le_sq₀ (Real.sqrt_nonneg _) hM₀).2 (le_max_right 5 (Real.sqrt (1 / k)))
    rw [Real.sq_sqrt (by positivity)] at h
    linarith only [(div_le_iff₀ hk).1 h]
  let C := max M L
  have hC : 0 < C := hL.trans_le (le_max_right _ _)
  refine ⟨C, hC, fun S hQ => ?_⟩
  let c := S.chart hQ
  let n (j : ℕ) := (c j).length
  let q (j : ℕ) := (c j).Q / n j
  let D (j : ℕ) := |(c j).slope - t₀|
  let V (j : ℕ) := max (Real.sqrt (q j)) (D j)
  have hn : Tendsto n atTop atTop :=
    tendsto_natCast_atTop_atTop.comp S.strictMono.tendsto_atTop
  have hn₁ (j : ℕ) : 1 ≤ n j := by
    change 1 ≤ (S.n j : ℝ)
    exact_mod_cast S.one_le j
  have hn₀ (j : ℕ) : 0 < n j := (c j).length_pos
  have hx (j : ℕ) : 0 < S.x j := zero_lt_one.trans_le (S.one_le_x j)
  have hA (j : ℕ) : 1 ≤ apertureA P μ t₀ (S.n j) :=
    (isApertureAdmissible_apertureA P μ t₀ (S.n j) (S.one_le j)
      ⟨_, htrial P hP μ hμ t₀ (S.n j) (S.one_le j)⟩).1
  have hz (j : ℕ) : 0 < S.z j := mul_pos (zero_lt_one.trans_le (hA j)) (hx j)
  have hfirst (j : ℕ) : n j ^ ((1 : ℝ) / 3) * S.x j ≤ S.Q j :=
    apCells_first_term (hn₀ j).le (hx j).le (hA j)
  have hxQ (j : ℕ) : S.x j ≤ S.Q j :=
    (le_mul_of_one_le_left (hx j).le (Real.one_le_rpow (hn₁ j) (by norm_num))).trans (hfirst j)
  have hconc (j : ℕ) : S.Q j ≤
      K * (Real.sqrt (n j) * Real.log (2 + n j) + Real.sqrt (n j * S.x j) + S.x j) := by
    apply le_of_not_gt
    intro hlarge
    have htail := hmeasure P hP μ hμ (S.n j) (S.one_le j) (S.y j) (S.abs_y_le j)
      (S.x j) (S.Q j) (S.one_le_x j) hlarge
    have hthird := apCells_third_Q_le t₀ (c j).slope (n j) (S.z j) (hn₀ j).le (hz j).le
    rw [show S.z j / 2 = apertureA P μ t₀ (S.n j) / 2 * S.x j by
      unfold ApertureRecordSeq.z; ring] at hthird
    exact (S.fail j).not_ge ((measure_mono (fun _ hω => hthird.trans_lt hω)).trans htail)
  let Kq := 360 * K + 2 * K ^ 2
  have hKq : 0 < Kq := by dsimp [Kq]; positivity
  have hqpoly : ∀ᶠ j in atTop, q j ≤ Kq * n j ^ (-((1 : ℝ) / 3)) := by
    have hbig : ∀ᶠ j in atTop, 4 * K ≤ n j ^ ((1 : ℝ) / 3) :=
      Tendsto.eventually_ge_atTop ((tendsto_rpow_atTop (by norm_num)).comp hn) _
    filter_upwards [hbig] with j hj
    have h := apCells_Q_le (hn₁ j) (hx j).le hK hj (hfirst j) (hconc j)
    change S.Q j / n j ≤ _
    have h' := div_le_div_of_nonneg_right h (hn₀ j).le
    rwa [mul_div_assoc, ← Real.rpow_sub_one (hn₀ j).ne',
      show (2 / 3 : ℝ) - 1 = -(1 / 3) by norm_num] at h'
  have hq₀ (j : ℕ) : 0 < q j := div_pos (hQ j) (hn₀ j)
  have hqlim := apCells_squeeze_rpow hn (by norm_num : (0 : ℝ) < 1 / 3)
    (Eventually.of_forall fun j => (hq₀ j).le) hqpoly
  have hxlim : Tendsto (fun j => S.x j / S.n j) atTop (𝓝 0) :=
    squeeze_zero (fun j => div_nonneg (hx j).le (hn₀ j).le)
      (fun j => div_le_div_of_nonneg_right (hxQ j) (hn₀ j).le) hqlim
  have hxn : ∀ᶠ j in atTop, S.x j ≤ n j := by
    filter_upwards [hxlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with j hj
    exact (div_le_one (hn₀ j)).1 hj.le
  let KD := (182 * K) ^ ((5 : ℝ) / 3)
  have hKD : 0 < KD := by dsimp [KD]; positivity
  have hDpoly : ∀ᶠ j in atTop, D j ≤ KD * n j ^ (-((1 : ℝ) / 36)) := by
    filter_upwards [hxn] with j hj
    apply apCells_slope_le (hn₁ j) (S.one_le_x j) hj (abs_nonneg _) hK _ (hconc j)
    have hzge : S.x j ≤ S.z j := le_mul_of_one_le_left (hx j).le (hA j)
    calc
      _ ≤ n j ^ ((8 : ℝ) / 15) * D j ^ ((3 : ℝ) / 5) * (S.z j) ^ ((7 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx j).le hzge (by norm_num))
          (mul_nonneg (Real.rpow_nonneg (hn₀ j).le _) (Real.rpow_nonneg (abs_nonneg _) _))
      _ ≤ S.Q j := le_add_of_nonneg_left (mul_nonneg (Real.rpow_nonneg (hn₀ j).le _) (hz j).le)
  have hDlim := apCells_squeeze_rpow hn (by norm_num : (0 : ℝ) < 1 / 36)
    (Eventually.of_forall fun j => abs_nonneg ((c j).slope - t₀)) hDpoly
  have htlim : Tendsto (fun j => (c j).slope) atTop (𝓝 t₀) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [Real.dist_eq] using hDlim)
  let KV := max (Real.sqrt Kq) KD
  have hKV : 0 < KV := hKD.trans_le (le_max_right _ _)
  have hVpoly : ∀ᶠ j in atTop, V j ≤ KV * n j ^ (-((1 : ℝ) / 36)) := by
    filter_upwards [hqpoly, hDpoly] with j hqj hDj
    apply max_le
    · calc
        _ ≤ Real.sqrt (Kq * n j ^ (-((1 : ℝ) / 3))) := Real.sqrt_le_sqrt hqj
        _ = Real.sqrt Kq * n j ^ (-((1 : ℝ) / 6)) := by
          rw [Real.sqrt_mul hKq.le]
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (hn₀ j).le]
          norm_num
        _ ≤ _ := mul_le_mul (le_max_left _ _)
          (Real.rpow_le_rpow_of_exponent_le (hn₁ j) (by norm_num))
          (Real.rpow_nonneg (hn₀ j).le _) hKV.le
    · exact hDj.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg (hn₀ j).le
      _))
  have hVlim := apCells_squeeze_rpow hn (by norm_num : (0 : ℝ) < 1 / 36)
    (Eventually.of_forall fun j => (Real.sqrt_nonneg (q j)).trans (le_max_left _ _)) hVpoly
  have hu₀ (j : ℕ) : 0 < (c j).widthSlope μ := (symWidth_spec μ _ (hq₀ j)).1
  have heq (j : ℕ) : secondDiff μ (c j).slope ((c j).widthSlope μ) = q j :=
    (symWidth_spec μ _ (hq₀ j)).2
  have huV : ∀ᶠ j in atTop, (c j).widthSlope μ ≤ M * V j := by
    have hlim : Tendsto (fun j => M * V j) atTop (𝓝 0) :=
      by simpa only [mul_zero] using hVlim.const_mul M
    filter_upwards [hlim.eventually (gt_mem_nhds hr₁)] with j hj
    exact apCells_width_le hM hMk hcurv hj.le
  have hulim : Tendsto (fun j => (c j).widthSlope μ) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun j => (hu₀ j).le) huV
    simpa only [mul_zero] using hVlim.const_mul M
  have hwW : ∀ᶠ j in atTop, (c j).width μ ≤
      C * max (Real.sqrt (n j * (c j).Q)) (n j * D j) := by
    filter_upwards [huV] with j hj
    calc
      _ ≤ n j * (M * V j) := mul_le_mul_of_nonneg_left hj (hn₀ j).le
      _ ≤ C * (n j * V j) := by
        rw [mul_left_comm]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by
          apply mul_nonneg (hn₀ j).le
          exact (abs_nonneg _).trans (le_max_right _ _))
      _ = _ := by rw [show n j * V j = _ from apCells_mul_max_width (c j) t₀]
  have hzlim : Tendsto S.z atTop atTop :=
    tendsto_atTop_mono (fun j => le_mul_of_one_le_right
      (zero_lt_one.trans_le (hA j)).le (S.one_le_x j)) S.tendsto
  have hQlim : Tendsto (fun j => (c j).Q) atTop atTop := by
    apply tendsto_atTop_mono _ hzlim
    intro j
    calc
      _ ≤ n j ^ ((1 : ℝ) / 3) * S.z j :=
        le_mul_of_one_le_left (hz j).le (Real.one_le_rpow (hn₁ j) (by norm_num))
      _ ≤ (c j).Q := le_add_of_nonneg_right
        (mul_nonneg (mul_nonneg (Real.rpow_nonneg (hn₀ j).le _) (Real.rpow_nonneg (abs_nonneg _) _))
          (Real.rpow_nonneg (hz j).le _))
  have hVertical : 0 < μ.val (pt2 0 1) := by
    refine lt_of_le_of_ne (apply_nonneg _ _) (Ne.symm ?_)
    intro h
    have hz' := congrArg (fun p : Pt 1 => p.snd (0 : Fin 1)) (μ.property _ h)
    change (1 : ℝ) = 0 at hz'
    exact one_ne_zero hz'
  have hwlim : Tendsto (fun j => (c j).width μ) atTop atTop := by
    apply tendsto_atTop_mono _ (hQlim.const_mul_atTop (inv_pos.mpr hVertical))
    intro j
    rw [← div_eq_inv_mul]
    exact (div_le_iff₀ hVertical).2 (by simpa only [mul_comm] using apCells_Q_le_width μ (c j))
  have hwQlim : Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0) := by
    apply apCells_squeeze_rpow hzlim (K := C) (by norm_num : (0 : ℝ) < 3 / 2)
      (Eventually.of_forall fun j => div_nonneg ((c j).width_pos μ).le (sq_nonneg _))
    filter_upwards [hwW] with j hj
    have ⟨hsize, _⟩ := apertureQ_size t₀ (hn₀ j) (hz j) (c j).slope
    change max (Real.sqrt (n j * (c j).Q)) (n j * D j) ≤
      (c j).Q ^ 2 / S.z j ^ ((3 : ℝ) / 2) at hsize
    apply (div_le_iff₀ (sq_pos_of_pos (hQ j))).2
    calc
      _ ≤ C * max (Real.sqrt (n j * (c j).Q)) (n j * D j) := hj
      _ ≤ C * ((c j).Q ^ 2 / S.z j ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left hsize hC.le
      _ = _ := by
        change C * (S.Q j ^ 2 / S.z j ^ ((3 : ℝ) / 2)) =
          C * S.z j ^ (-((3 : ℝ) / 2)) * S.Q j ^ 2
        rw [Real.rpow_neg (hz j).le, div_eq_mul_inv]
        ring
  have hsec' : ∀ᶠ j in atTop,
      |(c j).secant μ - b₀| + (c j).Q / (c j).width μ ≤
        C * (D j + (c j).widthSlope μ) ^ δ := by
    filter_upwards [hDlim.eventually (gt_mem_nhds hr₂), hulim.eventually (gt_mem_nhds hr₂)]
      with j hDj huj
    have h := hsec (c j).slope ((c j).widthSlope μ) hDj.le (hu₀ j) huj.le
    rw [heq j] at h
    change |(c j).secant μ - b₀| + q j / (c j).widthSlope μ ≤ _ at h
    rw [show q j / (c j).widthSlope μ = (c j).Q / (c j).width μ from div_div _ _ _] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Real.rpow_nonneg (add_nonneg (abs_nonneg _) (hu₀ j).le) _))
  refine ⟨hxlim, hqlim, htlim, hQlim, hwlim, hulim, hwQlim, hwW.and hsec', fun _ => ?_⟩
  refine ⟨1 / 72, by norm_num, ?_⟩
  have hbig : ∀ᶠ j in atTop, KD + M * KV ≤ n j ^ ((1 : ℝ) / 72) :=
    Tendsto.eventually_ge_atTop ((tendsto_rpow_atTop (by norm_num)).comp hn) _
  filter_upwards [hDpoly, huV, hVpoly, hbig] with j hDj huj hVj hj
  change D j + (c j).widthSlope μ ≤ n j ^ (-(1 / 72 : ℝ))
  calc
    _ ≤ (KD + M * KV) * n j ^ (-((1 : ℝ) / 36)) := by
      have huj' := huj.trans (mul_le_mul_of_nonneg_left hVj hM₀)
      linarith only [hDj, huj']
    _ ≤ n j ^ ((1 : ℝ) / 72) * n j ^ (-((1 : ℝ) / 36)) :=
      mul_le_mul_of_nonneg_right hj (Real.rpow_nonneg (hn₀ j).le _)
    _ = _ := by rw [← Real.rpow_add (hn₀ j)]; norm_num

/-- Record asymptotics and the estimates needed to use polynomially many strip comparisons. -/
theorem apertureRecord_sizes_of_bounds (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (t₀ : ℝ) (_ht₀ : |t₀| ≤ 1)
    (d₀ D₀ b₀ δ r : ℝ) (hd₀ : 0 < d₀) (hD₀ : 0 < D₀) (hδ : 1 / 2 < δ) (hδ₁ : δ ≤ 1) (hr : 0 < r)
    (hG : ∀ v : ℝ, |v| ≤ r →
      d₀ * v ^ 2 ≤ slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ∧
        slopeCost μ (t₀ + v) - slopeCost μ t₀ - b₀ * v ≤ D₀ * |v| ^ (1 + δ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : ApertureRecordSeq P μ t₀) (hQ : ∀ j, 0 < S.Q j),
      let c := S.chart hQ
      Tendsto (fun j => S.x j / S.n j) atTop (𝓝 0) ∧
      Tendsto (fun j => (c j).Q / (c j).length) atTop (𝓝 0) ∧
      Tendsto (fun j => (c j).slope) atTop (𝓝 t₀) ∧
      Tendsto (fun j => (c j).Q) atTop atTop ∧
      Tendsto (fun j => (c j).width μ) atTop atTop ∧
      Tendsto (fun j => (c j).widthSlope μ) atTop (𝓝 0) ∧
      Tendsto (fun j => (c j).width μ / (c j).Q ^ 2) atTop (𝓝 0) ∧
      (∀ᶠ j in atTop,
        let W := max (Real.sqrt ((c j).length * (c j).Q)) ((c j).length * |(c j).slope - t₀|)
        (c j).width μ ≤ C * W ∧
        |(c j).secant μ - b₀| + (c j).Q / (c j).width μ ≤
          C * (|(c j).slope - t₀| + (c j).widthSlope μ) ^ δ) ∧
      (BddAbove (Set.range S.x) → ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ j in atTop,
        |(c j).slope - t₀| + (c j).widthSlope μ ≤ (c j).length ^ (-σ)) :=
  apertureRecord_sizes_of_bounds_core F hexp hzero P hP μ hμ t₀ _ht₀ d₀ D₀ b₀ δ r hd₀ hD₀ hδ hδ₁
    hr hG

end FPPLattice
