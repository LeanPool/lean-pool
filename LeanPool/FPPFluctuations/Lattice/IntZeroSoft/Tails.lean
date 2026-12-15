/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.IntZeroSoft.Grid
public import LeanPool.FPPFluctuations.Lattice.ScScale.Defs
import LeanPool.FPPFluctuations.Lattice.ScScale.Envelope
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A summable entrance-cell bound supplies uniform coercivity for both soft objectives. -/

public section

open CurvatureVariance CurvatureVariance.Infra.FPP Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace FPPLattice

private theorem int_zero_soft_summable_exp (b θ : ℝ) (hb : 0 < b) (hθ : 0 < θ) :
    Summable fun i : ℤ => Real.exp (-(b * |(i : ℝ)| ^ θ)) := by
  have ha : Tendsto (fun i : ℤ => |(i : ℝ)|) cofinite atTop := by
    simpa only [Function.comp_def, Real.norm_eq_abs] using
      tendsto_norm_comp_cofinite_atTop_of_isClosedEmbedding Int.isClosedEmbedding_coe_real
  have hpow := (tendsto_rpow_atTop hθ).comp ha
  have h := ((isLittleO_exp_neg_mul_rpow_atTop hb ((-2 : ℝ) / θ)).comp_tendsto
    hpow).bound one_pos
  refine (Real.summable_abs_int_rpow (show (1 : ℝ) < 2 by norm_num)).of_norm_bounded_eventually ?_
  filter_upwards [h] with i hi
  change ‖Real.exp (-b * |(i : ℝ)| ^ θ)‖ ≤ 1 * ‖(|(i : ℝ)| ^ θ) ^ (-2 / θ)‖ at hi
  have hs : θ * (-2 / θ) = (-2 : ℝ) := by field_simp [hθ.ne']
  rw [← Real.rpow_mul (abs_nonneg _), hs, one_mul,
    Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), neg_mul] at hi
  exact hi

private theorem int_zero_soft_cell_budget (A b θ : ℝ) (hA : 0 < A) (hb : 0 < b) (hθ : 0 < θ)
    (η : ℝ≥0∞) (hη : 0 < η) :
    ∃ B : ℝ, 1 ≤ B ∧
      (∑' i : ℤ, ENNReal.ofReal (A * Real.exp (-(b * (B + |(i : ℝ)|) ^ θ)))) ≤ η := by
  let f (i : ℤ) := Real.exp (-((b / 2) * |(i : ℝ)| ^ θ))
  have hf : Summable f := int_zero_soft_summable_exp (b / 2) θ (by positivity) hθ
  have hlim : Tendsto (fun B : ℝ =>
      ENNReal.ofReal (A * Real.exp (-((b / 2) * B ^ θ)) * ∑' i, f i)) atTop (𝓝 0) := by
    have hh := ((tendsto_rpow_atTop hθ).const_mul_atTop (half_pos hb))
    have hh' := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hh)
    simpa only [Function.comp_def, mul_zero, zero_mul, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto ((A * 0) * ∑' i, f i)).comp
        ((hh'.const_mul A).mul_const (∑' i, f i))
  obtain ⟨B, hB⟩ := ((eventually_ge_atTop (1 : ℝ)).and ((tendsto_order.1 hlim).2 η hη)).exists
  refine ⟨B, hB.1, le_trans ?_ hB.2.le⟩
  let a := A * Real.exp (-((b / 2) * B ^ θ))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  calc
    _ ≤ ∑' i, ENNReal.ofReal (a * f i) := by
      apply tsum_le_tsum
      intro i
      have hB₀ := zero_le_one.trans hB.1
      have h₁ := Real.rpow_le_rpow hB₀ (le_add_of_nonneg_right (abs_nonneg (i : ℝ))) hθ.le
      have h₂ := Real.rpow_le_rpow (abs_nonneg (i : ℝ)) (le_add_of_nonneg_left hB₀) hθ.le
      have h₃ : (b / 2) * B ^ θ + (b / 2) * |(i : ℝ)| ^ θ ≤ b * (B + |(i : ℝ)|) ^ θ := by
        nlinarith only [mul_le_mul_of_nonneg_left h₁ hb.le, mul_le_mul_of_nonneg_left h₂ hb.le]
      apply ENNReal.ofReal_le_ofReal
      dsimp only [a, f]
      rw [mul_assoc, ← Real.exp_add, ← neg_add]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h₃)) hA.le
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => mul_nonneg ha (Real.exp_nonneg _)) (hf.mul_left
        a),
        tsum_mul_left]

private theorem int_zero_soft_abs_le_infDist_add {S : Set ℝ} (hS : IsCompact S)
    {s : ℝ} (hs : s ∈ S) (x : ℝ) :
    |x| ≤ Metric.infDist x S + (Metric.diam S + |s|) := by
  have hd := Metric.dist_le_infDist_add_diam (x := x) hS.isBounded hs
  rw [Real.dist_eq] at hd
  have ht := abs_add_le (x - s) s
  rw [sub_add_cancel] at ht
  linarith only [hd, ht]

theorem int_zero_soft_coercive_of_lower (E : intEpiSpace) (I Y : Set ℝ)
    (hI : IsCompact I) (hY : IsCompact Y) {i y : ℝ} (hi : i ∈ I) (hy : y ∈ Y)
    (γ M B : ℝ) (hγ : |γ| ≤ 1) (hM : 10 ≤ M) (hB₀ : 1 ≤ B)
    (hE : ∀ p : ℝ × ℝ × ℝ, intEpiReach E p.1 p.2.1 p.2.2 → -B - 1 - |p.1| ≤ p.2.2) :
    intZeroSoftCoercive E (intZeroSoftCost I Y γ M)
      (2 * (B + 1) + M * (Metric.diam I + |i| + (Metric.diam Y + |y|))) := by
  intro p hp
  have hz := hE p hp
  have hA := int_zero_soft_abs_le_infDist_add hI hi p.1
  have hB := int_zero_soft_abs_le_infDist_add hY hy p.2.1
  have ht : γ * (p.2.1 - p.1) ≤ |p.1| + |p.2.1| := calc
    _ ≤ |γ * (p.2.1 - p.1)| := le_abs_self _
    _ ≤ _ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hγ).trans ((abs_sub _ _).trans_eq (add_comm _ _))
  have hpen := mul_le_mul_of_nonneg_left (add_le_add hA hB) (by linarith only [hM] : 0 ≤ M)
  have hmult := mul_le_mul_of_nonneg_right hM (add_nonneg (abs_nonneg p.1) (abs_nonneg p.2.1))
  have ha : |p.2.2| ≤ p.2.2 + 2 * (B + 1) + 2 * |p.1| := by
    rw [abs_le]
    constructor <;> linarith only [hz, hB₀, abs_nonneg p.1]
  dsimp only [intZeroSoftSize, intZeroSoftCost]
  linarith only [hpen, hmult, ht, ha, abs_nonneg p.1, abs_nonneg p.2.1]

/-- A cell bound on free times yields, with arbitrarily small probability loss,
a uniform lower bound on finite natural-epigraph heights. -/
theorem int_zero_soft_height_tail (P : Measure (Config 1)) (μ : PtNorm 1)
    (n : ℕ → ℕ) (t : ℕ → ℝ) (hq : ∀ j, 0 < scaleR μ (n j) (t j))
    (c A b θ : ℝ) (hc : 0 < c) (hA : 0 < A) (hb : 0 < b) (hθ : 0 < θ)
    (hcell : ∀ᶠ j in atTop, ∀ i : ℤ, ∀ v : ℝ, 1 ≤ v →
      let q := scaleR μ (n j) (t j)
      let w := q ^ 2
      let p := symmSecant μ (t j) (w / n j)
      P {ω | ∃ u k : ℤ, intSpace (t j) w (sq_pos_of_pos (hq j)) 0 u ∈ Icc (i : ℝ) (i + 1) ∧
        intFreeCost μ (t j) p q (hq j) ω (vtx 0 u) (vtx (n j) k) <
          c * |intSpace (t j) w (sq_pos_of_pos (hq j)) (n j : ℤ) k -
            intSpace (t j) w (sq_pos_of_pos (hq j)) 0 u| - v} ≤
        ENNReal.ofReal (A * Real.exp (-(b * v ^ θ)))) :
    ∀ η : ℝ≥0∞, 0 < η → ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ j in atTop,
      P {ω | ∃ p : ℝ × ℝ × ℝ,
        intEpiReach (intNaturalEpi μ (n j) (t j) (hq j) (n j) ω) p.1 p.2.1 p.2.2 ∧
        p.2.2 < -B - 1 - |p.1|} ≤ η := by
  intro η hη
  obtain ⟨B, hB, hbudget⟩ := int_zero_soft_cell_budget A b θ hA hb hθ η hη
  refine ⟨B, hB, ?_⟩
  filter_upwards [hcell] with j hj
  let q := scaleR μ (n j) (t j)
  let w := q ^ 2
  let s := symmSecant μ (t j) (w / n j)
  let hqw := sq_pos_of_pos (hq j)
  let C (i : ℤ) := {ω | ∃ u k : ℤ, intSpace (t j) w hqw 0 u ∈ Icc (i : ℝ) (i + 1) ∧
    intFreeCost μ (t j) s q (hq j) ω (vtx 0 u) (vtx (n j) k) <
      c * |intSpace (t j) w hqw (n j : ℤ) k - intSpace (t j) w hqw 0 u| - (B + |(i : ℝ)|)}
  have hsub : {ω | ∃ p : ℝ × ℝ × ℝ,
      intEpiReach (intNaturalEpi μ (n j) (t j) (hq j) (n j) ω) p.1 p.2.1 p.2.2 ∧
      p.2.2 < -B - 1 - |p.1|} ⊆ ⋃ i, C i := by
    rintro ω ⟨p, hr, hz⟩
    obtain ⟨u, k, hu, hk, hfree⟩ := int_zero_soft_natEpi_free_lower μ (n j) (t j) (hq j) ω p hr
    let i := ⌊p.1⌋
    have hl : (i : ℝ) ≤ p.1 := Int.floor_le _
    have hh : p.1 < (i : ℝ) + 1 := Int.lt_floor_add_one _
    have habs : |(i : ℝ)| ≤ |p.1| + 1 := by
      rw [abs_le]
      constructor <;> linarith only [hl, hh, le_abs_self p.1, neg_abs_le p.1]
    refine mem_iUnion.2 ⟨i, u, k, hu ▸ ⟨hl, hh.le⟩, hfree.trans_lt (hz.trans_le ?_)⟩
    linarith only [habs, mul_nonneg hc.le (abs_nonneg
      (intSpace (t j) w hqw (n j : ℤ) k - intSpace (t j) w hqw 0 u))]
  calc
    _ ≤ P (⋃ i, C i) := measure_mono hsub
    _ ≤ ∑' i, P (C i) := measure_iUnion_le _
    _ ≤ _ :=
      (tsum_le_tsum fun i => hj i _ (le_add_of_le_of_nonneg hB (abs_nonneg _))).trans hbudget

theorem int_zero_soft_perturb_small (μ : PtNorm 1) (n : ℕ → ℕ) (t : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (ht : ∀ j, |t j| ≤ 1) (hnpos : ∀ j, 0 < n j)
    (hq : ∀ j, 0 < scaleR μ (n j) (t j)) (K : ℝ) (hK : 1 ≤ K)
    (hcmp : ∀ᶠ j in atTop, envelopeB μ (1 / 10) 1 (n j) (t j) ≤ K * scaleR μ (n j) (t j))
    (ξ : ℝ) (hξ : 0 < ξ) (positive : Bool) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ j in atTop, ∀ x,
      |x| ≤ (intNomeetCutoff (⟨n j, hnpos j⟩ : ℕ+) ξ : ℝ) / scaleR μ (n j) (t j) ^ 2 →
      |(if positive then intNomeetPerturbation ⟨n j, hnpos j⟩ else
        -intNomeetPerturbation ⟨n j, hnpos j⟩) * scaleR μ (n j) (t j) * x| ≤ δ := by
  obtain ⟨a, _, ha, _, henv⟩ := envelopeB_bounds μ
    (show (0 : ℝ) < 1 / 10 by norm_num) (by norm_num)
  let k := a / K
  have hK₀ := zero_lt_one.trans_le hK
  have hk : 0 < k := div_pos ha hK₀
  intro δ hδ
  have hnat : Tendsto (fun j => (n j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  filter_upwards [hcmp, hnat.eventually_ge_atTop (max 1 (1 / (k * δ)))] with j hcomp hj x hx
  let N := (n j : ℝ)
  let q := scaleR μ (n j) (t j)
  let m : ℕ+ := ⟨n j, hnpos j⟩
  have hN : 1 ≤ N := (le_max_left _ _).trans hj
  have hN₀ : 0 < N := zero_lt_one.trans_le hN
  have hlower := (henv (t j) ((ht j).trans (by norm_num)) 1 N le_rfl hN).1
  have haK : a ≤ K * q := by
    calc
      a ≤ a * 1 ^ 2 * N ^ (1 / 10 : ℝ) := by
        simpa only [one_pow, mul_one] using
          le_mul_of_one_le_right ha.le (Real.one_le_rpow hN (by norm_num : (0 : ℝ) ≤ 1 / 10))
      _ ≤ _ := hlower.trans hcomp
  have hkq : k ≤ q := (div_le_iff₀ hK₀).2 (by simpa only [mul_comm q K] using haK)
  have hA : (intNomeetCutoff m ξ : ℝ) ≤ N := by
    change (intNomeetCutoff m ξ : ℝ) ≤ ((m : ℕ) : ℝ)
    have hm : (1 : ℝ) ≤ (m : ℕ) := by exact_mod_cast m.pos
    have hc : intNomeetCutoff m ξ ≤ (m : ℕ) :=
      Nat.floor_le_of_le (Real.rpow_le_self_of_one_le hm (by linarith only [hξ]))
    exact_mod_cast hc
  have he : |if positive then intNomeetPerturbation m else -intNomeetPerturbation m| = (N ^ 4)⁻¹ :=
  by
    have habs : |intNomeetPerturbation m| = (N ^ 4)⁻¹ :=
      abs_of_nonneg (show 0 ≤ (N ^ 4)⁻¹ from inv_nonneg.mpr (pow_nonneg hN₀.le _))
    cases positive <;> simpa only [Bool.false_eq_true, ite_false, ite_true, abs_neg] using habs
  have hq₀ : 0 < q := hq j
  have hbound : |x| ≤ N / q ^ 2 := hx.trans (div_le_div_of_nonneg_right hA (sq_nonneg _))
  have hNk : 1 ≤ N * (k * δ) := by
    have h := (le_max_right 1 (1 / (k * δ))).trans hj
    exact (div_le_iff₀ (mul_pos hk hδ)).mp h
  rw [abs_mul, abs_mul, he, abs_of_pos hq₀]
  calc
    _ ≤ (N ^ 4)⁻¹ * q * (N / q ^ 2) :=
      mul_le_mul_of_nonneg_left hbound (mul_nonneg (inv_nonneg.mpr (pow_nonneg hN₀.le _)) hq₀.le)
    _ = N / (N ^ 4 * q) := by field_simp [hN₀.ne', hq₀.ne']
    _ ≤ δ := by
      apply (div_le_iff₀ (mul_pos (pow_pos hN₀ _) hq₀)).2
      have hN2 : N ^ 2 ≤ N ^ 4 := pow_le_pow_right₀ hN (by decide)
      have hh := mul_le_mul_of_nonneg_left hNk hN₀.le
      have hh' := mul_le_mul_of_nonneg_right (mul_le_mul hN2 hkq hk.le (pow_nonneg hN₀.le _)) hδ.le
      nlinarith only [hh, hh']

end FPPLattice
