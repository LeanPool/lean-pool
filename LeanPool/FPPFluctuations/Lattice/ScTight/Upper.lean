/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Lattice.ScTight.Sequence
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import LeanPool.FPPFluctuations.Lattice.ScTight.TestWalk
import LeanPool.FPPFluctuations.Lattice.ScTrim
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.Geodesics.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Percolation.BondCriticalProb

/-! The free test bound after trimming and the two penalty rounding costs. -/

public section

namespace FPPLattice

open CurvatureVariance Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

private theorem sc_tight_eventually_trim_error (c : ℕ → ScStripFrame)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ)
    (hQ : ∀ j, q * ((c j).n : ℝ) ^ ρ ≤ (c j).Q) {C : ℝ} (hC : 0 < C) :
    ∀ᶠ j in atTop, C * Real.log (2 + (c j).n) ^ 2 / (c j).Q ≤ 1 := by
  let a := q / (C * 3 ^ ρ)
  have ha : 0 < a := by dsimp only [a]; positivity
  have hnR : Tendsto (fun j => ((c j).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hplus : Tendsto (fun j => 2 + ((c j).n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) hnR
  filter_upwards [hplus.eventually ((isLittleO_log_rpow_rpow_atTop 2 hρ).def ha)] with j hj
  change ‖Real.log (2 + ((c j).n : ℝ)) ^ (2 : ℝ)‖ ≤ a * ‖(2 + ((c j).n : ℝ)) ^ ρ‖ at hj
  rw [Real.rpow_ofNat, Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (by positivity)] at hj
  have hn₁ : (1 : ℝ) ≤ (c j).n := by exact_mod_cast (c j).hn
  have hpow : (2 + ((c j).n : ℝ)) ^ ρ ≤ 3 ^ ρ * ((c j).n : ℝ) ^ ρ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) (Nat.cast_nonneg _)]
    exact Real.rpow_le_rpow (by positivity) (by linarith) hρ.le
  have hh := hj.trans (mul_le_mul_of_nonneg_left hpow ha.le)
  have hac : C * a * 3 ^ ρ = q := by
    dsimp only [a]
    field_simp
  rw [div_le_one (c j).hQ]
  calc
    _ ≤ C * (a * (3 ^ ρ * ((c j).n : ℝ) ^ ρ)) := mul_le_mul_of_nonneg_left hh hC.le
    _ = q * ((c j).n : ℝ) ^ ρ := by rw [← mul_assoc C a, ← mul_assoc, hac]
    _ ≤ _ := hQ j

theorem sc_tight_trim_test
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hzero : F {0} < ENNReal.ofReal (bondCriticalProb 1)) (P : Measure (Config 1))
      [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c : ℕ → ScStripFrame) (N : ℕ → ℕ)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    {q ρ : ℝ} (hq : 0 < q) (hρ : 0 < ρ)
    (hQ : ∀ j, q * ((c j).n : ℝ) ^ ρ ≤ (c j).Q)
    (φ : ℕ → Fin 2 → ℝ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hpen : ∀ᶠ j in atTop, 2 ≤ N j ∧ (∀ i s, DifferentiableAt ℝ (φ j i) s) ∧
      ∀ i s, |(if i = 0 then (c j).secant μ else -(c j).secant μ) +
        (c j).Q / (c j).width μ * deriv (φ j i) s| ≤ μ.val (pt2 0 1) - κ)
    {R ε : ℝ} (hε : 0 < ε)
    (htest : ∀ᶠ j in atTop, let b := c j; let k : ℤ := ⌊b.t * N j⌋
      P {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (vtx (N j) k),
        b.reduced μ 0 (vtx (N j) k) (walkCost ω γ : ℝ) ≤ R ∧
        ∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2 ∧
          |(q.2 0 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2} ≤ ENNReal.ofReal (ε / 2)) :
    ∀ᶠ j in atTop, let b := c j; let k : ℤ := ⌊b.t * N j⌋
      P {ω | ((R + 1 + φ j 0 0 + φ j 1 (b.endHeight μ (N j) k) : ℝ) : EReal) <
        b.penalized μ 0 (N j) (φ j) ω 0} ≤ ENNReal.ofReal ε := by
  obtain ⟨C, hC, htrim⟩ :=
    sc_measure_trim_bad_le_of_atom_lt_half F hexp hzero P hP μ hμ κ hκ 2 (by decide)
  have hnR : Tendsto (fun j => ((c j).n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have hplus : Tendsto (fun j => 2 + ((c j).n : ℝ)) atTop atTop :=
    tendsto_atTop_mono (fun _ => by linarith) hnR
  have hprob := ((tendsto_inv_atTop_zero.comp hplus).eventually_lt_const (half_pos hε))
  filter_upwards [hpen, htest, hprob, sc_tight_eventually_trim_error c hn hq hρ hQ hC]
    with j hj htestj hprobj herr
  obtain ⟨hNj, hdif, hder⟩ := hj
  let b := c j
  let k : ℤ := ⌊b.t * N j⌋
  let E := {ω | ¬ ∃ γ : (latticeGraph 1).Walk 0 (vtx (N j) k),
    b.reduced μ 0 (vtx (N j) k) (walkCost ω γ : ℝ) ≤ R ∧
    ∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2 ∧
      |(q.2 0 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2}
  let G := {ω | ∃ (i k : ℤ) (γ : (latticeGraph 1).Walk (0 + vtx 0 i) (0 + vtx (N j) k)),
    (∀ q ∈ γ.support, |(q.1 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2 ∧
      |(q.2 0 : ℝ)| ≤ (2 + (b.n : ℝ)) ^ 2) ∧
    ∃ z : EuclideanSpace ℝ (Fin 2),
      ((b.reduced μ (0 + vtx 0 i) (0 + vtx (N j) k) (walkCost ω γ : ℝ) +
        φ j 0 (b.startHeight μ i - z 0) + φ j 1 (b.endHeight μ (N j) k - z 1) +
        C * Real.log (2 + b.n) ^ 2 / b.Q : ℝ) : EReal) < b.penalized μ 0 (N j) (φ j) ω z}
  have hw : (vtx 0 0 : Vertex 1) = 0 := rfl
  have htrimj : P G ≤ ENNReal.ofReal ((2 + (b.n : ℝ))⁻¹) := by
    simpa only [G, sub_zero] using htrim b 0 (N j) hNj (φ j) hdif hder
  refine (measure_mono (t := E ∪ G) ?_).trans ((measure_union_le _ _).trans
    ((add_le_add htestj (htrimj.trans (ENNReal.ofReal_le_ofReal hprobj.le))).trans ?_))
  · intro ω hω
    by_cases hE : ω ∈ E
    · exact Or.inl hE
    · obtain ⟨γ, hγ, hbox⟩ := not_not.mp hE
      change ((R + 1 + φ j 0 0 + φ j 1 (b.endHeight μ (N j) k) : ℝ) : EReal) <
        b.penalized μ 0 (N j) (φ j) ω 0 at hω
      apply Or.inr
      refine ⟨0, k, γ.copy (hw.symm.trans (zero_add _).symm) (zero_add _).symm, ?_, 0, ?_⟩
      · simpa only [SimpleGraph.Walk.support_copy] using hbox
      · have hstart : b.startHeight μ 0 = 0 := by simp [ScStripFrame.startHeight]
        refine lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ?_) hω
        simp only [CurvatureVariance.Infra.Geodesics.walkCost_copy, zero_add, hw, hstart,
          PiLp.zero_apply, sub_zero]
        linarith only [hγ, herr]
  · rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

theorem sc_tight_symm_coercive (b : ScStripFrame) (μ : PtNorm 1) {M lam : ℝ}
    (hM : 0 ≤ M) (l : Fin 2) (s : ℝ) :
    M * |s| ≤ b.penalty μ (.symm M) lam l s := by
  change _ ≤ M * Real.sqrt (lam ^ 2 + s ^ 2)
  exact mul_le_mul_of_nonneg_left (by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _))) hM

private theorem sc_tight_sqrt_le {lam s : ℝ} (hlam : 0 ≤ lam) :
    Real.sqrt (lam ^ 2 + s ^ 2) ≤ lam + |s| := by
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [sq_abs s, mul_nonneg hlam (abs_nonneg s)]⟩

theorem sc_tight_penalty_test_bound (μ : PtNorm 1) (c : ℕ → ScStripFrame) (N : ℕ → ℕ)
    (d : ℝ) (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 d))
    (hsec : ∀ j, |(c j).secant μ| ≤ μ.val (pt2 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ (mode : ScPenaltyChoice) (lam : ℝ), 0 < lam →
      (match mode with
        | .symm M => 1 ≤ M ∧ d = 0
        | .asymm δ => 0 < δ ∧ 4 * δ < d) →
      ∀ᶠ j in atTop, let b := c j; let φ := b.penalty μ mode lam
        φ 0 0 + φ 1 (b.endHeight μ (N j) ⌊b.t * N j⌋) ≤
          match mode with
          | .symm M => 2 * M * lam + M / b.width μ
          | .asymm _ => C * lam + C / b.width μ := by
  let V := μ.val (pt2 0 1)
  have hV : 0 ≤ V := apply_nonneg _ _
  let C := max 1 (4 * V / d)
  refine ⟨C, zero_lt_one.trans_le (le_max_left _ _), fun mode lam hlam hmode => ?_⟩
  have hround (j : ℕ) :
      |(c j).endHeight μ (N j) ⌊(c j).t * N j⌋| ≤ 1 / (c j).width μ := by
    rw [ScStripFrame.endHeight, abs_div, abs_of_pos ((c j).sc_tight_width_pos μ)]
    exact div_le_div_of_nonneg_right (sc_tight_round_dist _) ((c j).sc_tight_width_pos μ).le
  cases mode with
  | symm M =>
      refine .of_forall fun j => ?_
      let s := (c j).endHeight μ (N j) ⌊(c j).t * N j⌋
      change M * Real.sqrt (lam ^ 2 + 0 ^ 2) + M * Real.sqrt (lam ^ 2 + s ^ 2) ≤
        2 * M * lam + M / (c j).width μ
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hlam.le]
      have hh := mul_le_mul_of_nonneg_left
        (sc_tight_sqrt_le (s := s) hlam.le) (zero_le_one.trans hmode.1)
      have hr := mul_le_mul_of_nonneg_left (hround j) (zero_le_one.trans hmode.1)
      rw [mul_one_div] at hr
      change M * |s| ≤ M / (c j).width μ at hr
      linarith only [hh, hr]
  | asymm δ =>
      have hdpos : 0 < d := by linarith only [hmode.1, hmode.2]
      filter_upwards [hd.eventually_const_lt (half_lt_self hdpos)] with j hj
      let b := c j
      let s := b.endHeight μ (N j) ⌊b.t * N j⌋
      have hw : 0 < b.width μ := b.sc_tight_width_pos μ
      have hinv : b.width μ / b.Q ≤ 2 / d := by
        rw [← one_div_div b.Q (b.width μ), show (2 / d : ℝ) = 1 / (d / 2) by ring]
        exact div_le_div_of_nonneg_left zero_le_one (half_pos hdpos) hj.le
      have ha : b.width μ / b.Q * (2 * V) ≤ C := calc
        _ ≤ (2 / d) * (2 * V) := mul_le_mul_of_nonneg_right hinv (by positivity)
        _ = 4 * V / d := by ring
        _ ≤ C := le_max_right _ _
      have hδ : 0 ≤ δ := hmode.1.le
      have hv₀ : (V - δ) * Real.sqrt (lam ^ 2 + 0 ^ 2) ≤ V * lam := by
        rw [zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hlam.le]
        exact mul_le_mul_of_nonneg_right (sub_le_self _ hδ) hlam.le
      have hv₁ : (V - δ) * Real.sqrt (lam ^ 2 + s ^ 2) ≤ V * (lam + |s|) :=
        mul_le_mul (sub_le_self _ hδ) (sc_tight_sqrt_le hlam.le) (Real.sqrt_nonneg _) hV
      have hp : b.secant μ * s ≤ V * |s| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hsec j) (abs_nonneg _)
      have hfin : V * lam + (V * (lam + |s|) + V * |s|) ≤ 2 * V * (lam + 1 / b.width μ) := by
        dsimp only [s, b] at *
        nlinarith only [mul_le_mul_of_nonneg_left (hround j) hV]
      have hi := div_nonneg hw.le b.hQ.le
      have hOne : (1 : Fin 2) ≠ 0 := by decide
      simp only [ScStripFrame.penalty, scPenAsym, ite_true, ite_eq_right hOne, mul_zero, sub_zero,
        neg_mul, sub_neg_eq_add, one_mul]
      change b.width μ / b.Q * ((V - δ) * Real.sqrt (lam ^ 2 + 0 ^ 2)) +
        b.width μ / b.Q * ((V - δ) * Real.sqrt (lam ^ 2 + s ^ 2) + b.secant μ * s) ≤ _
      rw [← mul_add]
      calc
        _ ≤ (b.width μ / b.Q) * (V * lam + (V * (lam + |s|) + V * |s|)) :=
          mul_le_mul_of_nonneg_left (add_le_add hv₀ (add_le_add hv₁ hp)) hi
        _ ≤ (b.width μ / b.Q) * (2 * V * (lam + 1 / b.width μ)) :=
          mul_le_mul_of_nonneg_left hfin hi
        _ ≤ C * lam + C / b.width μ := by
          rw [← mul_assoc, ← mul_one_div C, ← mul_add]
          exact mul_le_mul_of_nonneg_right ha (by positivity)

end FPPLattice
