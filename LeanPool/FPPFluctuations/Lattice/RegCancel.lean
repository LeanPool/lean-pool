/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.RegCancel.Localization
public import LeanPool.FPPFluctuations.Lattice.RegHistory.Fields
import LeanPool.FPPFluctuations.Lattice.RegCancel.Restriction
import LeanPool.FPPFluctuations.Lattice.RegCancel.Budgets
import LeanPool.FPPFluctuations.Lattice.RegCancel.Transfer
import LeanPool.FPPFluctuations.Lattice.RegLow.Direct
import LeanPool.FPPFluctuations.Lattice.StripCompare
import LeanPool.FPPFluctuations.Lattice.ThmD

/-! The history test has small expected value at the chosen geodesic crossing
after the signed column sum (regularity.tex, lines 429–446). -/

public section

open MeasureTheory ProbabilityTheory Filter Set CurvatureVariance
open CurvatureVariance.Infra.FPP SimpleGraph
open scoped NNReal ENNReal Topology BigOperators

namespace FPPLattice

private theorem regCancel_measure_union_three {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E₁ E₂ E₃ : Set Ω} {A B C x : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (h₁ : P E₁ ≤ ENNReal.ofReal (A * x)) (h₂ : P E₂ ≤ ENNReal.ofReal (B * x))
    (h₃ : P E₃ ≤ ENNReal.ofReal (C * x)) :
    P (toMeasurable P (E₁ ∪ E₂ ∪ E₃)) ≤ ENNReal.ofReal ((A + B + C) * x) := by
  rw [measure_toMeasurable, add_mul, add_mul,
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃)

section Inputs
variable (h_reg_measure_low_le_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c₁ c₂ C : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < C ∧
          ∀ t : ℝ, |t| ≤ 1 → ∀ s : ℕ, 1 ≤ s → ∀ h : ℝ,
          let b := deriv (slopeCost μ) t
          let q := scaleR μ s t
          (∀ k : ℕ, 1 ≤ k → k ≤ s →
            P (regLowFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * k))) ∧
            P (regLowTerminalFailure μ t b s h (c₂ / q) (C * k * scaleR μ ((s : ℝ) / k) t)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * k)))) ∧
          (∀ v : ℝ, 1 ≤ v →
            P (regLowFailure μ t b s h (c₂ / q) (C * v * q)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * v))) ∧
            P (regLowTerminalFailure μ t b s h (c₂ / q) (C * v * q)) ≤
              ENNReal.ofReal (C * Real.exp (-(c₁ * v)))))
variable (h_passageTime_scaleR_bounds_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
        (_hP : IsIIDWeights P F) (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ n₀ : ℕ, ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, n₀ ≤ n →
          AEMeasurable (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          ENNReal.ofReal ((c * scaleR μ n t) ^ 2) ≤
              evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ∧
          evariance (fun ω => (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ)) P ≤
              ENNReal.ofReal ((C * scaleR μ n t) ^ 2) ∧
          (∀ x : ℝ, 1 ≤ x →
            P {ω | C * x ^ 2 * scaleR μ n t <
                |(passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) - n * slopeCost μ t|} ≤
              ENNReal.ofReal (Real.exp (-x))) ∧
          ENNReal.ofReal c ≤
            P {ω | (passageTime ω 0 (vtx n (round ((n : ℝ) * t))) : ℝ) <
                n * slopeCost μ t - c * scaleR μ n t})

variable (h_reg_history_test_of_atom_lt_half :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ (L : ℕ) (M a₀ ε lam γ c C : ℝ) (hL : 2 ≤ L),
          0 < a₀ ∧ 2 * a₀ + 1 < M ∧ 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
          ∃ (N : ℕ) (_hN : 6 ≤ N),
          ∀ (n : ℕ) (_hn : N ≤ n), ∀ t : ℝ, |t| ≤ 1 → ∀ i y : ℤ,
            let b := deriv (slopeCost μ) t
            let J := regHistoryIndices L n
            let H := regHistory μ t b M a₀ ε L n hL (by omega) i y
            c * Real.log n ≤ J.card ∧ StronglyMeasurable[regPast i] H ∧
            Integrable H P ∧ Integrable (fun ω => H ω ^ 2) P ∧
            Integrable (fun ω => Real.exp (-lam * H ω)) P ∧
            (∫ ω, H ω ^ 2 ∂P) ≤ C * (J.card : ℝ) ^ 2 ∧
            (∫ ω, Real.exp (-lam * H ω) ∂P) ≤ Real.exp (-γ * J.card) ∧
            (∀ᵐ ω ∂P, ∀ hgt : ℕ → ℤ, hgt 0 = y →
              H ω ≤ ∑ l ∈ J,
                (∑ j ∈ Finset.range (l + 1),
                  (regStripCost μ t b (i - (regLag L n j : ℤ)) (i - (regLag L n (j + 1) : ℤ))
                    (hgt j) (hgt (j + 1)) ω).toReal) / regLagScale μ t L n l))

variable (h_reg_measure_geodesic_direction_failure_le :
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
        (_hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
        (_hatom : F {minWeight F} < 1 / 2)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
        ∃ K : ℝ, 0 < K ∧ ∃ D : ℕ, 1 ≤ D ∧
          ∀ ε : ℝ, 0 < ε → ∀ p : ℝ, 0 < p → ∃ A : ℝ, 0 < A ∧ ∃ N : ℕ, 6 ≤ N ∧
            ∀ t : ℝ, |t| ≤ 1 → ∀ n : ℕ, N ≤ n →
            P {ω | ∃ w : (latticeGraph 1).Walk 0 (regTarget n t),
              w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
              ((∃ x ∈ w.support, K * n < ‖point x‖) ∨
                ∃ j k : ℕ, j ≤ k ∧ k ≤ w.length ∧
                  let z := point (w.getVert k) - point (w.getVert j)
                  Real.log n ^ D ≤ ‖z‖ ∧
                  ε < ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖)} ≤
              ENNReal.ofReal (A * (n : ℝ) ^ (-p)))

variable (h_int_scaleR_growth_and_isC1HolderOnCircle :
      ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F],
        (∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F) →
        F {minWeight F} < 1 / 2 →
        ∀ (P : Measure (Config 1)) [IsProbabilityMeasure P],
          IsIIDWeights P F → ∀ (μ : PtNorm 1), IsTimeConstant P μ →
          IsC1HolderOnCircle μ (1 / 2) ∧
            ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ 1 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
              c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
              scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
              c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)

include h_reg_measure_low_le_of_atom_lt_half h_passageTime_scaleR_bounds_of_atom_lt_half
  h_reg_history_test_of_atom_lt_half h_reg_measure_geodesic_direction_failure_le
  h_int_scaleR_growth_and_isC1HolderOnCircle

theorem reg_small_history_of_atom_lt_half_of_inputs (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ (L : ℕ) (M a₀ ε lam γ c C : ℝ) (hL : 2 ≤ L),
      0 < a₀ ∧ 2 * a₀ + 1 < M ∧ 0 < ε ∧ 0 < lam ∧ 0 < γ ∧ 0 < c ∧ 0 < C ∧
      ∀ η : ℝ, 0 < η → ∀ δ : ℝ, 0 < δ → ∃ (N : ℕ) (_hN : 6 ≤ N),
      ∀ (n : ℕ) (_hn : N ≤ n), ∀ t : ℝ, |t| ≤ 1 →
      ∀ (γpath : Config 1 → (latticeGraph 1).Walk 0 (regTarget n t)),
      (∀ w, MeasurableSet {ω | γpath ω = w}) →
      (∀ᵐ ω ∂P, (γpath ω).IsPath ∧ walkCost ω (γpath ω) = passageTime ω 0 (regTarget n t)) →
        let J := regHistoryIndices L n
        let H := fun i y => regHistory μ t (deriv (slopeCost μ) t) M a₀ ε L n hL (by omega) i y
        c * Real.log n ≤ J.card ∧
        (∀ i ∈ regMiddle n, ∀ y : ℤ, StronglyMeasurable[regPast i] (H i y) ∧
          Integrable (H i y) P ∧ Integrable (fun ω => Real.exp (-lam * H i y ω)) P ∧
          (∫ ω, Real.exp (-lam * H i y ω) ∂P) ≤ Real.exp (-γ * J.card)) ∧
        (∑ i ∈ regMiddle n, ∑ y ∈ regHeights μ η n t i,
           ∫ ω in {ω | regFirstHit i (γpath ω) = some (vtx i y)}, H i y ω ∂P) /
             (regMiddle n).card ≤ δ * J.card := by
  obtain ⟨L, M, a₀, ε, lam, γ, c, C, hL, ha₀, hM, hε, hlam, hγ, hc, hC, NH, hNH, hhistory⟩ :=
    h_reg_history_test_of_atom_lt_half F hexp hatom P hP μ hμ
  obtain ⟨C₀, hC₀, N₀, hN₀, hmoment⟩ := reg_prefixCost_mean_bound_of_atom_lt_half_of_inputs
    h_reg_measure_low_le_of_atom_lt_half h_passageTime_scaleR_bounds_of_atom_lt_half F hexp hatom P
      hP μ hμ
  obtain ⟨K, hK, D₀, _, hdirection⟩ :=
    h_reg_measure_geodesic_direction_failure_le F hexp hatom P hP μ hμ
  obtain ⟨hC1, g, hg, hgrowth⟩ := h_int_scaleR_growth_and_isC1HolderOnCircle F hexp hatom P hP μ hμ
  obtain ⟨ρ, U, hρ, hU, hrough⟩ := regLow_rough_scale μ
  obtain ⟨D, hD, htransfer⟩ := measure_stripTime_gt_passageTime_add_le_of_isC1HolderOnCircle
    F (assumptionW_of_atom_lt_half F hexp hatom) P hP μ hμ
    (strictConvex_timeConstant_of_atom_lt_half F hexp hatom P hP μ hμ) (by norm_num) (by norm_num)
      hC1 2 (by norm_num)
  refine ⟨L, M, a₀, ε, lam, γ, c, C, hL, ha₀, hM, hε, hlam, hγ, hc, hC, ?_⟩
  intro η hη δ hδ
  let e := δ / 4
  let p := 2 * (η + 3)
  let R := ⌈K⌉₊
  let G := 2 * U ^ 2 + 2
  have he : 0 < e := by dsimp [e]; positivity
  have hp : 0 < p := by dsimp [p]; positivity
  obtain ⟨B₁, hB₁, N₁, hN₁, hwindow⟩ :=
    reg_measure_firstHit_outside_window_le_of_atom_lt_half_of_inputs
      h_reg_measure_low_le_of_atom_lt_half h_passageTime_scaleR_bounds_of_atom_lt_half
        F hexp hatom P hP μ hμ η hη p hp
  obtain ⟨B₂, hB₂, N₂, hN₂, hdir⟩ := hdirection (1 / 8) (by norm_num) p hp
  obtain ⟨B₃, hB₃, hstrip⟩ := htransfer (4 * (p + 4))
  let B₄ := (2 * (R : ℝ) + 1) ^ 4 * B₃
  have hB₄ : 0 ≤ B₄ := by dsimp [B₄]; positivity
  let B := B₁ + B₂ + B₄
  obtain ⟨NB, hNB⟩ := eventually_atTop.mp
    (regCancel_eventually_transfer_budgets D₀ (C := C₀) (K := U) hD hg he)
  obtain ⟨NE, hNE⟩ := eventually_atTop.mp (regCancel_eventually_exception_budgets
    (η := η) (p := p) (K := B) (G := G) (W := Real.sqrt C) (C := Real.sqrt C₀) (ρ := ρ)
    (by dsimp [p]; linarith) (by dsimp [p]; linarith) he)
  refine ⟨max (max (max 36 NH) (max N₀ N₁)) (max N₂ (max NB NE)), by omega, ?_⟩
  intro n hn t ht path hpath hgeo J H
  have hn₃₆ : 36 ≤ n := by omega
  have hn₁ : 1 ≤ n := by omega
  have hn₀ : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hnj : NH ≤ n := by omega
  have hni : N₀ ≤ n := by omega
  have hnW : N₁ ≤ n := by omega
  have hnDir : N₂ ≤ n := by omega
  have hnBud : NB ≤ n := by omega
  have hnExc : NE ≤ n := by omega
  let I := regMiddle n
  let A (i : ℤ) (ω : Config 1) := regPrefixCost μ t (deriv (slopeCost μ) t) i ω (path ω)
  let q := regLagScale μ t L n
  let s (j : ℕ) := (regLag L n (j + 1) : ℤ)
  let Y := regHeights μ η n t
  let S (i y : ℤ) := {ω | regFirstHit i (path ω) = some (vtx i y)}
  have hH (i y : ℤ) := hhistory n hnj t ht i y
  refine ⟨(hH 0 0).1, fun i _ y => ⟨(hH i y).2.1, (hH i y).2.2.1, (hH i y).2.2.2.2.1,
    (hH i y).2.2.2.2.2.2.1⟩, ?_⟩
  let E₁ : Set (Config 1) := {ω | ∃ i ∈ I, ∃ y : ℤ, ω ∈ S i y ∧ y ∉ Y i}
  let E₂ : Set (Config 1) := {ω | ∃ w : (latticeGraph 1).Walk 0 (regTarget n t),
    w.IsPath ∧ walkCost ω w = passageTime ω 0 (regTarget n t) ∧
    ((∃ x ∈ w.support, K * n < ‖point x‖) ∨
      ∃ j k : ℕ, j ≤ k ∧ k ≤ w.length ∧
        let z := point (w.getVert k) - point (w.getVert j)
        Real.log n ^ D₀ ≤ ‖z‖ ∧ 1 / 8 < ‖‖z‖⁻¹ • z - ‖pt2 1 t‖⁻¹ • pt2 1 t‖)}
  let E₃ := regCancelTransferFailure n R D
  let E := toMeasurable P (E₁ ∪ E₂ ∪ E₃)
  have hE : MeasurableSet E := measurableSet_toMeasurable _ _
  have hprob : P.real E ≤ B * (n : ℝ) ^ (-p) := by
    have h := regCancel_measure_union_three hB₁.le hB₂.le hB₄
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)
      (hwindow t ht n hnW path hpath hgeo) (hdir t ht n hnDir)
      (regCancel_measure_transferFailure_le (R := R) hB₃ hp hn₁ hstrip)
    exact ENNReal.toReal_le_of_le_ofReal (by dsimp [B]; positivity) h
  have hexcl {ω : Config 1} (hω : ω ∈ Eᶜ) : ω ∉ E₁ ∧ ω ∉ E₂ ∧ ω ∉ E₃ := by
    have hh : ω ∉ E₁ ∪ E₂ ∪ E₃ := fun h => hω (subset_toMeasurable _ _ h)
    exact ⟨fun h => hh (Or.inl (Or.inl h)), fun h => hh (Or.inl (Or.inr h)), fun h => hh (Or.inr h)⟩
  obtain ⟨hcut, htwo, htransferB, hmeanB⟩ := hNB n hnBud
  obtain ⟨hheightB, hprefixB⟩ := hNE n hnExc
  have hqLower (j : ℕ) (hj : j ∈ J) : g * (n : ℝ) ^ (1 / 16 : ℝ) ≤ q j := by
    let r := regLag L n (j + 1) - regLag L n j
    have hr : 1 ≤ (r : ℝ) := (by norm_num : (1 : ℝ) ≤ 2).trans
      (htwo.trans (regCancel_gap_bounds hL hn₁ hj le_rfl).1)
    exact (mul_le_mul_of_nonneg_left (regCancel_quarter_growth
      (regCancel_gap_bounds hL hn₁ hj le_rfl).1) hg.le).trans (hgrowth t ht r r hr le_rfl).2.2
  have hq₀ (j : ℕ) : 0 < q j := regLagScale_pos μ t hL hn₁ j
  have hqR (j : ℕ) : ρ ≤ q j := by
    have hr : (1 : ℝ) ≤ (regLag L n (j + 1) - regLag L n j : ℕ) := by
      exact_mod_cast regLag_gap_pos hL hn₁ j
    exact (hrough t ht _ hr).1
  have herr (j : ℕ) (hj : j ∈ J) :
      ((j : ℝ) + 1) * (D * Real.log n ^ D) / q j ≤ e := by
    apply (div_le_iff₀ (hq₀ j)).mpr
    exact ((mul_le_mul_of_nonneg_right (regCancel_history_length_le hL hn₁ hj)
      (by positivity)).trans htransferB).trans (mul_le_mul_of_nonneg_left (hqLower j hj) he.le)
  have hA (i : ℤ) (hi : 0 < i) (hin : i < n) := hmoment t ht n hni path hpath hgeo i hi hin
  have hAM (i : ℤ) (hi : 0 < i) (hin : i < n) :
      Integrable (A i) P ∧ Integrable (fun ω => A i ω ^ 2) P ∧
        (∫ ω, A i ω ^ 2 ∂P) ≤ (Real.sqrt C₀ * n) ^ 2 := by
    have hm := hA i hi hin
    rw [mul_pow, Real.sq_sqrt hC₀.le]
    exact ⟨hm.1, hm.2.1, hm.2.2.1⟩
  have hUr := (hrough t ht n hn₀).2
  have hρn := (hrough t ht n hn₀).1
  have hR : K ≤ (R : ℝ) := Nat.le_ceil K
  have hrow (i : ℤ) (hi : i ∈ I) :
      (∑ y ∈ Y i, ∫ ω in S i y, H i y ω ∂P) ≤
        (∑ j ∈ J, (((∫ ω, A i ω ∂P) - ∫ ω, A (i - s j) ω ∂P) / q j)) + J.card * (3 * e) := by
    obtain ⟨hi₀, hin⟩ := regCancel_middle_bounds (by omega) hi
    have hB' (j : ℕ) (hj : j ∈ J) := regCancel_cut_interior hL hn₃₆ hj le_rfl hi
    have hpt : ∀ᵐ ω ∂P.restrict Eᶜ, ∃ y ∈ Y i, (∀ z ∈ Y i, ω ∈ S i z ↔ z = y) ∧
        H i y ω ≤ ∑ j ∈ J, ((A i ω - A (i - s j) ω) / q j + e) := by
      have hh := ae_all_iff.mpr (fun y : ℤ => (hH i y).2.2.2.2.2.2.2)
      filter_upwards [ae_restrict_mem hE.compl, ae_restrict_of_ae hgeo, ae_restrict_of_ae hh]
        with ω hω hgeoω hHω
      obtain ⟨hw₁, hw₂, hw₃⟩ := hexcl hω
      obtain ⟨y, hy⟩ := regFirstHit_exists (path ω) hi₀.le hin.le
      have hY : y ∈ Y i := by
        by_contra h
        exact hw₁ ⟨i, hi, y, hy, h⟩
      have hbox (z : Vertex 1) (hz : z ∈ (path ω).support) : z ∈ stripCompareBox 0 (R * n) := by
        apply stripCompare_mem_box
        have hle : ‖point z‖ ≤ K * n := le_of_not_gt (fun h => hw₂ ⟨path ω, hgeoω.1, hgeoω.2,
          Or.inl ⟨z, hz, h⟩⟩)
        rw [point_zero, sub_zero, Nat.cast_mul]
        exact hle.trans (mul_le_mul_of_nonneg_right hR (Nat.cast_nonneg n))
      have hd j k hjk hkw hd := le_of_not_gt (fun h => hw₂ ⟨path ω, hgeoω.1, hgeoω.2,
        Or.inr ⟨j, k, hjk, hkw, hd, h⟩⟩)
      refine ⟨y, hY, fun z _ => ⟨fun hz => ?_, fun hz => hz.symm ▸ hy⟩, ?_⟩
      · exact congrArg (fun v : Vertex 1 => v.2 0) (Option.some.inj (hz.symm.trans hy))
      · exact regCancel_history_on_good μ ht hL hn₃₆ hD hcut htwo hi ω (path ω) hgeoω.2
          hy hbox hd hw₃ herr (H i y ω) (hHω y)
    have hW (y : ℤ) : Integrable (H i y) P ∧ Integrable (fun ω => H i y ω ^ 2) P ∧
        (∫ ω, H i y ω ^ 2 ∂P) ≤ (Real.sqrt C * J.card) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hC.le]
      exact ⟨(hH i y).2.2.1, (hH i y).2.2.2.1, (hH i y).2.2.2.2.2.1⟩
    have hrow := regCancel_restricted_row P (Y i) J (S i) (fun y =>
      measurableSet_regFirstHit_eq path hpath i (some (vtx i y))) E hE (H i) (A i) (fun j =>
        A (i - s j)) q
      he.le (by positivity) (by positivity) (fun j _ => hq₀ j) (fun y _ => hW y)
      (hAM i hi₀ hin) (fun j hj => hAM _ (hB' j hj).1 (hB' j hj).2) hpt
    have hheight : ((Y i).card : ℝ) * ((Real.sqrt C * J.card) * Real.sqrt (P.real E)) ≤
      J.card * e := by
      have hcount := regCancel_height_card_le μ hη.le hU hn₁ t i (hρ.le.trans hρn) hUr
      have hcount' := mul_le_mul hcount (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprob)
        (Real.sqrt_nonneg C)) (by positivity) (by positivity)
      nlinarith only [mul_le_mul_of_nonneg_left (hcount'.trans hheightB) (Nat.cast_nonneg J.card)]
    have hprefix (j : ℕ) :
        (2 * (Real.sqrt C₀ * n) * Real.sqrt (P.real E)) / q j ≤ e := by
      calc
        _ ≤ (2 * (Real.sqrt C₀ * n) * Real.sqrt (B * (n : ℝ) ^ (-p))) / q j :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hprob) (by positivity)) (hq₀ j).le
        _ ≤ _ := (div_le_div_of_nonneg_left (by positivity) hρ (hqR j)).trans hprefixB
    refine hrow.trans ?_
    calc
      _ ≤ (∑ j ∈ J, (((∫ ω, A i ω ∂P) - ∫ ω, A (i - s j) ω ∂P) / q j + e + e)) +
          J.card * e :=
        add_le_add (Finset.sum_le_sum fun j _ => add_le_add le_rfl (hprefix j)) hheight
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
        ring
  have hmean (j : ℕ) (hj : j ∈ J) :
      (∑ i ∈ I, (((∫ ω, A i ω ∂P) - ∫ ω, A (i - s j) ω ∂P) / q j)) ≤ I.card * e :=
    regCancel_mean_sum_le (fun i => ∫ ω, A i ω ∂P) hL hn₃₆ hj hC₀.le hU.le (hq₀ j)
      (fun i hi hin => (hA i hi hin).2.2.2.trans
        (mul_le_mul_of_nonneg_left hUr hC₀.le))
      ((div_le_iff₀ (hq₀ j)).mpr (hmeanB.trans (mul_le_mul_of_nonneg_left (hqLower j hj) he.le)))
  have hcard : 0 < (I.card : ℝ) := (show 0 < (n : ℝ) / 6 by positivity).trans_le
    (regCancel_middle_card_ge (by omega))
  apply (div_le_iff₀ hcard).mpr
  calc
    _ ≤ ∑ i ∈ I, ((∑ j ∈ J, (((∫ ω, A i ω ∂P) - ∫ ω, A (i - s j) ω ∂P) / q j)) +
        J.card * (3 * e)) := Finset.sum_le_sum hrow
    _ ≤ (J.card : ℝ) * (I.card * e) + I.card * (J.card * (3 * e)) := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
      apply add_le_add _ le_rfl
      simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hmean
    _ = _ := by dsimp [e]; ring

end Inputs

end FPPLattice
