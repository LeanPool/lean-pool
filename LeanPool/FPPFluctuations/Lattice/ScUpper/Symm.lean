/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
public import LeanPool.FPPFluctuations.Lattice.ScPen.Defs
public import LeanPool.FPPFluctuations.Lattice.ScTail.Defs
import LeanPool.FPPFluctuations.Lattice.ScUpper.Middle
import LeanPool.FPPFluctuations.Lattice.ScUpper.Join
import LeanPool.FPPFluctuations.Lattice.ScUpper.Probability
import LeanPool.FPPFluctuations.Lattice.ScCell.Connect
import LeanPool.FPPFluctuations.Lattice.ScCell.Estimate
import LeanPool.FPPFluctuations.Lattice.ScTight
import LeanPool.FPPFluctuations.Lattice.ScTight.Minimum
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Model
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! Upper deviations when the cost-to-width ratio tends to zero. -/

public section

namespace FPPLattice

open CurvatureVariance CurvatureVariance.Infra.FPP MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

private theorem sc_upper_connector_parameters {C θ ρ η ε : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η) (hε : 0 < ε) :
    ∃ v τ : ℝ, 1 ≤ v ∧ 0 < τ ∧ τ < 1 / 4 ∧ C * Real.exp (-v) ≤ ε / 4 ∧
      C * θ * τ + C * τ ^ ρ * v ^ 2 ≤ η / 4 := by
  have hp : Tendsto (fun v => C * Real.exp (-v)) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds (x := C)).mul Real.tendsto_exp_neg_atTop_nhds_zero
  have h := (eventually_ge_atTop (1 : ℝ)).and (hp.eventually_lt_const (show 0 < ε / 4 by
    positivity))
  obtain ⟨v, hv, hve⟩ := h.exists
  have hc : Continuous (fun r : ℝ => C * θ * r + C * r ^ ρ * v ^ 2) :=
    (continuous_const.mul continuous_id).add
      ((continuous_const.mul (Real.continuous_rpow_const hρ.le)).mul continuous_const)
  have ht : Tendsto (fun r : ℝ => C * θ * r + C * r ^ ρ * v ^ 2) (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, Real.zero_rpow hρ.ne', zero_mul, add_zero] using hc.tendsto 0
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp
    (ht.eventually_lt_const (show 0 < η / 4 by positivity))
  let τ := min (r / 2) (1 / 8)
  have hτ : 0 < τ := lt_min (half_pos hr) (by norm_num)
  have hτr : τ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  have hτ' : τ < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  exact ⟨v, τ, hv, hτ, hτ', hve.le, (hr' (by rwa [Real.dist_eq, sub_zero, abs_of_pos hτ])).le⟩

private theorem sc_upper_connector_threshold {C θ ρ a τ v x : ℝ} (hC : 0 ≤ C) (hθ : 0 ≤ θ)
    (hρ : 0 ≤ ρ) (ha : 0 ≤ a) (haτ : a ≤ τ) (hv : 1 ≤ v) (hx : 1 ≤ x) :
    C * θ * a + C * a ^ ρ * max (v / x) ((v / x) ^ 2) ≤
      C * θ * τ + C * τ ^ ρ * v ^ 2 := by
  have hvx := div_le_self (zero_le_one.trans hv) hx
  have hvx₀ : 0 ≤ v / x := div_nonneg (zero_le_one.trans hv) (zero_le_one.trans hx)
  have hvv : v ≤ v ^ 2 := by nlinarith only [hv]
  have hmax := max_le (hvx.trans hvv) (pow_le_pow_left₀ hvx₀ hvx 2)
  exact add_le_add (mul_le_mul_of_nonneg_left haτ (mul_nonneg hC hθ))
    (mul_le_mul (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow ha haτ hρ) hC) hmax
      ((sq_nonneg _).trans (le_max_right _ _)) (mul_nonneg hC (Real.rpow_nonneg (ha.trans haτ) _)))

theorem sc_upper_symm_tendsto
    (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hexp : ∃ b : ℝ, 0 < b ∧ Integrable (fun x : ℝ≥0 => Real.exp (b * x)) F)
    (hatom : F {minWeight F} < 1 / 2) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) (ρ : ℝ) (hρ : 0 < ρ)
    (hρ' : ρ < 1 / 2)
    (X₀ : ℝ) (hX₀ : 1 ≤ X₀) (c : ℕ → ScStripFrame) (A x : ℕ → ℝ)
    (y : ℕ → ℤ) (hty : ∀ j, (c j).t = (y j : ℝ) / (c j).n)
    (ht : ∀ j, |(c j).t| ≤ 2) (hA : ∀ j, 1 ≤ A j) (hx : ∀ j, 1 ≤ x j ∧ x j ≤ X₀)
    (hreg : ∀ j, ScRecordTail P μ ρ (c j).n (A j))
    (hQ : ∀ j, (c j).Q = envelopeB μ ρ (A j * x j) (c j).n (c j).t)
    (hn : Tendsto (fun j => (c j).n) atTop atTop)
    (hw : Tendsto (fun j => (c j).width μ / (c j).n) atTop (𝓝 0))
    (hwTop : Tendsto (fun j => (c j).width μ) atTop atTop)
    (hd : Tendsto (fun j => (c j).Q / (c j).width μ) atTop (𝓝 0))
    (hcentral : ∀ (N : ℕ → ℕ) (h : ℝ), 0 < h →
      Tendsto (fun j => (N j : ℝ) / (c j).n) atTop (𝓝 h) →
      ∀ M lam : ℝ, 1 ≤ M → 0 < lam → lam ≤ 1 →
      ∀ e : ℝ, 0 < e → Tendsto (fun j => P {ω |
        ((2 * (M * lam) + e : ℝ) : EReal) <
          (c j).penalized μ 0 (N j) ((c j).penalty μ (.symm M) lam) ω 0}) atTop (𝓝 0))
    (η : ℝ) (hη : 0 < η) :
    Tendsto (fun j => P {ω | η * (c j).Q <
      (passageTime ω 0 (vtx (c j).n (y j)) : ℝ) - (c j).n * slopeCost μ (c j).t}) atTop (𝓝 0) := by
  obtain ⟨C, θ, hC, hθ, hconnect⟩ := sc_connect_of_atom_lt_half F hexp hatom P hP μ hμ ρ hρ hρ'
  refine sc_upper_tendsto_zero fun ε hε => ?_
  obtain ⟨v, τ, hv, hτ, hτ', hve, hcost⟩ := sc_upper_connector_parameters
    (C := C) (θ := θ) hρ hη hε
  obtain ⟨n₁, ε₁, _, hε₁, hconn⟩ := hconnect θ (τ / 2) hθ le_rfl (half_pos hτ) (by linarith)
  let s (j : ℕ) := ⌊τ * (c j).n⌋₊
  let N (j : ℕ) := (c j).n - 2 * s j
  let h := 1 - 2 * τ
  have hh : 0 < h := by dsimp [h]; linarith only [hτ']
  obtain ⟨hsum, ha, hN⟩ := sc_upper_middle_cut_limits c hn hτ hτ'
  obtain ⟨_, _, hcollapse⟩ := sc_penalized_endpoint_collapse_of_atom_lt_half F hexp hatom P hP μ hμ
    ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN 0 hd
  obtain ⟨Z, hZ, hwindow⟩ := hcollapse (ε / 4) (by positivity)
  let r := θ * τ / 8
  have hr : 0 < r := by dsimp [r]; positivity
  let M := 1 + 3 * Z / r
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  have hMp : 0 < M := zero_lt_one.trans_le hM
  have hMsub : 0 < M - 1 / 4 := by linarith only [hM]
  have hMZ : Z ≤ (M - 1 / 4) * r / 3 := by
    dsimp only [M]
    rw [add_sub_right_comm, add_mul, div_mul_cancel₀ _ hr.ne']
    linarith only [hr]
  let lam := min 1 (min (η / (16 * M)) ((M - 1 / 4) * r / (6 * M)))
  have hlam : 0 < lam := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hlam₁ : lam ≤ 1 := min_le_left _ _
  have hlamCost : 2 * (M * lam) ≤ η / 8 := by
    have hl : lam ≤ η / (16 * M) := (min_le_right _ _).trans (min_le_left _ _)
    have hl' := (le_div_iff₀ (show 0 < 16 * M by positivity)).1 hl
    linarith only [hl']
  have hlamMass : 2 * M * lam ≤ (M - 1 / 4) * r / 3 := by
    have hl : lam ≤ (M - 1 / 4) * r / (6 * M) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hl' := (le_div_iff₀ (show 0 < 6 * M by positivity)).1 hl
    linarith only [hl']
  let U := 2 * (M * lam) + η / 8
  let mode := ScPenaltyChoice.symm M
  have hm : 1 ≤ M ∧ (0 : ℝ) = 0 := ⟨hM, rfl⟩
  let φ (j : ℕ) := (c j).penalty μ mode lam
  have hc := hcentral N h hh hN M lam hM hlam hlam₁ (η / 8) (by positivity)
  obtain ⟨_, _, _, hatt, _, _⟩ := sc_exists_penalized_tight_of_atom_lt_half
    F hexp hatom P hP μ hμ ρ hρ hρ' X₀ hX₀ c A x ht hA hx hreg hQ hn hw N h hh hN
    0 hd mode lam hlam hlam₁ hm
  let W := max (1 / (2 * r)) (3 * M / ((M - 1 / 4) * r))
  have hε₄ : 0 < ENNReal.ofReal (ε / 4) := ENNReal.ofReal_pos.mpr (by positivity)
  filter_upwards [hwindow mode lam hlam hlam₁ hm, hc.eventually_lt_const hε₄, hatt,
    ha, hn.eventually_ge_atTop n₁, hw.eventually_lt_const hε₁, hwTop.eventually_ge_atTop W]
    with j hwin hcent haej hja hjn hjw hwide
  let b := c j
  let a := (s j : ℝ) / b.n
  let w := b.width μ
  have hwpos := b.sc_tight_width_pos μ
  have hnpos : 0 < (b.n : ℝ) := Nat.cast_pos.mpr (zero_lt_one.trans_le b.hn)
  have hW₁ : (1 / 2 : ℝ) / w ≤ r := by
    have hh := (div_le_iff₀ (show 0 < 2 * r by positivity)).1 ((le_max_left ..).trans hwide)
    exact (div_le_iff₀ hwpos).2 (by linarith only [hh])
  have hWM : M / w ≤ (M - 1 / 4) * r / 3 := by
    have hh := (div_le_iff₀ (mul_pos hMsub hr)).1 ((le_max_right ..).trans hwide)
    exact (div_le_iff₀ hwpos).2 (by linarith only [hh])
  let o := vtx (s j) (round (b.t * s j))
  let last := vtx b.n (y j)
  let Tr := translate o
  have hTr := IsIIDWeights.measurePreserving_translate hP o
  have ha₀ : 0 ≤ a := (half_pos hτ).le.trans hja.1
  have ha₁ : a ≤ 1 := hja.2.trans (by linarith only [hτ'])
  let K := C * θ * a + C * a ^ ρ * max (v / x j) ((v / x j) ^ 2)
  have hK : K ≤ η / 4 := (sc_upper_connector_threshold hC.le hθ.le hρ.le ha₀ hja.2 hv (hx
    j).1).trans hcost
  have hwide' : scWidth μ b.n b.t (envelopeB μ ρ (A j * x j) b.n b.t) ≤ ε₁ * b.n := by
    rw [← hQ j]
    exact (div_le_iff₀ hnpos).1 hjw.le
  have hb : b.secant μ =
      symmSecant μ b.t (scWidth μ b.n b.t (envelopeB μ ρ (A j * x j) b.n b.t) / b.n) := by
    rw [← hQ j]
    rfl
  have hconn' := hconn b.n (A j) (x j) b.t a hjn hja.1 ha₁ (hA j) (hx j).1 (ht j)
    (hreg j) hwide' (b.secant μ) (Or.inl hb)
  have hleft := hconn' 0 1 (Or.inl rfl) v hv
  have hright := hconn' last (-1) (Or.inr rfl) v hv
  rw [← hQ j] at hleft hright
  let E₁ := {ω | ∃ i k : ℤ,
      b.penaltyPair μ 0 (N j) (φ j) ω 0 i k = b.penalized μ 0 (N j) (φ j) ω 0 ∧
      2 * M * lam + M / w + Z <
        (M - 1 / 4) * (|b.startHeight μ i| + |b.endHeight μ (N j) k|)}
  let E₂ := {ω | (U : EReal) < b.penalized μ 0 (N j) (φ j) ω 0}
  refine sc_upper_measure_four P ε hε.le (E₁ := Tr ⁻¹' E₁) (E₂ := Tr ⁻¹' E₂) ?_
    ((hTr.measure_preimage_le E₁).trans hwin)
    ((hTr.measure_preimage_le E₂).trans hcent.le)
    (hleft.trans (ENNReal.ofReal_le_ofReal hve)) (hright.trans (ENNReal.ofReal_le_ofReal hve))
  filter_upwards [hTr.quasiMeasurePreserving.ae haej.1] with ω hω hbad
  by_contra hgood
  obtain ⟨hwinGood, hrest⟩ := not_or.mp hgood
  obtain ⟨hcentGood, hrest⟩ := not_or.mp hrest
  obtain ⟨hleftGood, hrightGood⟩ := not_or.mp hrest
  obtain ⟨hrep, i, k, hk⟩ := hω 0
  have hmin : b.penaltyPair μ 0 (N j) (φ j) (Tr ω) 0 i k =
      b.penalized μ 0 (N j) (φ j) (Tr ω) 0 := hk.trans hrep.symm
  have hmass : |b.startHeight μ i| + |b.endHeight μ (N j) k| ≤ r := by
    have hh' := not_lt.mp (fun h => hwinGood ⟨i, k, hmin, h⟩)
    apply le_of_mul_le_mul_left ?_ hMsub
    linarith only [hh', hlamMass, hWM, hMZ]
  have hstart : |b.startHeight μ i| ≤ r :=
    (le_add_of_nonneg_right (abs_nonneg _)).trans hmass
  have hend : |b.endHeight μ (N j) k| ≤ r :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans hmass
  let p := o + vtx 0 i
  let q := o + vtx (N j) k
  let shift := ((round (b.t * s j) : ℤ) - b.t * s j) / w
  have hsft : |shift| ≤ r := (sc_upper_middle_shift_le b μ (s j) hwpos).trans hW₁
  obtain ⟨hpr, hqr, hpy, hqy⟩ :=
    sc_upper_middle_coordinates b μ (s j) (N j) (hsum j) (y j) i k (hty j)
  change scCoordR b.n p = a at hpr
  change -scCoordR b.n (q - last) = a at hqr
  change scCoordY b.t w p = b.startHeight μ i + shift at hpy
  change scCoordY b.t w (q - last) = b.endHeight μ (N j) k + shift at hqy
  have hgeom (u : ℝ) (hu : |u| ≤ r) : |u + shift| ≤ θ * a := calc
    _ ≤ |u| + |shift| := abs_add_le _ _
    _ ≤ r + r := add_le_add hu hsft
    _ ≤ θ * a := by
      have hh' := mul_le_mul_of_nonneg_left hja.1 hθ.le
      dsimp only [r]
      nlinarith only [hh', mul_pos hθ hτ]
  have hl : b.reduced μ 0 p (passageTime ω 0 p : ℝ) ≤ K := by
    apply (div_le_iff₀ b.hQ).2
    apply not_lt.mp
    intro hn'
    apply hleftGood
    refine ⟨p, ?_, ?_, ?_⟩
    · simp only [one_mul, sub_zero]
      rw [hpr, sub_self, abs_zero]
      exact mul_nonneg hθ.le ha₀
    · simp only [one_mul, sub_zero]
      change |scCoordY b.t w p| ≤ θ * a
      rw [hpy]
      exact hgeom _ hstart
    · simpa only [one_mul, sub_zero] using hn'
  have hr' : b.reduced μ q last (passageTime ω q last : ℝ) ≤ K := by
    apply (div_le_iff₀ b.hQ).2
    apply not_lt.mp
    intro hn'
    apply hrightGood
    refine ⟨q, ?_, ?_, ?_⟩
    · simp only [neg_one_mul]
      rw [hqr, sub_self, abs_zero]
      exact mul_nonneg hθ.le ha₀
    · simp only [neg_one_mul, abs_neg]
      change |scCoordY b.t w (q - last)| ≤ θ * a
      rw [hqy]
      exact hgeom _ hend
    · simpa only [neg_one_mul, passageTime_symm ω last q, scCell_linear_sub, neg_sub] using hn'
  have hp : b.penaltyPair μ o (N j) (φ j) ω 0 i k ≤ (U : EReal) := by
    rw [← sc_upper_penaltyPair_translate]
    exact hmin.le.trans (le_of_not_gt hcentGood)
  have hjoint := sc_upper_join_le b μ ω o last (N j) i k (φ j) 0 hl hr' hp
  have hφ₀ := sc_upper_symm_penalty_nonneg b μ hMp.le lam 0 (b.startHeight μ i - (0 :
    EuclideanSpace ℝ (Fin 2)) 0)
  have hφ₁ := sc_upper_symm_penalty_nonneg b μ hMp.le lam 1 (b.endHeight μ (N j) k - (0 :
    EuclideanSpace ℝ (Fin 2)) 1)
  have hjoint' : b.reduced μ 0 last (passageTime ω 0 last : ℝ) ≤ η := calc
    _ ≤ K + K + U := hjoint.trans (sub_le_self _ (add_nonneg hφ₀ hφ₁))
    _ ≤ η / 4 + η / 4 + (η / 8 + η / 8) :=
      add_le_add (add_le_add hK hK) (add_le_add hlamCost le_rfl)
    _ ≤ η := by linarith only [hη]
  rw [ScStripFrame.reduced, sub_zero, sc_upper_linear_full b μ (y j) (hty j),
    div_le_iff₀ b.hQ] at hjoint'
  exact (not_lt_of_ge hjoint') hbad

end FPPLattice
