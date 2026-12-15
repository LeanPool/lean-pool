/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Slab.Defs
public import LeanPool.FPPFluctuations.Record.Defs
import LeanPool.FPPFluctuations.Fast.Existence
import LeanPool.FPPFluctuations.Fast.Translate
import LeanPool.FPPFluctuations.PolyLower.Confinement
import LeanPool.FPPFluctuations.PolyLower.FastCoupling
import LeanPool.FPPFluctuations.PolyLower.WindowBound
import LeanPool.FPPFluctuations.PolyLower.WindowVariance

/-! # Proposition `polylower`

Condition (S) yields a negative linear covariance sum by replacing the noise
in fixed balls. The fluctuation bound follows from the variance of the
indicator sum in the confinement window. -/

public section

open FPPFluctuations.Record FPPFluctuations.Slab FPPFluctuations.Fast
open IsotropicVariance IsotropicVariance.Paper MeasureTheory Filter Topology Set ProbabilityTheory
  Metric
open scoped ENNReal Topology

namespace FPPFluctuations.PolyLower

universe u

attribute [local instance] NoiseModel.measurableSpace NoiseModel.isProbabilityMeasure

/-- **Proposition `polylower`** (l.263–266): under (S), `q(n) ≥ c₀ n^{1/20}` for large `n`. -/
theorem qScale_ge_of_condS (m M : ℝ) (X : Setting.{u} 1) (hnorm : X.IsNormalized) (hm : 0 < m)
    (hX : ∀ ω x, m ≤ X.ρ ω x ∧ X.ρ ω x ≤ M) (hS : CondS X M) :
    ∃ c₀ n₀ : ℝ, 0 < c₀ ∧ ∀ n : ℝ, n₀ ≤ n → c₀ * n ^ ((1 : ℝ) / 20) ≤ qScale X n := by
  classical
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure X.P
  have hM : 0 < M := hm.trans_le ((hX ω₀ 0).1.trans (hX ω₀ 0).2)
  obtain ⟨κ, hκ, hFast⟩ := exists_fastEvent_of_condS m M X hm hX hS
  let L := polyLengthFactor m M
  let V := polyVisitFactor m M
  let A := polySaving m M κ
  let D := polyBadCost m M
  have hL : 0 < L := by dsimp only [L, polyLengthFactor]; positivity
  have hV : 0 < V := by change 0 < 43 ^ 2 * (10 * L + 2); positivity
  have hA : 0 < A := by dsimp only [A, polySaving]; positivity
  have hD : 0 < D := by dsimp only [D, polyBadCost]; positivity
  let δ := A / (128 * V)
  let β := A / (64 * (D + A))
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hδsmall : 2 * δ * V ≤ A / 64 := by
    dsimp only [δ]
    field_simp
    linarith
  have hβsmall : β * (D + A) ≤ A / 64 := by
    dsimp only [β]
    field_simp
    rfl
  obtain ⟨r₀, hFast₀⟩ := hFast δ hδ
  obtain ⟨r, hr₀, hr, B, hBad, hBadTail⟩ :=
    exists_badCenter_control m M X hnorm hm hM hX hL.le hβ hδ (max r₀ (4 / m))
  have hr0 : 0 < r := by linarith only [hr]
  have hmr : 1 ≤ m * r / 4 := by
    have hh := (div_le_iff₀ hm).mp ((le_max_right r₀ (4 / m)).trans hr₀)
    linarith only [hh]
  obtain ⟨G₀, hG₀, hp⟩ := hFast₀ r ((le_max_left _ _).trans hr₀)
  let p := X.P G₀
  choose G hG hProb using fun i : GridIndex => isFastEvent_translate X hG₀ (gridPoint (r / 10) i)
  let U := polyWindowCost m M κ δ
  have hU : 0 < U := by change 0 < A / 64 + 2 * δ * V + (D + A) * V; positivity
  let η := A / (64 * (U + A / 16))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hηId : (U + A / 16) * (2 * η) = A / 32 := by
    dsimp only [η]
    field_simp
    ring
  have hEscape := eventually_measure_poly_confinement m M X hnorm hm hX hη
  have hExp : ∀ᶠ n : ℝ in atTop, Real.exp (-(n / r)) ≤ η := by
    have hTop : Tendsto (fun n : ℝ => n / r) atTop atTop :=
      tendsto_id.atTop_div_const hr0
    exact (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hTop)).eventually_le_const hη
  let cCov := p.toReal * (A / 32)
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos_iff.mpr ⟨hp, measure_lt_top _ _⟩
  have hcCov : 0 < cCov := by dsimp only [cCov]; positivity
  have hVar : 0 < polyIndicatorVarianceFactor r := by unfold polyIndicatorVarianceFactor; positivity
  suffices hLarge : ∀ᶠ n : ℝ in atTop,
      (cCov / (2 * Real.sqrt (polyIndicatorVarianceFactor r))) * n ^ ((1 : ℝ) / 20) ≤ qScale X n by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hLarge
    exact ⟨_, n₀, by positivity, hn₀⟩
  filter_upwards [eventually_ge_atTop (8 * r), hEscape, hExp, hBadTail]
    with n hn hEscapeN hExpN hBadN
  have hn1 : 1 ≤ n := by linarith only [hr, hn]
  let s := polyWindow (r / 10) n
  let E := polyEscapeEvent X n ∪ badCurveEvent B r L β n
  have hE : X.P E ≤ ENNReal.ofReal (2 * η) := calc
    _ ≤ X.P (polyEscapeEvent X n) + X.P (badCurveEvent B r L β n) := measure_union_le _ _
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η :=
      add_le_add hEscapeN (hBadN.trans (ENNReal.ofReal_le_ofReal hExpN))
    _ = _ := by rw [← ENNReal.ofReal_add hη.le hη.le, two_mul]
  obtain ⟨Q, hQ, hOld, hEach, hInt, hCov⟩ := exists_fastWindow_coupling X
    (fun i : s => gridPoint (r / 10) i) (fun i : s => G i) (fun i => hG i) hp
    (fun i => hProb i) n
  have hPres : MeasurePreserving Prod.fst Q X.P := ⟨measurable_fst, hOld⟩
  have hBadQ : ∀ᵐ q ∂Q, ∀ i, q.1 ∈ B i ↔
      q.1 ∈ badCenter X (gridPoint (r / 10) i) (r + 2) (δ * r) :=
    hPres.quasiMeasurePreserving.ae (ae_all_iff.mpr hBad)
  have hPoint : ∀ᵐ q ∂Q, (∑ i, (X.TRV n (q.2 i) - X.TRV n q.1)) ≤ U * n ∧
      (q.1 ∉ E → (∑ i, (X.TRV n (q.2 i) - X.TRV n q.1)) ≤ -(A / 16) * n) := by
    filter_upwards [hBadQ, hEach] with q hBad' hEach'
    exact sum_TRV_change_window_bounds m M X hm hM hX hκ hδ.le hr hmr hn
      hδsmall hβsmall B q.1 q.2 hBad' (fun i => (hEach' i).1) (fun i => (hEach' i).2)
  have hMean := integral_le_of_exception hPres hInt E
    (show -(A / 16) * n ≤ U * n by
      exact (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (zero_le_one.trans
        hn1)).trans
        (by positivity)) (by positivity : 0 ≤ 2 * η) hE hPoint
  have hMean' : (∫ q, ∑ i, (X.TRV n (q.2 i) - X.TRV n q.1) ∂Q) ≤ -(A / 32) * n := by
    refine hMean.trans_eq ?_
    calc
      _ = -(A / 16) * n + ((U + A / 16) * (2 * η)) * n := by ring
      _ = _ := by rw [hηId]; ring
  apply qScale_ge_of_window_covariance X hr0 hn1 G (fun i => (hG i).1)
  change (∑ i ∈ s, cov[X.TRV n, (G i).indicator (fun _ => 1); X.P]) ≤ -cCov * n
  rw [← Finset.sum_attach, Finset.attach_eq_univ, hCov]
  refine (mul_le_mul_of_nonneg_left hMean' hp0.le).trans_eq ?_
  dsimp only [cCov]
  ring

end FPPFluctuations.PolyLower
