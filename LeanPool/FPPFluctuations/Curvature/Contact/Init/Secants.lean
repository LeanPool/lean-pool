/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Lattice.CorRate.Events
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Contact.Init.Ordinary
import LeanPool.FPPFluctuations.Curvature.Contact.Rate.Basic
import LeanPool.FPPFluctuations.Lattice.CorSavings.Budget
import LeanPool.FPPFluctuations.Lattice.CorSavings.Repeat
import LeanPool.FPPFluctuations.Lattice.CorSavings.Rounding
import LeanPool.FPPFluctuations.Lattice.CorSavings.Secants
import LeanPool.FPPFluctuations.Lattice.CorSavings.Thinning
import LeanPool.FPPFluctuations.Lattice.RegPredictable.Heavy

/-! Small secants of the free lower-deviation rate under usefulness (pl:513–516).
The proof follows the lattice thinning argument. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

theorem corRate_small_secants_of_useful (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ ∀ d ∈ Ioo 0 d₀,
      ∀ (k : ℤ), |k| ≤ 1 → ∀ z : {z : Vertex 1 // z ≠ 0},
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ Real.exp (-(d ^ (-(12 : ℝ)))) →
        let u := corRate P μ k z s
        let v := corRate P μ k z t
        0 ≤ u ∧ u ≤ v ∧ v < ⊤ ∧ v ≤ u + ((d * (t - s) : ℝ) : EReal) := by
  obtain ⟨aMax, _, haMax, _, hproperties⟩ := corRate_properties_of_useful F hU P hP μ hμ
  obtain ⟨v, θ, C₀, N, hv, hθ, hC₀, _, hpaths⟩ :=
    corSavings_exists_ordinary_paths_of_useful F hU P hP μ hμ
  obtain ⟨C, hC, hcover⟩ := exists_corPathCover C₀ hC₀
  obtain ⟨L, hL, hround⟩ := corSavings_exists_rounded_block F hU.exp_moment P hP μ hμ
  let u := (minWeight F + v) / 2
  have huv : (minWeight F : ℝ) < (v : ℝ) := NNReal.coe_lt_coe.mpr hv
  have hu₁ : minWeight F < u := by
    apply NNReal.coe_lt_coe.mp
    change (minWeight F : ℝ) < ((minWeight F : ℝ) + v) / 2
    linarith
  have hu₂ : u < v := by
    apply NNReal.coe_lt_coe.mp
    change ((minWeight F : ℝ) + v) / 2 < (v : ℝ)
    linarith
  let p := F.real (Iic u)
  have hp : 0 < p := reg_measure_Iic_pos_of_minWeight_lt F hu₁
  let κ := ((v : ℝ) - u) * θ * p / 4
  have hκ : 0 < κ := by
    have := sub_pos.mpr (NNReal.coe_lt_coe.mpr hu₂)
    dsimp [κ]
    positivity
  obtain ⟨D, X, hD, hX, hbudget⟩ :=
    corSavings_uniform_budget θ p κ L aMax C N hθ hp hκ hL haMax hC
  let K := 4 * D
  have hK : 0 < K := by dsimp [K]; linarith
  let d₀ := min (K / X) ((K ^ 11)⁻¹)
  have hd₀ : 0 < d₀ := by
    have : 0 < X := by linarith
    dsimp [d₀]
    positivity
  refine ⟨d₀, hd₀, fun d hd => ?_⟩
  let x := K / d
  have hdpos : 0 < d := hd.1
  have hx : X ≤ x := by
    have hh := (le_div_iff₀ (show 0 < X by linarith)).mp (hd.2.le.trans (min_le_left _ _))
    exact (le_div_iff₀ hdpos).mpr (by simpa only [mul_comm] using hh)
  have hwin : Real.exp (-(d ^ (-(12 : ℝ)))) ≤ Real.exp (-(x ^ 11)) := by
    apply Real.exp_le_exp.mpr
    rw [neg_le_neg_iff, Real.rpow_neg hdpos.le, show (12 : ℝ) = ((12 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, ← one_div, le_div_iff₀ (pow_pos hdpos _)]
    have hh := hd.2.le.trans (min_le_right (K / X) ((K ^ 11)⁻¹))
    have hh' : d * K ^ 11 ≤ 1 := (le_div_iff₀ (pow_pos hK 11)).mp (by rwa [one_div])
    calc
      x ^ 11 * d ^ 12 = d * K ^ 11 := by dsimp [x]; field_simp
      _ ≤ _ := hh'
  obtain ⟨n, hn₈, hnN, hη, hη', hηlog, hnum⟩ := hbudget x hx
  let η := (x ^ 4)⁻¹
  intro k hk z s t hs hst ht
  obtain ⟨w, hw₁, hw₂, hwcost, hwclose⟩ := hround k hk z n hn₈
  obtain ⟨cover, hcount, hpath⟩ := hcover k hk η n hη hη' hηlog
  let τ := μ.val (point w) + (n.val : ℝ) ^ (3 / 5 : ℝ)
  obtain ⟨σ, A, hσ₁, hσ₂, hA, hmass⟩ :=
    corSavings_exists_fixed_cover n cover hcount (hpath w) (hpaths n.val (by exact_mod_cast hnN) w
      hw₁ hw₂)
  let αr := x ^ 3 / σ
  let H := κ * αr * n.val
  obtain ⟨hα, hα₁, htrial, herr, hcost, ha, hwindow, hprice⟩ := hnum σ hσ₁ hσ₂
  let α : Icc (0 : ℝ≥0) 1 := ⟨⟨αr, hα.le⟩, ⟨bot_le, by exact_mod_cast hα₁⟩⟩
  let B := C * (n.val / σ) * Real.log (C / η) + Real.log (2 * ((n.val : ℝ) + 1))
  have hsave : 2 * H ≤ ((v : ℝ) - u) * (θ * n.val * ((α.val : ℝ) * p) / 2) := by
    apply le_of_eq
    change 2 * (κ * αr * n.val) =
      ((v : ℝ) - u) * (θ * n.val * (αr * p) / 2)
    dsimp only [κ]
    ring
  have hthin := corSavings_thin_given_cover F P hP A α w v u hu₂.le
    (length := C₀ * n.val) (cost := τ) (H := 2 * H) (by exact mul_pos hα hp) htrial hsave
  have hprob : ENNReal.ofReal (Real.exp (-(B + Real.log 2))) ≤
      corThinLaw F A α (corFreeEvent 0 w (τ - 2 * H)) := by
    have hhalf : ENNReal.ofReal (Real.exp (-Real.log 2)) = (2 : ℝ≥0∞)⁻¹ := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_inv_of_pos]
      · norm_num
      · norm_num
    rw [neg_add, Real.exp_add, ENNReal.ofReal_mul (Real.exp_nonneg _), hhalf]
    exact (mul_le_mul' hmass le_rfl).trans hthin
  let B' := 2 * (B + Real.log 2) + (A.card : ℝ) * αr ^ 2
  have hbase := corSavings_undo_thinning F P hP A α _ (corFreeEvent_measurable 0 w _) hprob
  have hblock : ENNReal.ofReal (Real.exp (-B')) ≤ P (corFreeEvent 0 w (μ.val (point w) - H)) :=
    hbase.trans (measure_mono (corFreeEvent_mono _ _ (by dsimp only [τ]; linarith only [herr])))
  have hbudget' : μ.val (point w) + L + H / 2 ≤
      (n.val : ℝ) / (corRadius k z.val : ℝ) * μ.val (point z.val) + H := by
    linarith only [hwcost, hcost]
  have hrate := corSavings_rate_of_block hP μ k z n w hbudget' hblock hwclose
  have hfin : ∀ b < aMax, corRate P μ k z b < ⊤ := fun _ hb => ((hproperties k hk z).1 _ hb).2.1
  have hprice' : B' + Real.log 2 ≤ D * H / x := by
    have hh := mul_le_mul_of_nonneg_right hA (sq_nonneg αr)
    dsimp only [B', B]
    linarith only [hh, hprice]
  have hpos : 0 < (n.val : ℝ) := by exact_mod_cast n.pos
  have hrate' : corRate P μ k z (H / (2 * n.val)) ≤ ((d * (H / (2 * n.val) / 2) : ℝ) : EReal) := by
    refine hrate.trans (EReal.coe_le_coe_iff.mpr ?_)
    refine (div_le_div_of_nonneg_right hprice' hpos.le).trans_eq ?_
    dsimp only [x, K]
    field_simp
    ring
  have ht' : t ≤ H / (2 * n.val) / 2 := by
    rw [show H / (2 * n.val) / 2 = H / (4 * n.val) by ring]
    exact ht.trans (hwin.trans hwindow)
  exact corSavings_secants_of_endpoint P μ k z hfin (hproperties k hk z).2.2.1
    ha hd.1.le hs hst ht' hrate'

end FPPCurvature
