/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Approach
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Profile.Defs.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Band
import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Scales
import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Threshold
import LeanPool.FPPFluctuations.Curvature.Approach.Rate.Trials
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Uniform saving and conditional failure estimates for the approach change, pl:3864–3898. -/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace FPPCurvature

open CurvatureVariance FPPLattice

private theorem rate_trial_power {ε : ℝ} (hε : 0 < ε) (K J : ℕ) :
    (ENNReal.ofReal ε) ^ (K * J) = ENNReal.ofReal
      (Real.exp (-(-((J : ℝ) * Real.log ε) * K))) := by
  rw [← ENNReal.ofReal_pow hε.le]
  congr 1
  rw [show -(-((J : ℝ) * Real.log ε) * K) = ((K * J : ℕ) : ℝ) * Real.log ε by push_cast; ring,
    Real.exp_natCast_mul, Real.exp_log hε]

private theorem rate_trial_amplification {μ : PtNorm 1} {t s l c₁ B : ℝ} {K J : ℕ}
    (hQl : 0 ≤ scaleR μ l t) (hJ : 2 * B ≤ c₁ * Real.sqrt J)
    (hB : 0 ≤ B) (hQ : scaleR μ s t ≤ Real.sqrt J * scaleR μ l t) :
    2 * B * ((K : ℝ) * scaleR μ s t) ≤ (K * J : ℕ) * (c₁ * scaleR μ l t) := by
  have h₁ := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 2 * B * (K : ℝ) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right hJ
    (show 0 ≤ Real.sqrt J * ((K : ℝ) * scaleR μ l t) by positivity)
  calc 2 * B * ((K : ℝ) * scaleR μ s t)
    _ ≤ 2 * B * Real.sqrt J * ((K : ℝ) * scaleR μ l t) := by
      convert h₁ using 1 <;> ring
    _ ≤ (c₁ * Real.sqrt J) * (Real.sqrt J * ((K : ℝ) * scaleR μ l t)) := by
      convert h₂ using 1
      ring
    _ = _ := by
      push_cast
      rw [show (c₁ * √(J : ℝ)) * (√(J : ℝ) * ((K : ℝ) * scaleR μ l t)) =
        c₁ * (√(J : ℝ)) ^ 2 * ((K : ℝ) * scaleR μ l t) by ring, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

private theorem rate_long_cost {μ : PtNorm 1} {t r s c B₁ D K A : ℝ}
    (hc : 0 ≤ c) (hQ : 0 < scaleR μ s t)
    (hwidth : D * K * scaleW μ s t ≤ scaleW μ r t)
    (hD : 18 * B₁ ≤ c * D) (hA : A ≤ B₁ * (K * scaleR μ s t)) (hK : 0 ≤ K) :
    8 * B₁ * (K * scaleR μ s t) ≤ c * (scaleW μ r t / 2) / scaleR μ s t - A := by
  have hw := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hwidth (by norm_num : (0 : ℝ) ≤ 2)) hc) hQ.le
  have he : c * (D * K * scaleW μ s t / 2) / scaleR μ s t = (c * D / 2) * (K * scaleR μ s t) := by
    unfold scaleW
    field_simp
  rw [he] at hw
  have hh := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hD (by norm_num : (0 : ℝ) ≤ 2))
    (mul_nonneg hK hQ.le)
  linarith only [hw, hh, hA]

private theorem rate_exp_bound {c v C A : ℝ} {K : ℕ}
    (hlarge : A * (K : ℝ) ^ 2 * Real.exp (-(c * v * K)) ≤ Real.exp (-(c * v / 2 * K)))
    (hv : 3 * C ≤ c * v / 2) :
    ENNReal.ofReal (A * (K : ℝ) ^ 2 * Real.exp (-(c * v * K))) ≤
      ENNReal.ofReal (Real.exp (-(3 * C * K))) := by
  apply ENNReal.ofReal_le_ofReal (hlarge.trans (Real.exp_le_exp.mpr ?_))
  exact neg_le_neg (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _))

private theorem rate_failure_measure {P : Measure (Config 1)} [IsProbabilityMeasure P]
    (E A B : Set (Config 1)) {p η δ ξ : ℝ}
    (hδ : 0 ≤ δ) (hξ : 0 ≤ ξ) (hp : 0 ≤ p) (hp₁ : p ≤ 1) (hpf : p ≤ (P A).toReal)
    (hδp : δ ≤ p ^ 3) (hgrid : (P B).toReal ^ 2 ≤ η * (P A).toReal)
    (herr : 1250 * η + 3 * p ^ 2 ≤ ξ / 2)
    (hE : P E ≤ ENNReal.ofReal δ + (25 * P B + ENNReal.ofReal δ) ^ 2) :
    P E ≤ ENNReal.ofReal (ξ / 2) * P A := by
  have hA := ENNReal.ofReal_toReal (measure_ne_top P A)
  have hB := ENNReal.ofReal_toReal (measure_ne_top P B)
  rw [← hA]
  apply hE.trans
  rw [← hB, ← ENNReal.ofReal_ofNat (n := 25), ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 25),
    ← ENNReal.ofReal_add (by positivity) hδ, ← ENNReal.ofReal_pow (by positivity),
    ← ENNReal.ofReal_add hδ (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (approach_rate_mul_error_bound ENNReal.toReal_nonneg hp hpf hp₁
    hδ hδp hgrid herr)

private theorem approach_rate_eventual_window {g : ℝ} (hg : 0 < g) :
    ∃ kw : ℕ, ∀ k ≥ kw, 2 ≤ g * (((k : ℝ) ^ 19) ^ (1 / 4 : ℝ)) := by
  have hlim : Tendsto (fun k : ℕ => g * (((k : ℝ) ^ 19) ^ (1 / 4 : ℝ))) atTop atTop := by
    have hk := (tendsto_rpow_atTop (show (0 : ℝ) < (19 : ℕ) by norm_num)).comp
      tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, Real.rpow_natCast] using
      ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp hk).const_mul_atTop hg
  exact eventually_atTop.mp (hlim.eventually_ge_atTop 2)

private theorem approach_rate_scaled_threshold {M₀ Qr g T a : ℝ} (hQr : 0 ≤ Qr) (ha : 0 ≤ a)
    (h : 2 * M₀ ≤ a * g) (hgain : g * Qr ≤ T) : 2 * M₀ * Qr ≤ a * T :=
  (mul_le_mul_of_nonneg_right h hQr).trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hgain ha)

private theorem approach_rate_trial_scope (μ : PtNorm 1) {l s t C₁ D K : ℝ}
    (hl : 0 < l) (hls : l ≤ s) (hDC : C₁ ≤ D) (hD : 0 < D) (hK : 1 ≤ K)
    {W : ℝ} (hW : D * K * scaleW μ s t ≤ W) :
    C₁ * scaleW μ l t ≤ W := by
  have hQ := (FPPLattice.Provider.scaleR_spec μ hl t).1
  have hWs : scaleW μ l t ≤ scaleW μ s t :=
    pow_le_pow_left₀ hQ.le (scaleR_mono μ hl hls t) 2
  have hC := hDC.trans (le_mul_of_one_le_right hD.le hK)
  exact (mul_le_mul hC hWs (scaleW_pos μ hl t).le (by positivity)).trans hW

private theorem approach_rate_window_width (μ : PtNorm 1) {L ρ : ℕ} {g t : ℝ}
    (hg : 0 ≤ g) (hρ : 1 ≤ ρ) (hl : 2 ≤ g * (L : ℝ) ^ (1 / 4 : ℝ))
    (hq : g * ((ρ : ℝ) * L) ^ (1 / 4 : ℝ) ≤ scaleR μ ((ρ : ℝ) * L) t) :
    4 ≤ scaleW μ ((ρ : ℝ) * L) t := by
  have hL : (L : ℝ) ≤ (ρ : ℝ) * L :=
    le_mul_of_one_le_left (Nat.cast_nonneg L) (by exact_mod_cast hρ)
  have hpow := Real.rpow_le_rpow (Nat.cast_nonneg L) hL (by norm_num : 0 ≤ (1 / 4 : ℝ))
  have hq' := hl.trans ((mul_le_mul_of_nonneg_left hpow hg).trans hq)
  exact (by norm_num : (4 : ℝ) = 2 ^ 2) ▸ pow_le_pow_left₀ (by norm_num) hq' 2

private theorem approach_rate_block_controls (μ : PtNorm 1)
    {L ρ m J K : ℕ} {t c C v D B₁ : ℝ} (hrpos : 0 < (ρ : ℝ) * L)
    (hDpos : 0 < D) (hKpos : 0 < (K : ℝ)) (hK : 1 ≤ K) (hJ : 1 ≤ J)
    (hB₁ : 0 < B₁) (hDB : 18 * B₁ ≤ c * D) (hB₁C : C * v ≤ B₁)
    (hc : 0 < c) (hm : 1 ≤ m) (hhalf : Real.sqrt ((K : ℝ) / D) ≤
      2 * Real.sqrt ((K : ℝ) / (2 * D))) :
    let b := K * J * m
    let s := (m * J : ℕ) * (L : ℝ)
    let r := (ρ : ℝ) * L
    let Q := scaleR μ s t
    let Qr := scaleR μ r t
    let T₀ := K * Q
    let Hmax := B₁ * Real.sqrt ((K : ℝ) / D)
    1 ≤ s → 2 * (K : ℝ) * (m * J : ℕ) ≤ ρ →
    D * (K : ℝ) * scaleW μ s t ≤ scaleW μ r t →
    scaleW μ r t ≤ 2 * D * (K : ℝ) * scaleW μ s t →
    0 < Q ∧ 0 < T₀ ∧ 1 ≤ b ∧ 2 * b ≤ ρ ∧ (b : ℝ) * L = K * s ∧
      Real.sqrt ((K : ℝ) / (2 * D)) * Qr ≤ T₀ ∧ B₁ * T₀ ≤ Hmax * Qr ∧
      Hmax * Qr ≤ 2 * B₁ * T₀ ∧ 8 * B₁ * T₀ ≤ c * (scaleW μ r t / 2) / Q - C * v * T₀ ∧
      0 < c * (scaleW μ r t / 2) / Q - C * v * T₀ := by
  intro b s r Q Qr T₀ Hmax hs hband hWlo hWhi
  have hQr : 0 < Qr := (FPPLattice.Provider.scaleR_spec μ hrpos t).1
  have hspos : 0 < s := zero_lt_one.trans_le hs
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hspos t).1
  have hTpos : 0 < T₀ := mul_pos hKpos hQ
  have hb₁ : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hJ) hm
  have hb₂ : 2 * b ≤ ρ := by
    have hb' : (2 : ℝ) * b ≤ ρ := by
      dsimp only [b] at hband ⊢
      push_cast at hband ⊢
      linarith only [hband]
    exact_mod_cast hb'
  have hlen : (b : ℝ) * L = K * s := by
    dsimp only [b, s]
    push_cast
    ring
  obtain ⟨hgain₁, hgain₂⟩ := approach_gain_bounds μ t hrpos hspos hDpos hKpos hWlo hWhi
  change Real.sqrt ((K : ℝ) / (2 * D)) * Qr ≤ T₀ at hgain₁
  change T₀ ≤ Real.sqrt ((K : ℝ) / D) * Qr at hgain₂
  have hHlo : B₁ * T₀ ≤ Hmax * Qr := by
    simpa only [Hmax, mul_assoc] using mul_le_mul_of_nonneg_left hgain₂ hB₁.le
  have hHhi : Hmax * Qr ≤ 2 * B₁ * T₀ := by
    calc
      Hmax * Qr = B₁ * (Real.sqrt ((K : ℝ) / D) * Qr) := by
        dsimp only [Hmax]
        rw [mul_assoc]
      _ ≤ B₁ * ((2 * Real.sqrt ((K : ℝ) / (2 * D))) * Qr) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hhalf hQr.le) hB₁.le
      _ = 2 * B₁ * (Real.sqrt ((K : ℝ) / (2 * D)) * Qr) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hgain₁ (by positivity)
  have hT : T₀ = K * Q := rfl
  have hwidthCost : 8 * B₁ * T₀ ≤ c * (scaleW μ r t / 2) / Q - C * v * T₀ := by
    rw [hT]
    exact rate_long_cost hc.le hQ hWlo hDB (mul_le_mul_of_nonneg_right hB₁C hTpos.le) hKpos.le
  have hspan_pos : 0 < c * (scaleW μ r t / 2) / Q - C * v * T₀ :=
    (show 0 < 8 * B₁ * T₀ by positivity).trans_le hwidthCost
  exact ⟨hQ, hTpos, hb₁, hb₂, hlen, hgain₁, hHlo, hHhi, hwidthCost, hspan_pos⟩

private theorem approach_rate_bad_witness_bound {F : Measure ℝ≥0} [IsProbabilityMeasure F]
    {P : Measure (Config 1)} (hP : IsIIDWeights P F) (μ : PtNorm 1)
    {L ρ b : ℕ} {t c Q A h Hmax M₀ lo δ : ℝ} (κ y : ℤ) (hL : 1 ≤ L)
    (hc : 0 ≤ c) (hQ : 0 < Q) (hlo : 0 ≤ lo) (hW : 4 ≤ scaleW μ ((ρ : ℝ) * L) t)
    (hspan_pos : 0 < c * (scaleW μ ((ρ : ℝ) * L) t / 2) / Q - A)
    (hcost : A ≤ Hmax * scaleR μ ((ρ : ℝ) * L) t)
    (hspan : 4 * Hmax * scaleR μ ((ρ : ℝ) * L) t ≤
      c * (scaleW μ ((ρ : ℝ) * L) t / 2) / Q - A)
    (hsav : lo < h - M₀ * scaleR μ ((ρ : ℝ) * L) t)
    (hbad : P (approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q A) ≤
      ENNReal.ofReal δ) :
    let S := segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 1) h
    let E := S ∩ {ω | ¬ MakeGood μ t L ρ b κ y h Hmax M₀ ω}
    let B := segmentSavingEvent μ t L 0 b (bandRegion μ t L ρ b 0 0 1) lo
    P E ≤ ENNReal.ofReal δ + (25 * P B + ENNReal.ofReal δ) ^ 2 := by
  intro S E B
  have hup : P (segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 3) lo) ≤
      25 * P B + ENNReal.ofReal δ :=
    (measure_segmentSavingEvent_wider_band_le hP μ t hL κ y hc hQ hlo hW hspan_pos).trans
      (add_le_add le_rfl hbad)
  have hSB := approach_makeGood_failure_subset μ t L ρ b κ y (h := h) (M₀ := M₀)
    hc hQ hW hcost hspan
  apply (measure_mono hSB).trans ((measure_union_le _ _).trans ?_)
  apply add_le_add hbad
  have hd := measure_disjointSegmentSavingEvent_le hP μ t L κ (κ + b)
    (bandRegion μ t L ρ b κ y 3) hsav
  exact hd.trans (pow_le_pow_left hup 2)

private theorem approach_rate_grid_estimates {K N : ℕ} {CB γ B B₁ Hmax M₀ T₀ Qr : ℝ}
    (hKpos : 0 < (K : ℝ)) (hγ : 0 < γ) (hNgrid : CB ≤ (N : ℝ) * (γ / 2))
    (hMpos : 0 < M₀) (hQr : 0 < Qr) (hTpos : 0 < T₀) (hB₁B : 2 * B ≤ B₁)
    (hHlo : B₁ * T₀ ≤ Hmax * Qr)
    (f : ℕ → ℝ) (hLo : ∀ i ≤ N, Real.exp (-(CB * K)) ≤ f i)
    (hUp : ∀ i, f i ≤ Real.exp (-(γ * K))) :
    let η := Real.exp (-(γ * (K : ℝ) / 2))
    let θ := B / N
    let a (i : ℕ) := B + (i : ℝ) * θ
    let index := Nat.findGreatest (fun i => i < N ∧ f i ^ 2 ≤ η * f (i + 1)) N
    let h := a (index + 1) * T₀
    (∀ i, B ≤ a i) → (∀ i ≤ N, a i ≤ 2 * B) →
    2 * M₀ * Qr ≤ θ * T₀ → 2 * M₀ * Qr ≤ B * T₀ →
    index < N ∧ f index ^ 2 ≤ η * f (index + 1) ∧
    a index * T₀ < h - M₀ * Qr ∧ 2 * M₀ * Qr ≤ h ∧ h ≤ Hmax * Qr := by
  classical
  intro η θ a index h haLo haHi hθQ hBQ
  obtain ⟨i₀, hi₀, hiGrid⟩ := approach_rate_log_grid hKpos hγ hNgrid
    f hLo (fun i _ => hUp i)
  have hiSpec : index < N ∧
      f index ^ 2 ≤
        η * f (index + 1) :=
    Nat.findGreatest_spec (P := fun j => j < N ∧ f j ^ 2 ≤
      η * f (j + 1)) hi₀.le ⟨hi₀, hiGrid⟩
  -- The extra margin makes the BK witnesses strict even when the law has atoms.
  have hsav : a index * T₀ < h - M₀ * Qr := by
    have he : h = a index * T₀ + θ * T₀ := by
      change a (index + 1) * T₀ = _
      dsimp only [a]
      push_cast
      ring
    rw [he]
    linarith only [hθQ, mul_pos hMpos hQr]
  have hheightLo : 2 * M₀ * Qr ≤ h := by
    calc 2 * M₀ * Qr
      _ ≤ B * T₀ := hBQ
      _ ≤ h := mul_le_mul_of_nonneg_right (haLo (index + 1)) hTpos.le
  have hheightHi : h ≤ Hmax * Qr :=
    (mul_le_mul_of_nonneg_right ((haHi (index + 1) hiSpec.1).trans hB₁B) hTpos.le).trans hHlo
  exact ⟨hiSpec.1, hiSpec.2, hsav, hheightLo, hheightHi⟩

private theorem approach_rate_choose_parameters {c C c₁ C₁ M₀ ξ : ℝ}
    (hc : 0 < c) (hC : 0 < C) (hc₁ : 0 < c₁) (hM : 1 ≤ M₀) (hξ : 0 < ξ) :
    let B := C + 2
    ∃ J : ℕ, 1 ≤ J ∧ 2 * B ≤ c₁ * Real.sqrt J ∧
    let ε := min (1 / 2 : ℝ) c₁
    let CB := -((J : ℝ) * Real.log ε)
    let γ := c / 2
    ∃ N : ℕ, 1 ≤ N ∧ CB ≤ (N : ℝ) * (γ / 2) ∧
    let θ := B / N
    let v := max 1 (6 * CB / c)
    let B₁ := max (2 * B) (C * v)
    let D := max 2 (max C₁ (18 * B₁ / c))
    let A := C * (1 + 12 * D)
    ∃ K : ℕ, 1 ≤ K ∧ 0 < CB ∧ 0 < θ ∧ 0 < B₁ ∧ 2 ≤ D ∧
      18 * B₁ ≤ c * D ∧
      2 * M₀ ≤ B * Real.sqrt ((K : ℝ) / (2 * D)) ∧
      2 * M₀ ≤ θ * Real.sqrt ((K : ℝ) / (2 * D)) ∧
      Real.sqrt ((K : ℝ) / D) ≤ 2 * Real.sqrt ((K : ℝ) / (2 * D)) ∧
      (let pmin := Real.exp (-(CB * (K : ℝ)))
       let η := Real.exp (-(γ * (K : ℝ) / 2))
       1250 * η + 3 * pmin ^ 2 ≤ ξ / 2) ∧
      A * (K : ℝ) ^ 2 * Real.exp (-(c * K)) ≤ Real.exp (-(γ * K)) ∧
      ENNReal.ofReal (A * (K : ℝ) ^ 2 * Real.exp (-(c * v * K))) ≤
        ENNReal.ofReal (Real.exp (-(3 * CB * K))) := by
  intro B
  -- The narrow-band upper estimate uses the span bound at v = 1.
  have hB : 0 < B := by dsimp only [B]; positivity
  obtain ⟨J₀, hJ₀⟩ := exists_nat_ge ((2 * B / c₁) ^ 2)
  let J := max 1 J₀
  have hJ : 1 ≤ J := le_max_left _ _
  have hJgain : 2 * B ≤ c₁ * Real.sqrt J := by
    have hj : ((2 * B / c₁) ^ 2) ≤ (J : ℝ) :=
      hJ₀.trans (by exact_mod_cast le_max_right 1 J₀)
    have h := Real.sqrt_le_sqrt hj
    rw [Real.sqrt_sq (by positivity)] at h
    have hl := (div_le_iff₀ hc₁).mp h
    simpa only [mul_comm] using hl
  let ε := min (1 / 2 : ℝ) c₁
  have hε : 0 < ε := lt_min (by norm_num) hc₁
  have hε₁ : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  -- The lower probability is ε^(KJ), so its exponential rate is independent of D.
  let CB := -((J : ℝ) * Real.log ε)
  have hCB : 0 < CB := neg_pos.mpr (mul_neg_of_pos_of_neg
    (by exact_mod_cast (show 0 < J by omega)) (Real.log_neg hε hε₁))
  let γ := c / 2
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_ge (CB / (γ / 2))
  let N := max 1 N₀
  have hN : 1 ≤ N := le_max_left _ _
  have hNgrid : CB ≤ (N : ℝ) * (γ / 2) :=
    (div_le_iff₀ (by positivity : 0 < γ / 2)).mp (hN₀.trans (by exact_mod_cast le_max_right 1 N₀))
  let θ := B / N
  have hθ : 0 < θ := div_pos hB (by exact_mod_cast (show 0 < N by omega))
  let v := max 1 (6 * CB / c)
  have hv : 1 ≤ v := le_max_left _ _
  have hvpos : 0 < v := zero_lt_one.trans_le hv
  have hvCB : 3 * CB ≤ c * v / 2 := by
    have hh := (div_le_iff₀ hc).mp (le_max_right 1 (6 * CB / c))
    change 6 * CB ≤ v * c at hh
    linarith only [hh, mul_comm c v]
  let B₁ := max (2 * B) (C * v)
  have hB₁ : 0 < B₁ := (show 0 < 2 * B by positivity).trans_le (le_max_left _ _)
  let D := max 2 (max C₁ (18 * B₁ / c))
  have hD : 2 ≤ D := le_max_left _ _
  have hDpos : 0 < D := (by norm_num : (0 : ℝ) < 2).trans_le hD
  have hDB : 18 * B₁ ≤ c * D := by
    have hh : 18 * B₁ / c ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    simpa only [mul_comm] using (div_le_iff₀ hc).mp hh
  let A := C * (1 + 12 * D)
  obtain ⟨Ka, hKa⟩ := approach_rate_exp_absorb (A := A) hc
  obtain ⟨Kb, hKb⟩ := approach_rate_exp_absorb (A := A) (mul_pos hc hvpos)
  obtain ⟨Kc, hKc⟩ := approach_rate_errors_eventually hCB hγ hξ
  let qmin := 2 * M₀ / θ + 2 * M₀ / B + 1
  have hMpos : 0 < M₀ := zero_lt_one.trans_le hM
  have hqmin : 0 < qmin := by dsimp only [qmin]; positivity
  obtain ⟨Kd, hKd⟩ := exists_nat_ge (2 * D * qmin ^ 2)
  let K := max 1 (max Ka (max Kb (max Kc Kd)))
  have hK : 1 ≤ K := le_max_left _ _
  have hgmin : qmin ≤ Real.sqrt ((K : ℝ) / (2 * D)) := by
    have hk : 2 * D * qmin ^ 2 ≤ (K : ℝ) := hKd.trans (by
      have hk : Kd ≤ K := by dsimp only [K]; omega
      exact_mod_cast hk)
    have hsqrt := Real.sqrt_le_sqrt ((le_div_iff₀ (by positivity : 0 < 2 * D)).mpr
      (by simpa only [mul_comm] using hk))
    simpa only [Real.sqrt_sq hqmin.le] using hsqrt
  have hgB : 2 * M₀ ≤ B * Real.sqrt ((K : ℝ) / (2 * D)) := by
    have hq : 2 * M₀ / B ≤ qmin := by
      have h := div_nonneg (show 0 ≤ 2 * M₀ by positivity) hθ.le
      dsimp only [qmin]
      linarith only [h]
    simpa only [mul_comm] using (div_le_iff₀ hB).mp (hq.trans hgmin)
  have hgθ : 2 * M₀ ≤ θ * Real.sqrt ((K : ℝ) / (2 * D)) := by
    have hq : 2 * M₀ / θ ≤ qmin := by
      have h := div_nonneg (show 0 ≤ 2 * M₀ by positivity) hB.le
      dsimp only [qmin]
      linarith only [h]
    simpa only [mul_comm] using (div_le_iff₀ hθ).mp (hq.trans hgmin)
  have hhalf : Real.sqrt ((K : ℝ) / D) ≤ 2 * Real.sqrt ((K : ℝ) / (2 * D)) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have he : (2 : ℝ) ^ 2 * ((K : ℝ) / (2 * D)) = 2 * (K / D) := by field_simp
    rw [he]
    have hn : 0 ≤ (K : ℝ) / D := by positivity
    linarith only [hn]
  let pmin := Real.exp (-(CB * (K : ℝ)))
  let η := Real.exp (-(γ * (K : ℝ) / 2))
  have herr : 1250 * η + 3 * pmin ^ 2 ≤ ξ / 2 := by
    dsimp only [η, pmin]
    rw [← Real.exp_natCast_mul]
    have he : (2 : ℕ) * (-(CB * (K : ℝ))) = -(2 * CB * K) := by push_cast; ring
    rw [he]
    exact hKc K (by dsimp only [K]; omega)
  have hsmall : A * (K : ℝ) ^ 2 * Real.exp (-(c * K)) ≤ Real.exp (-(γ * K)) :=
    hKa K (by dsimp only [K]; omega)
  have hlarge := rate_exp_bound (hKb K (by dsimp only [K]; omega)) hvCB
  exact ⟨J, hJ, hJgain, N, hN, hNgrid, K, hK, hCB, hθ, hB₁, hD, hDB,
    hgB, hgθ, hhalf, herr, hsmall, hlarge⟩

/-- The statement assumed as `h_layered_trial_of_useful` in `approach_rate_of_useful_of_inputs`.
-/
private abbrev LayeredTrialOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ m : ℕ, 1 ≤ m → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (κ : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite (k ^ 19) κ y₀)| ≤ 1 →
        |lineOffset t h (cutSite (k ^ 19) (κ + m) y₁)| ≤ 1 →
        ENNReal.ofReal c₁ ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (m * k ^ 19 : ℕ) t) ∧
          ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (m * k ^ 19 : ℕ) t}

/-- The statement assumed as `h_region_reducedCost_span_of_useful` in
`approach_rate_of_useful_of_inputs`. -/
private abbrev RegionReducedCostSpanOfUsefulInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
      ∀ k D v : ℝ, 1 ≤ k → 1 ≤ D → 1 ≤ v → ∀ a b : ℝ,
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          (∀ z ∈ π.support, a ≤ z.1 ∧ (z.1 : ℝ) ≤ a + k * s ∧
            b ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ b + D * k * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * transverseSpan t π / scaleR μ s t - C * v * k * scaleR μ s t} ≤
        ENNReal.ofReal (C * (1 + D) * k ^ 2 * Real.exp (-(c * v * k)))

/-- The statement assumed as `h_scaleR_growth` in `approach_rate_of_useful_of_inputs`. -/
private abbrev ScaleRGrowthInput : Prop :=
    ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t

/-- The conclusion of `approach_rate_of_useful_of_inputs`. -/
private abbrev ApproachRateOfUsefulOfInputsConclusion (P : Measure (Config 1))
    (μ : PtNorm 1) : Prop :=
    ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
    ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ),
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
      2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
      hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
      ∀ κ y : ℤ,
        ENNReal.ofReal CF⁻¹ ≤ P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∧
        P ({ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
            IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
            hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∩
          {ω | ¬ MakeGood μ t (k ^ 19) ρ (b k t ρ) κ y (hgt k t ρ) Hmax M₀ ω}) ≤
        ENNReal.ofReal (ξ / 2) * P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π}

private theorem approach_rate_of_useful_of_inputs_core_part1 (F : Measure ℝ≥0)
    [IsProbabilityMeasure F] (P : Measure (Config (1 : ℕ))) [IsProbabilityMeasure P]
    (hP : IsIIDWeights P F) (μ : PtNorm (1 : ℕ)) (M₀ ξ : ℝ) (hξ : (0 : ℝ) < ξ) (c₁ C₁ : ℝ)
    (_hc₁ : (0 : ℝ) < c₁) (kt : ℕ)
    (_htrial : ∀ (k : ℕ), kt ≤ k → ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (m : ℕ), (1 : ℕ) ≤ m → (↑(m * k
        ^ (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ) → ∀ (κ : ℤ) (h : ℝ) (y₀ y₁
        : ℤ), |lineOffset t h (cutSite (k ^ (19 : ℕ)) κ y₀)| ≤ (1 : ℝ) → |lineOffset t h (cutSite
        (k ^ (19 : ℕ)) (κ + (↑m : ℤ)) y₁)| ≤ (1 : ℝ) → ENNReal.ofReal c₁ ≤ (P : Set (Config (1 :
        ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (π : (latticeGraph (1 : ℕ)).Walk (cutSite (k ^ (19 :
        ℕ)) κ y₀) (cutSite (k ^ (19 : ℕ)) (κ + (↑m : ℤ)) y₁)), IsLayeredWalk (k ^ (19 : ℕ)) κ (κ +
        (↑m : ℤ)) π ∧ reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (↑(m * k ^ (19
        : ℕ)) : ℝ) t) ∧ ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (↑(m * k ^ (19 : ℕ)) :
        ℝ) t}) (c C : ℝ) (hc : (0 : ℝ) < c) (_hC : (0 : ℝ) < C)
    (_hregional : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (s : ℝ), (1 : ℝ) ≤ s → ∀ (k D v : ℝ), (1 : ℝ) ≤
        k → (1 : ℝ) ≤ D → (1 : ℝ) ≤ v → ∀ (a b : ℝ), (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config
        (1 : ℕ) | ∃ (x : Vertex (1 : ℕ)) (y : Vertex (1 : ℕ)) (π : (latticeGraph (1 : ℕ)).Walk x
        y), (∀ z ∈ π.support, a ≤ (↑z.1 : ℝ) ∧ (↑z.1 : ℝ) ≤ a + k * s ∧ b ≤ lineOffset t (0 : ℝ) z
        ∧ lineOffset t (0 : ℝ) z ≤ b + D * k * scaleW μ s t) ∧ reducedCost μ t (deriv (slopeCost
        μ) t) ω π < c * transverseSpan t π / scaleR μ s t - C * v * k * scaleR μ s t} ≤
        ENNReal.ofReal (C * ((1 : ℝ) + D) * k ^ (2 : ℕ) * Real.exp (-(c * v * k)))) (g : ℝ)
    (_hg : (0 : ℝ) < g)
    (_hgrowth : ∀ (t : ℝ), |t| ≤ (5 / 4 : ℝ) → ∀ (r s : ℝ), (1 : ℝ) ≤ r → r ≤ s → g * (s / r) ^ (1
        / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧ scaleR μ s t ≤ √(s / r) * scaleR μ r t ∧ g * s ^
        (1 / 4 : ℝ) ≤ scaleR μ s t) :
    let B : ℝ := C + (2 : ℝ)
    ∀ (J : ℕ) (_hJ : (1 : ℕ) ≤ J) (_hJgain : (2 : ℝ) * (C + (2 : ℝ)) ≤ c₁ * √(↑J : ℝ)) (N : ℕ)
      (_hN : (1 : ℕ) ≤ N) (K : ℕ) (_hK : (1 : ℕ) ≤ K)
      (_hCB : (0 : ℝ) < -((↑J : ℝ) * Real.log (min (1 / 2 : ℝ) c₁)))
      (_hθ : (0 : ℝ) < (C + (2 : ℝ)) / (↑N : ℝ))
      (_hD : (2 : ℝ) ≤ max (2 : ℝ) (max C₁ ((18 : ℝ) * max ((2 : ℝ) * (C + (2 : ℝ))) (C * max (1 :
          ℝ) ((6 : ℝ) * -((↑J : ℝ) * Real.log (min (1 / 2 : ℝ) c₁)) / c)) / c)))
      (_herr :
          have pmin := Real.exp (-(-((↑J : ℝ) * Real.log (min (1 / 2 : ℝ) c₁)) * (↑K : ℝ)));
          have η := Real.exp (-(c / (2 : ℝ) * (↑K : ℝ) / (2 : ℝ)));
          (1250 : ℝ) * η + (3 : ℝ) * pmin ^ (2 : ℕ) ≤ ξ / (2 : ℝ))
      (_hlarge : ENNReal.ofReal (C * ((1 : ℝ) + (12 : ℝ) * max (2 : ℝ) (max C₁ ((18 : ℝ) * max ((2
          : ℝ) * (C + (2 : ℝ))) (C * max (1 : ℝ) ((6 : ℝ) * -((↑J : ℝ) * Real.log (min (1 / 2 : ℝ)
          c₁)) / c)) / c))) * (↑K : ℝ) ^ (2 : ℕ) * Real.exp (-(c * max (1 : ℝ) ((6 : ℝ) * -((↑J :
          ℝ) * Real.log (min (1 / 2 : ℝ) c₁)) / c) * (↑K : ℝ)))) ≤ ENNReal.ofReal (Real.exp (-((3
          : ℝ) * -((↑J : ℝ) * Real.log (min (1 / 2 : ℝ) c₁)) * (↑K : ℝ))))) (_hB : (0 : ℝ) < B),
    let ε : ℝ := min (1 / 2 : ℝ) c₁
    ∀ (_hε : (0 : ℝ) < ε) (_hεc : ε ≤ c₁),
    let CB : ℝ := -((↑J : ℝ) * Real.log ε)
    let γ : ℝ := c / (2 : ℝ)
    let θ : ℝ := B / (↑N : ℝ)
    let v : ℝ := max (1 : ℝ) ((6 : ℝ) * CB / c)
    ∀ (_hv : (1 : ℝ) ≤ v),
    let B₁ : ℝ := max ((2 : ℝ) * B) (C * v)
    ∀ (_hB₁C : C * v ≤ B₁),
    let D : ℝ := max (2 : ℝ) (max C₁ ((18 : ℝ) * B₁ / c))
    ∀ (_hDpos : (0 : ℝ) < D) (_hDC : C₁ ≤ D),
    let A : ℝ := C * ((1 : ℝ) + (12 : ℝ) * D)
    ∀ (_hKreal : (1 : ℝ) ≤ (↑K : ℝ)),
    let Hmax : ℝ := B₁ * √((↑K : ℝ) / D)
    let pmin : ℝ := Real.exp (-(CB * (↑K : ℝ)))
    let δ : ℝ := Real.exp (-((3 : ℝ) * CB * (↑K : ℝ)))
    let η : ℝ := Real.exp (-(γ * (↑K : ℝ) / (2 : ℝ)))
    ∀ (_hpmin : (0 : ℝ) < pmin) (_hpmin₁ : pmin ≤ (1 : ℝ)) (_hδeq : δ = pmin ^ (3 : ℕ)) (ρ₀ : ℕ)
      (kw : ℕ) (_hkw : ∀ k ≥ kw, (2 : ℝ) ≤ g * ((↑k : ℝ) ^ (19 : ℕ)) ^ (1 / 4 : ℝ)),
    let k₀ : ℕ := max (1 : ℕ) (max kt kw)
    let ρmin : ℕ := max (1 : ℕ) ρ₀
    let M : ℕ → ℝ → ℕ → ℕ := fun (k : ℕ) (t : ℝ) (ρ : ℕ) ↦ approachTrialBlockCount μ t (k ^ (19 :
        ℕ)) ρ J D (↑K : ℝ)
    let band : ℕ → ℝ → ℕ → ℕ := fun (k : ℕ) (t : ℝ) (ρ : ℕ) ↦ K * J * M k t ρ
    let T : ℕ → ℝ → ℕ → ℝ := fun (k : ℕ) (t : ℝ) (ρ : ℕ) ↦ (↑K : ℝ) * scaleR μ ((↑(M k t ρ * J) :
        ℝ) * (↑(k ^ (19 : ℕ)) : ℝ)) t
    let a : ℕ → ℝ := fun (i : ℕ) ↦ B + (↑i : ℝ) * θ
    let saving : ℕ → ℝ → ℕ → ℕ → Set (Config (1 : ℕ)) := fun (k : ℕ) (t : ℝ) (ρ i : ℕ) ↦
        segmentSavingEvent μ t (k ^ (19 : ℕ)) (0 : ℤ) (↑(band k t ρ) : ℤ) (bandRegion μ t (k ^ (19
        : ℕ)) ρ (band k t ρ) (0 : ℤ) (0 : ℤ) (1 : ℝ)) (a i * T k t ρ)
    let index : ℕ → ℝ → ℕ → ℕ := fun (k : ℕ) (t : ℝ) (ρ : ℕ) ↦ Nat.findGreatest (fun (i : ℕ) ↦ i <
        N ∧ ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ i)).toReal ^ (2 : ℕ) ≤ η * ((P : Set
        (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ (i + (1 : ℕ)))).toReal) N
    let height : ℕ → ℝ → ℕ → ℝ := fun (k : ℕ) (t : ℝ) (ρ : ℕ) ↦ a (index k t ρ + (1 : ℕ)) * T k t
        ρ
    ∀ (k : ℕ) (_hk : k₀ ≤ k) (t : ℝ) (_ht : |t| ≤ (5 / 4 : ℝ)) (ρ : ℕ) (_hρ : ρmin ≤ ρ)
      (_hrCap : (↑(ρ * k ^ (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ)),
    let L : ℕ := k ^ (19 : ℕ)
    let m : ℕ := M k t ρ
    let b : ℕ := band k t ρ
    let s : ℝ := (↑(m * J) : ℝ) * (↑L : ℝ)
    let l : ℝ := (↑m : ℝ) * (↑L : ℝ)
    let r : ℝ := (↑ρ : ℝ) * (↑L : ℝ)
    let Q : ℝ := scaleR μ s t
    let Qr : ℝ := scaleR μ r t
    let T₀ : ℝ := T k t ρ
    ∀ (_hk₁ : (1 : ℕ) ≤ k) (_hL : (1 : ℕ) ≤ L) (_hLpos : (0 : ℝ) < (↑L : ℝ)) (_hρ₁ : (1 : ℕ) ≤ ρ)
      (_hr₁ : (1 : ℝ) ≤ r) (_hrpos : (0 : ℝ) < r) (_hT : T₀ = (↑K : ℝ) * Q)
      (_hW : (4 : ℝ) ≤ scaleW μ r t) (_hm : (1 : ℕ) ≤ m) (_hs : (1 : ℝ) ≤ s)
      (_hWlo : D * (↑K : ℝ) * scaleW μ s t ≤ scaleW μ r t)
      (_hWhi : scaleW μ r t ≤ (2 : ℝ) * D * (↑K : ℝ) * scaleW μ s t)
      (_hQ : (0 : ℝ) < scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t)
      (_hTpos : (0 : ℝ) < (↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t)
      (_hb₂ : (2 : ℕ) * (K * J * m) ≤ ρ)
      (_hlen : (↑(K * J * m) : ℝ) * (↑L : ℝ) = (↑K : ℝ) * ((↑(m * J) : ℝ) * (↑L : ℝ)))
      (_hHlo : max ((2 : ℝ) * (C + (2 : ℝ))) (C * max (1 : ℝ) ((6 : ℝ) * -((↑J : ℝ) * Real.log
          (min (1 / 2 : ℝ) c₁)) / c)) * ((↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t) ≤ max
          ((2 : ℝ) * (C + (2 : ℝ))) (C * max (1 : ℝ) ((6 : ℝ) * -((↑J : ℝ) * Real.log (min (1 / 2
          : ℝ) c₁)) / c)) * √((↑K : ℝ) / D) * scaleR μ ((↑ρ : ℝ) * (↑L : ℝ)) t)
      (_hHhi : max ((2 : ℝ) * (C + (2 : ℝ))) (C * max (1 : ℝ) ((6 : ℝ) * -((↑J : ℝ) * Real.log
          (min (1 / 2 : ℝ) c₁)) / c)) * √((↑K : ℝ) / D) * scaleR μ ((↑ρ : ℝ) * (↑L : ℝ)) t ≤ (2 :
          ℝ) * max ((2 : ℝ) * (C + (2 : ℝ))) (C * max (1 : ℝ) ((6 : ℝ) * -((↑J : ℝ) * Real.log
          (min (1 / 2 : ℝ) c₁)) / c)) * ((↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t))
      (_hwidthCost : (8 : ℝ) * max ((2 : ℝ) * (C + (2 : ℝ))) (C * max (1 : ℝ) ((6 : ℝ) * -((↑J :
          ℝ) * Real.log (min (1 / 2 : ℝ) c₁)) / c)) * ((↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L :
          ℝ)) t) ≤ c * (scaleW μ ((↑ρ : ℝ) * (↑L : ℝ)) t / (2 : ℝ)) / scaleR μ ((↑(m * J) : ℝ) *
          (↑L : ℝ)) t - C * v * ((↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t))
      (_hspan_pos : (0 : ℝ) < c * (scaleW μ ((↑ρ : ℝ) * (↑L : ℝ)) t / (2 : ℝ)) / scaleR μ ((↑(m *
          J) : ℝ) * (↑L : ℝ)) t - C * v * ((↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t))
      (_hBad : ∀ (κ y : ℤ) (v' : ℝ), (1 : ℝ) ≤ v' → (P : Set (Config (1 : ℕ)) → ℝ≥0∞)
          (approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y (3 : ℝ)) c Q (C * v' * T₀)) ≤
          ENNReal.ofReal (A * (↑K : ℝ) ^ (2 : ℕ) * Real.exp (-(c * v' * (↑K : ℝ)))))
      (_hBadLarge : ∀ (κ y : ℤ), (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (approachSpanBadEvent μ t
          (bandRegion μ t L ρ b κ y (3 : ℝ)) c Q (C * v * T₀)) ≤ ENNReal.ofReal δ)
      (_haLo : ∀ (i : ℕ), B ≤ a i) (_haHi : ∀ i ≤ N, a i ≤ (2 : ℝ) * B) (_hl₁ : (1 : ℝ) ≤ l)
      (_hlpos : (0 : ℝ) < l) (_hsForm : s = (↑J : ℝ) * l) (_hls : l ≤ s) (_hlr : l ≤ r)
      (_hlCap : (↑(m * k ^ (19 : ℕ)) : ℝ) ≤ (4 : ℝ) * (↑(k ^ (20 : ℕ)) : ℝ) ^ (1.01 : ℝ))
      (_hWall : C₁ * scaleW μ l t ≤ scaleW μ r t) (_hQlratio : Q ≤ √(↑J : ℝ) * scaleR μ l t)
      (_hglue : (∀ (i : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite L i y₀)| ≤ (1 : ℝ) →
          |lineOffset t h (cutSite L (i + (↑m : ℤ)) y₁)| ≤ (1 : ℝ) → ENNReal.ofReal ε ≤ (P : Set
          (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃ (p : (latticeGraph (1 : ℕ)).Walk
          (cutSite L i y₀) (cutSite L (i + (↑m : ℤ)) y₁)), IsLayeredWalk L i (i + (↑m : ℤ)) p ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ -(c₁ * scaleR μ l t) ∧ ∀ v ∈ p.support,
          |lineOffset t h v| ≤ C₁ * scaleW μ l t}) → ENNReal.ofReal ε ^ (K * J) ≤ (P : Set (Config
          (1 : ℕ)) → ℝ≥0∞) (segmentSavingEvent μ t L (0 : ℤ) ((0 : ℤ) + (↑(K * J * m) : ℤ))
          (bandRegion μ t L ρ (K * J * m) (0 : ℤ) (0 : ℤ) (1 : ℝ)) ((↑(K * J) : ℝ) * (c₁ * scaleR
          μ l t))))
      (_hTrialBound : ENNReal.ofReal ε ^ (K * J) ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞)
          (segmentSavingEvent μ t L (0 : ℤ) (↑b : ℤ) (bandRegion μ t L ρ b (0 : ℤ) (0 : ℤ) (1 :
          ℝ)) ((↑(K * J) : ℝ) * (c₁ * scaleR μ l t))))
      (_hLo : ∀ i ≤ N, ENNReal.ofReal pmin ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ i))
      (_hi : Nat.findGreatest (fun (i : ℕ) ↦ i < N ∧ ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k
          t ρ i)).toReal ^ (2 : ℕ) ≤ Real.exp (-(γ * (↑K : ℝ) / (2 : ℝ))) * ((P : Set (Config (1 :
          ℕ)) → ℝ≥0∞) (saving k t ρ (i + (1 : ℕ)))).toReal) N < N)
      (_hgrid : ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ (Nat.findGreatest (fun (i : ℕ) ↦
          i < N ∧ ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ i)).toReal ^ (2 : ℕ) ≤ Real.exp
          (-(γ * (↑K : ℝ) / (2 : ℝ))) * ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ (i + (1 :
          ℕ)))).toReal) N))).toReal ^ (2 : ℕ) ≤ Real.exp (-(γ * (↑K : ℝ) / (2 : ℝ))) * ((P : Set
          (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ (Nat.findGreatest (fun (i : ℕ) ↦ i < N ∧ ((P :
          Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ i)).toReal ^ (2 : ℕ) ≤ Real.exp (-(γ * (↑K :
          ℝ) / (2 : ℝ))) * ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ (i + (1 :
          ℕ)))).toReal) N + (1 : ℕ)))).toReal)
      (_hsav : (fun (i : ℕ) ↦ B + (↑i : ℝ) * (B / (↑N : ℝ))) (Nat.findGreatest (fun (i : ℕ) ↦ i <
          N ∧ ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ i)).toReal ^ (2 : ℕ) ≤ Real.exp
          (-(γ * (↑K : ℝ) / (2 : ℝ))) * ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ (i + (1 :
          ℕ)))).toReal) N) * ((↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t) < (fun (i : ℕ) ↦
          B + (↑i : ℝ) * (B / (↑N : ℝ))) (Nat.findGreatest (fun (i : ℕ) ↦ i < N ∧ ((P : Set
          (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ i)).toReal ^ (2 : ℕ) ≤ Real.exp (-(γ * (↑K : ℝ) /
          (2 : ℝ))) * ((P : Set (Config (1 : ℕ)) → ℝ≥0∞) (saving k t ρ (i + (1 : ℕ)))).toReal) N +
          (1 : ℕ)) * ((↑K : ℝ) * scaleR μ ((↑(m * J) : ℝ) * (↑L : ℝ)) t) - M₀ * Qr),
    let _i : ℕ := index k t ρ
    let _h : ℝ := height k t ρ
    ∀ (κ y : ℤ), ENNReal.ofReal (Real.exp (CB * (↑K : ℝ)))⁻¹ ≤ (P : Set (Config (1 : ℕ)) → ℝ≥0∞)
        {ω : Config (1 : ℕ) | ∃ (u : Vertex (1 : ℕ)) (v : Vertex (1 : ℕ)) (π : (latticeGraph (1 :
        ℕ)).Walk u v), IsSegmentIn (k ^ (19 : ℕ)) κ (κ + (↑(band k t ρ) : ℤ)) (bandRegion μ t (k ^
        (19 : ℕ)) ρ (band k t ρ) κ y (1 : ℝ)) π ∧ height k t ρ ≤ -reducedCost μ t (deriv
        (slopeCost μ) t) ω π} ∧ (P : Set (Config (1 : ℕ)) → ℝ≥0∞) ({ω : Config (1 : ℕ) | ∃ (u :
        Vertex (1 : ℕ)) (v : Vertex (1 : ℕ)) (π : (latticeGraph (1 : ℕ)).Walk u v), IsSegmentIn (k
        ^ (19 : ℕ)) κ (κ + (↑(band k t ρ) : ℤ)) (bandRegion μ t (k ^ (19 : ℕ)) ρ (band k t ρ) κ y
        (1 : ℝ)) π ∧ height k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∩ {ω : Config (1
        : ℕ) | ¬MakeGood μ t (k ^ (19 : ℕ)) ρ (band k t ρ) κ y (height k t ρ) Hmax M₀ ω}) ≤
        ENNReal.ofReal (ξ / (2 : ℝ)) * (P : Set (Config (1 : ℕ)) → ℝ≥0∞) {ω : Config (1 : ℕ) | ∃
        (u : Vertex (1 : ℕ)) (v : Vertex (1 : ℕ)) (π : (latticeGraph (1 : ℕ)).Walk u v),
        IsSegmentIn (k ^ (19 : ℕ)) κ (κ + (↑(band k t ρ) : ℤ)) (bandRegion μ t (k ^ (19 : ℕ)) ρ
        (band k t ρ) κ y (1 : ℝ)) π ∧ height k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π}
          := by
  intro B J hJ hJgain N hN K hK hCB hθ hD herr hlarge hB ε hε hεc CB γ θ v hv B₁ hB₁C D hDpos hDC
    A hKreal Hmax pmin δ η hpmin hpmin₁ hδeq ρ₀ kw hkw k₀ ρmin M band T a saving index height k hk
      t ht ρ hρ hrCap L m b s l r Q Qr T₀ hk₁ hL hLpos hρ₁ hr₁ hrpos hT hW hm hs hWlo hWhi hQ
        hTpos hb₂ hlen hHlo hHhi hwidthCost hspan_pos hBad hBadLarge haLo haHi hl₁ hlpos hsForm
          hls hlr hlCap hWall hQlratio hglue hTrialBound hLo hi hgrid hsav i h κ y
  let S := segmentSavingEvent μ t L κ (κ + b) (bandRegion μ t L ρ b κ y 1) h
  have htrans : P S = P (saving k t ρ (i + 1)) :=
    measure_segmentSavingEvent_band_translate hP μ t hL ρ b κ y 1 h
  have hSlo : ENNReal.ofReal pmin ≤ P S := htrans ▸ hLo (i + 1) hi
  constructor
  · change ENNReal.ofReal (Real.exp (CB * K))⁻¹ ≤ P S
    rw [← Real.exp_neg]
    exact hSlo
  · let E := S ∩ {ω | ¬ MakeGood μ t L ρ b κ y h Hmax M₀ ω}
    change P E ≤ ENNReal.ofReal (ξ / 2) * P S
    have hfail := approach_rate_bad_witness_bound hP μ κ y hL hc.le hQ
      (mul_nonneg (hB.le.trans (haLo i)) hTpos.le) hW hspan_pos
      ((mul_le_mul_of_nonneg_right hB₁C hTpos.le).trans hHlo)
      (by
        have hh := mul_le_mul_of_nonneg_left hHhi (by norm_num : (0 : ℝ) ≤ 4)
        linarith only [hh, hwidthCost]) hsav (hBadLarge κ y)
    exact rate_failure_measure E S (saving k t ρ i) (Real.exp_pos _).le hξ.le hpmin.le hpmin₁
      (by simpa only [ENNReal.toReal_ofReal hpmin.le] using
        ENNReal.toReal_mono (measure_ne_top P S) hSlo)
      hδeq.le (by rw [htrans]; exact hgrid) herr hfail

/-- The proof of `approach_rate_of_useful_of_inputs`, stated with names for its long hypotheses
and its conclusion. -/
private theorem approach_rate_of_useful_of_inputs_core
    (h_layered_trial_of_useful : LayeredTrialOfUsefulInput)
    (h_region_reducedCost_span_of_useful : RegionReducedCostSpanOfUsefulInput)
    (h_scaleR_growth : ScaleRGrowthInput) (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (hU : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ApproachRateOfUsefulOfInputsConclusion P μ := by
  unfold ApproachRateOfUsefulOfInputsConclusion
  classical
  intro M₀ hM ξ hξ
  obtain ⟨c₁, C₁, hc₁, hC₁, kt, htrial⟩ := h_layered_trial_of_useful F hU P hP μ hμ
  obtain ⟨c, C, hc, hC, hregional⟩ := h_region_reducedCost_span_of_useful F hU P hP μ hμ
  obtain ⟨g, hg, hgrowth⟩ := h_scaleR_growth F hU P hP μ hμ (5 / 4) (by norm_num)
  let B := C + 2
  obtain ⟨J, hJ, hJgain, N, hN, hNgrid, K, hK, hCB, hθ, hB₁, hD, hDB,
    hgB, hgθ, hhalf, herr, hsmall, hlarge⟩ := approach_rate_choose_parameters hc hC hc₁ hM hξ
  have hB : 0 < B := by dsimp only [B]; positivity
  have hBC : C < B := lt_add_of_pos_right C (by norm_num)
  let ε := min (1 / 2 : ℝ) c₁
  have hε : 0 < ε := lt_min (by norm_num) hc₁
  have hεc : ε ≤ c₁ := min_le_right _ _
  let CB := -((J : ℝ) * Real.log ε)
  let γ := c / 2
  have hγ : 0 < γ := by dsimp only [γ]; positivity
  let θ := B / N
  let v := max 1 (6 * CB / c)
  have hv : 1 ≤ v := le_max_left _ _
  let B₁ := max (2 * B) (C * v)
  have hB₁B : 2 * B ≤ B₁ := le_max_left _ _
  have hB₁C : C * v ≤ B₁ := le_max_right _ _
  let D := max 2 (max C₁ (18 * B₁ / c))
  have hDpos : 0 < D := (by norm_num : (0 : ℝ) < 2).trans_le hD
  have hDC : C₁ ≤ D := (le_max_left _ _).trans (le_max_right _ _)
  let A := C * (1 + 12 * D)
  have hMpos : 0 < M₀ := zero_lt_one.trans_le hM
  have hKpos : (0 : ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have hKreal : (1 : ℝ) ≤ K := by exact_mod_cast hK
  let Hmax := B₁ * Real.sqrt ((K : ℝ) / D)
  have hHmax : 0 < Hmax := mul_pos hB₁ (Real.sqrt_pos.mpr (by positivity))
  let pmin := Real.exp (-(CB * (K : ℝ)))
  let δ := Real.exp (-(3 * CB * (K : ℝ)))
  let η := Real.exp (-(γ * (K : ℝ) / 2))
  have hpmin : 0 < pmin := Real.exp_pos _
  have hpmin₁ : pmin ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  have hδeq : δ = pmin ^ 3 := by
    dsimp only [δ, pmin]
    rw [← Real.exp_natCast_mul]
    push_cast
    ring_nf
  obtain ⟨ρ₀, hpick⟩ := approachTrialBlockCount_spec μ g D K hg hD hKreal hJ
  obtain ⟨kw, hkw⟩ := approach_rate_eventual_window hg
  let k₀ := max 1 (max kt kw)
  let ρmin := max 1 ρ₀
  -- Both choices depend on the scale data. Stationarity gives the same threshold at every base
  -- point.
  let M (k : ℕ) (t : ℝ) (ρ : ℕ) := approachTrialBlockCount μ t (k ^ 19) ρ J D K
  let band (k : ℕ) (t : ℝ) (ρ : ℕ) := (K * J) * M k t ρ
  let T (k : ℕ) (t : ℝ) (ρ : ℕ) :=
    (K : ℝ) * scaleR μ ((M k t ρ * J : ℕ) * ((k ^ 19 : ℕ) : ℝ)) t
  let a (i : ℕ) : ℝ := B + i * θ
  let saving (k : ℕ) (t : ℝ) (ρ : ℕ) (i : ℕ) :=
    segmentSavingEvent μ t (k ^ 19) 0 (band k t ρ)
      (bandRegion μ t (k ^ 19) ρ (band k t ρ) 0 0 1) (a i * T k t ρ)
  let index (k : ℕ) (t : ℝ) (ρ : ℕ) :=
    Nat.findGreatest (fun i => i < N ∧
      (P (saving k t ρ i)).toReal ^ 2 ≤ η * (P (saving k t ρ (i + 1))).toReal) N
  let height (k : ℕ) (t : ℝ) (ρ : ℕ) := a (index k t ρ + 1) * T k t ρ
  refine ⟨Hmax, Real.exp (CB * K), hHmax, Real.one_le_exp_iff.mpr (by positivity),
    k₀, ρmin, band, height, ?_⟩
  intro k hk t ht ρ hρ hrCap
  let L := k ^ 19
  let m := M k t ρ
  let b := band k t ρ
  let s := (m * J : ℕ) * (L : ℝ)
  let l := (m : ℝ) * L
  let r := (ρ : ℝ) * L
  let Q := scaleR μ s t
  let Qr := scaleR μ r t
  let T₀ := T k t ρ
  have hk₁ : 1 ≤ k := by dsimp only [k₀] at hk; omega
  have hL : 1 ≤ L := one_le_pow₀ hk₁
  have hLpos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hρ₁ : 1 ≤ ρ := by dsimp only [ρmin] at hρ; omega
  have hr₁ : 1 ≤ r := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hρ₁) (by exact_mod_cast hL)
  have hrpos : 0 < r := zero_lt_one.trans_le hr₁
  have hQr : 0 < Qr := (FPPLattice.Provider.scaleR_spec μ hrpos t).1
  have hT : T₀ = K * Q := rfl
  have hW : 4 ≤ scaleW μ r t :=
    approach_rate_window_width μ (L := L) (ρ := ρ) hg.le hρ₁
      (by simpa only [L, Nat.cast_pow] using hkw k (by dsimp only [k₀] at hk; omega))
      (hgrowth t ht 1 r le_rfl hr₁).2.2
  obtain ⟨hm, hs, hband, hWlo, hWhi⟩ := hpick (t := t)
    (fun u w hu huw => ⟨(hgrowth t ht u w hu huw).1, (hgrowth t ht u w hu huw).2.1⟩)
    (L := L) (ρ := ρ) hL (le_trans (le_max_right 1 ρ₀) hρ)
  change 1 ≤ m at hm
  change 1 ≤ s at hs
  change 2 * (K : ℝ) * (m * J : ℕ) ≤ ρ at hband
  change D * (K : ℝ) * scaleW μ s t ≤ scaleW μ r t at hWlo
  change scaleW μ r t ≤ 2 * D * (K : ℝ) * scaleW μ s t at hWhi
  obtain ⟨hQ, hTpos, hb₁, hb₂, hlen, hgain₁, hHlo, hHhi, hwidthCost, hspan_pos⟩ :=
    approach_rate_block_controls μ hrpos hDpos hKpos hK hJ hB₁ hDB hB₁C hc hm hhalf
      hs hband hWlo hWhi
  have hBad (κ y : ℤ) (v' : ℝ) (hv' : 1 ≤ v') :
      P (approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q (C * v' * T₀)) ≤
        ENNReal.ofReal (A * (K : ℝ) ^ 2 * Real.exp (-(c * v' * K))) := by
    have hD' : 1 ≤ 12 * D := by linarith only [hD]
    have hh := hregional t ht s hs K (12 * D) v' hKreal hD' hv'
      (((κ * (L : ℤ) : ℤ) : ℝ)) (lineOffset t 0 (cutSite L κ y) - 3 * scaleW μ r t)
    have he : C * v' * T₀ = C * v' * (K : ℝ) * scaleR μ s t := by rw [hT]; ring
    rw [he]
    exact (measure_mono (approachSpanBadEvent_subset_rectangle μ t κ y hlen hWhi c _)).trans hh
  have hBadSmall : P (approachSpanBadEvent μ t (bandRegion μ t L ρ b 0 0 3) c Q (C * T₀)) ≤
      ENNReal.ofReal (Real.exp (-(γ * (K : ℝ)))) := by
    have h := hBad 0 0 1 le_rfl
    simp only [mul_one] at h
    exact h.trans (ENNReal.ofReal_le_ofReal hsmall)
  have hBadLarge (κ y : ℤ) :
      P (approachSpanBadEvent μ t (bandRegion μ t L ρ b κ y 3) c Q (C * v * T₀)) ≤
        ENNReal.ofReal δ := (hBad κ y v hv).trans hlarge
  have haLo (i : ℕ) : B ≤ a i := le_add_of_nonneg_right (by positivity)
  have haHi (i : ℕ) (hi : i ≤ N) : a i ≤ 2 * B := by
    have hn : (N : ℝ) * θ = B := by
      dsimp only [θ]
      field_simp
    have hi' : (i : ℝ) * θ ≤ N * θ := mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hθ.le
    dsimp only [a]
    linarith only [hn, hi']
  have hUp (i : ℕ) : P (saving k t ρ i) ≤ ENNReal.ofReal (Real.exp (-(γ * (K : ℝ)))) := by
    have hpen := mul_lt_mul_of_pos_right (hBC.trans_le (haLo i)) hTpos
    simpa only [zero_add] using
      (measure_mono (segmentSavingEvent_subset_approachSpanBadEvent 0 0 hc.le hQ.le
        ((by norm_num : (0 : ℝ) ≤ 4).trans hW) hpen)).trans hBadSmall
  have hl₁ : 1 ≤ l := one_le_mul_of_one_le_of_one_le (by exact_mod_cast hm) (by exact_mod_cast hL)
  have hlpos : 0 < l := zero_lt_one.trans_le hl₁
  have hsForm : s = (J : ℝ) * l := by dsimp only [s, l]; push_cast; ring
  have hls : l ≤ s := by
    rw [hsForm]
    exact le_mul_of_one_le_left hlpos.le (by exact_mod_cast hJ)
  have hlr : l ≤ r := by
    apply mul_le_mul_of_nonneg_right _ hLpos.le
    have hmρ : m ≤ ρ := by
      have hmB : m ≤ b := Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
      exact hmB.trans (hb₂.trans' (by omega : b ≤ 2 * b))
    exact_mod_cast hmρ
  have hlCap : ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) := by
    simpa only [l, r, L, Nat.cast_mul] using hlr.trans (by simpa only [r, L, Nat.cast_mul] using
    hrCap)
  have hWall : C₁ * scaleW μ l t ≤ scaleW μ r t :=
    approach_rate_trial_scope μ hlpos hls hDC hDpos hKreal hWlo
  have hQlratio : Q ≤ Real.sqrt J * scaleR μ l t := by
    have he : s / l = (J : ℝ) := by rw [hsForm, mul_div_cancel_right₀ _ hlpos.ne']
    have hh := (hgrowth t ht l s hl₁ hls).2.1
    rwa [he] at hh
  have hglue := measure_segmentSavingEvent_band_lower hP μ t (ρ := ρ) (m := m) (q := K * J)
    hL 0 0 (C₁ * scaleW μ l t) (c₁ * scaleR μ l t) ε hWall
    (scaleW_pos μ hrpos t).le
  have hTrialBound :
      (ENNReal.ofReal ε) ^ (K * J) ≤
        P (segmentSavingEvent μ t L 0 b (bandRegion μ t L ρ b 0 0 1)
          ((K * J : ℕ) * (c₁ * scaleR μ l t))) := by
    have hh := hglue (fun κ intercept y₀ y₁ hy₀ hy₁ => by
      have ht' := htrial k (by dsimp only [k₀] at hk; omega) t ht m hm hlCap κ intercept y₀ y₁
        hy₀ hy₁
      exact (ENNReal.ofReal_le_ofReal hεc).trans (by simpa only [Nat.cast_mul, l, L] using ht'))
    simpa only [zero_add] using hh
  have hLo (i : ℕ) (hi : i ≤ N) : ENNReal.ofReal pmin ≤ P (saving k t ρ i) := by
    have hQl := (FPPLattice.Provider.scaleR_spec μ hlpos t).1
    have hsav := (mul_le_mul_of_nonneg_right (haHi i hi) hTpos.le).trans
      (rate_trial_amplification hQl.le hJgain hB.le hQlratio)
    calc ENNReal.ofReal pmin
      _ = (ENNReal.ofReal ε) ^ (K * J) := (rate_trial_power hε K J).symm
      _ ≤ _ := hTrialBound.trans (measure_mono (segmentSavingEvent_subset (Subset.rfl) hsav))
  have hθQ := approach_rate_scaled_threshold hQr.le hθ.le hgθ hgain₁
  have hBQ := approach_rate_scaled_threshold hQr.le hB.le hgB hgain₁
  obtain ⟨hi, hgrid, hsav, hheightLo, hheightHi⟩ :=
    approach_rate_grid_estimates hKpos hγ hNgrid hMpos hQr hTpos hB₁B hHlo
      (fun i => (P (saving k t ρ i)).toReal)
      (fun i hi => by simpa only [ENNReal.toReal_ofReal hpmin.le] using
        ENNReal.toReal_mono (measure_ne_top P _) (hLo i hi))
      (fun i => by simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using
        ENNReal.toReal_mono ENNReal.ofReal_ne_top (hUp i))
      haLo haHi hθQ hBQ
  let i := index k t ρ
  let h := height k t ρ
  refine ⟨hb₁, hb₂, ?_, ?_, ?_⟩
  · simpa only [height, index, a, θ, η, T₀, T, Qr, r, L, s, m, Nat.cast_mul] using hheightLo
  · simpa only [height, index, a, θ, η, T₀, T, Qr, r, L, s, m, Nat.cast_mul] using hheightHi
  exact approach_rate_of_useful_of_inputs_core_part1 F P hP μ M₀ ξ hξ c₁ C₁ hc₁ kt htrial c C hc
    hC hregional g hg hgrowth J hJ hJgain N hN K hK hCB hθ hD herr hlarge hB hε hεc hv hB₁C hDpos
    hDC hKreal hpmin hpmin₁ hδeq ρ₀ kw hkw k hk t ht ρ hρ hrCap hk₁ hL hLpos hρ₁ hr₁ hrpos hT hW
    hm hs hWlo hWhi hQ hTpos hb₂ hlen hHlo hHhi hwidthCost hspan_pos hBad hBadLarge haLo haHi hl₁
    hlpos hsForm hls hlr hlCap hWall hQlratio hglue hTrialBound hLo hi hgrid hsav

/-- The uniform saving and conditional failure estimates of e:make, conditional on
the published layered trial, regional span, and scale growth estimates. -/
theorem approach_rate_of_useful_of_inputs
    (h_layered_trial_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c₁ C₁ : ℝ, 0 < c₁ ∧ 0 < C₁ ∧ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 →
      ∀ m : ℕ, 1 ≤ m → ((m * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      ∀ (κ : ℤ) (h : ℝ) (y₀ y₁ : ℤ), |lineOffset t h (cutSite (k ^ 19) κ y₀)| ≤ 1 →
        |lineOffset t h (cutSite (k ^ 19) (κ + m) y₁)| ≤ 1 →
        ENNReal.ofReal c₁ ≤ P {ω | ∃ π : (latticeGraph 1).Walk (cutSite (k ^ 19) κ y₀)
            (cutSite (k ^ 19) (κ + m) y₁),
          IsLayeredWalk (k ^ 19) κ (κ + m) π ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ -(c₁ * scaleR μ (m * k ^ 19 : ℕ) t) ∧
          ∀ v ∈ π.support, |lineOffset t h v| ≤ C₁ * scaleW μ (m * k ^ 19 : ℕ) t})
    (h_region_reducedCost_span_of_useful : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU :
    UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ s : ℝ, 1 ≤ s →
      ∀ k D v : ℝ, 1 ≤ k → 1 ≤ D → 1 ≤ v → ∀ a b : ℝ,
      P {ω | ∃ (x y : Vertex 1) (π : (latticeGraph 1).Walk x y),
          (∀ z ∈ π.support, a ≤ z.1 ∧ (z.1 : ℝ) ≤ a + k * s ∧
            b ≤ lineOffset t 0 z ∧ lineOffset t 0 z ≤ b + D * k * scaleW μ s t) ∧
          reducedCost μ t (deriv (slopeCost μ) t) ω π <
            c * transverseSpan t π / scaleR μ s t - C * v * k * scaleR μ s t} ≤
        ENNReal.ofReal (C * (1 + D) * k ^ 2 * Real.exp (-(c * v * k))))
    (h_scaleR_growth : ∀ (F : Measure ℝ≥0) [IsProbabilityMeasure F]
    (_hF : UsefulLaw F) (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
    (μ : PtNorm 1) (_hμ : IsTimeConstant P μ) (K : ℝ) (_hK : 1 ≤ K),
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, |t| ≤ K → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧
      c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) :
    ∀ M₀ : ℝ, 1 ≤ M₀ → ∀ ξ : ℝ, 0 < ξ → ∃ Hmax CF : ℝ, 0 < Hmax ∧ 1 ≤ CF ∧ ∃ k₀ ρ₀ : ℕ,
    ∃ (b : ℕ → ℝ → ℕ → ℕ) (hgt : ℕ → ℝ → ℕ → ℝ),
    ∀ k : ℕ, k₀ ≤ k → ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ ρ : ℕ, ρ₀ ≤ ρ →
      ((ρ * k ^ 19 : ℕ) : ℝ) ≤ 4 * ((k ^ 20 : ℕ) : ℝ) ^ (1.01 : ℝ) →
      1 ≤ b k t ρ ∧ 2 * b k t ρ ≤ ρ ∧
      2 * M₀ * scaleR μ (ρ * k ^ 19 : ℕ) t ≤ hgt k t ρ ∧
      hgt k t ρ ≤ Hmax * scaleR μ (ρ * k ^ 19 : ℕ) t ∧
      ∀ κ y : ℤ,
        ENNReal.ofReal CF⁻¹ ≤ P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∧
        P ({ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
            IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
            hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} ∩
          {ω | ¬ MakeGood μ t (k ^ 19) ρ (b k t ρ) κ y (hgt k t ρ) Hmax M₀ ω}) ≤
        ENNReal.ofReal (ξ / 2) * P {ω | ∃ (u v : Vertex 1) (π : (latticeGraph 1).Walk u v),
          IsSegmentIn (k ^ 19) κ (κ + b k t ρ) (bandRegion μ t (k ^ 19) ρ (b k t ρ) κ y 1) π ∧
          hgt k t ρ ≤ -reducedCost μ t (deriv (slopeCost μ) t) ω π} :=
  approach_rate_of_useful_of_inputs_core h_layered_trial_of_useful
    h_region_reducedCost_span_of_useful h_scaleR_growth F hU P hP μ hμ

end FPPCurvature
