/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Ported from scottnarmstrong/Critical2DKPZ at f1c98dacb2a8.
Modified for Lean Pool's pinned toolchain and module layout. -/

module

public import LeanPool.CriticalKPZ.OnePoint.MomentProductGridBound
public import LeanPool.CriticalKPZ.OnePoint.MomentProductOffGrid
import LeanPool.CriticalKPZ.OnePoint.OnePointInverseMomentComparison
import LeanPool.CriticalPolymerMoments.MomentBounds.BlockVarianceReduction
import LeanPool.CriticalPolymerMoments.OnePoint.CriticalGap
import LeanPool.CriticalKPZ.OnePoint.Annealing
import LeanPool.CriticalPolymerMoments.Blocks.GridAlignment
import Mathlib.Tactic


/-! # Small-time comparison at the origin -/

open EhrhardGaussian


@[expose] public section

open MeasureTheory Filter Set
open scoped Topology BigOperators

namespace Critical2DKPZ.OnePoint

open Critical2DKPZ.Blocks

private theorem smoothedP2Plane_secondMoment_ge_one (β : ℝ) (s n : ℕ) :
    1 ≤ ∫ ω, smoothedP2Plane β s n 0 ω ^ 2 ∂disorderLaw := by
  have hmem : MemLp (smoothedP2Plane β s n 0) 2 disorderLaw :=
    Polymer.memLp_smoothedP2Plane β s n 0 2 (by norm_num)
  have hv := ProbabilityTheory.variance_nonneg
    (smoothedP2Plane β s n 0) disorderLaw
  rw [ProbabilityTheory.variance_eq_sub hmem,
    Polymer.integral_smoothedP2Plane] at hv
  norm_num at hv
  linarith

private theorem small_time_rounded_clock {δ : ℝ} (hδ : 0 < δ) (hδquarter : δ ≤ 1 / 4)
    {N : ℕ} (hceil : ⌈2 / Real.sqrt δ⌉₊ ≤ N) :
    let q := Real.sqrt δ
    let n := Critical2DKPZ.evenCeil (q * N)
    n ≤ N ∧ 1 ≤ (n : ℝ) ∧ 1 / (2 * q) ≤ (N : ℝ) / n := by
  let q := Real.sqrt δ
  let n := Critical2DKPZ.evenCeil (q * N)
  have hqpos : 0 < q := Real.sqrt_pos.2 hδ
  have hqceil : (⌈2 / q⌉₊ : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hceil
  have hqN : 2 ≤ q * (N : ℝ) := by
    have hdiv : 2 / q ≤ (N : ℝ) := le_trans (Nat.le_ceil _) hqceil
    have hmul := (div_le_iff₀ hqpos).1 hdiv
    nlinarith only [hmul]
  have hqhalf : q ≤ 1 / 2 := by
    dsimp [q]
    apply (Real.sqrt_le_iff).2
    constructor
    · norm_num
    · nlinarith
  have hqNhalf : q * (N : ℝ) ≤ (N : ℝ) / 2 := by
    calc
      q * (N : ℝ) ≤ (1 / 2) * (N : ℝ) := mul_le_mul_of_nonneg_right hqhalf (by positivity)
      _ = (N : ℝ) / 2 := by ring
  have h2qNleN : 2 * q * (N : ℝ) ≤ (N : ℝ) := by nlinarith only [hqNhalf]
  have hnLower : q * (N : ℝ) ≤ (n : ℝ) := by
    dsimp [n, q]
    exact Critical2DKPZ.le_evenCeil _
  have hnUpperStrict : (n : ℝ) < q * (N : ℝ) + 2 := by
    dsimp [n, q]
    exact Critical2DKPZ.evenCeil_lt_add_two (by positivity)
  have hnUpper : (n : ℝ) < 2 * q * (N : ℝ) := by
    linarith only [hnUpperStrict, hqN]
  have hnle : n ≤ N := by
    have hcast : (n : ℝ) < (N : ℝ) := by linarith [hnUpperStrict, hqN, h2qNleN]
    exact_mod_cast (le_of_lt hcast)
  have hnOne : 1 ≤ (n : ℝ) := le_trans (by norm_num) (le_trans hqN hnLower)
  have hnpos : 0 < (n : ℝ) := lt_of_lt_of_le (by norm_num) hnOne
  have hratioN : 1 / (2 * q) ≤ (N : ℝ) / n := by
    apply (le_div_iff₀ hnpos).2
    calc
      (1 / (2 * q)) * (n : ℝ) ≤ (1 / (2 * q)) * (2 * q * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left (le_of_lt hnUpper) (by positivity)
      _ = (N : ℝ) := by field_simp [ne_of_gt hqpos]
  exact ⟨hnle, hnOne, hratioN⟩

private theorem renewalGap_small_time_lower {δ Cgap : ℝ} (hδ : 0 < δ) (hδlt : δ < 1)
    (hHgap : 4 * (Real.log 2 + |Cgap| + 1) ≤ |Real.log δ|)
    {ϑ : ℝ} {N n : ℕ} (hnOne : 1 ≤ (n : ℝ))
    (hratioN : 1 / (2 * Real.sqrt δ) ≤ (N : ℝ) / n)
    (hgapBound : |renewalGap (criticalBeta ϑ N) n -
      Real.log ((N : ℝ) / ((max n 1 : ℕ) : ℝ))| ≤ Cgap) :
    |Real.log δ| / 4 ≤ renewalGap (criticalBeta ϑ N) n := by
  let q := Real.sqrt δ
  let H := |Real.log δ|
  let CgapAbs := |Cgap|
  have hqpos : 0 < q := Real.sqrt_pos.2 hδ
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ hδlt
  have hlogq : Real.log q = Real.log δ / 2 := by
    dsimp [q]
    exact Real.log_sqrt hδ.le
  have hlogSmallRatio : Real.log (1 / (2 * q)) = H / 2 - Real.log 2 := by
    rw [one_div, Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hqpos), hlogq]
    dsimp [H]
    rw [abs_of_neg hlogδ]
    ring
  have hlogN : Real.log (1 / (2 * q)) ≤ Real.log ((N : ℝ) / n) :=
    Real.log_le_log (by positivity) hratioN
  have hgapBound' : |renewalGap (criticalBeta ϑ N) n -
      Real.log ((N : ℝ) / n)| ≤ Cgap := by
    simpa [max_eq_left (show 1 ≤ n by exact_mod_cast hnOne)] using hgapBound
  have hgapLower : H / 2 - Real.log 2 - CgapAbs ≤ renewalGap (criticalBeta ϑ N) n := by
    have hbound := (abs_le.mp hgapBound').1
    have hCgapLe : Cgap ≤ CgapAbs := le_abs_self Cgap
    have hbound' : -CgapAbs ≤
        renewalGap (criticalBeta ϑ N) n - Real.log ((N : ℝ) / n) := by
      linarith only [hbound, hCgapLe]
    have hlogLower : H / 2 - Real.log 2 ≤ Real.log ((N : ℝ) / n) := by
      calc
        H / 2 - Real.log 2 = Real.log (1 / (2 * q)) := hlogSmallRatio.symm
        _ ≤ Real.log ((N : ℝ) / n) := hlogN
    calc
      H / 2 - Real.log 2 - CgapAbs ≤ Real.log ((N : ℝ) / n) - CgapAbs :=
        sub_le_sub_right hlogLower CgapAbs
      _ ≤ renewalGap (criticalBeta ϑ N) n := by linarith only [hbound']
  have hgapQuarter : H / 4 ≤ renewalGap (criticalBeta ϑ N) n := by
    linarith
  exact hgapQuarter

private theorem blockTime_ratio_le_of_first_crossing {N j s : ℕ} {γ : ℝ}
    (hγ : 1 < γ) (hγleN : γ ≤ (N : ℝ)) (hs : s ≤ blockTime N γ j)
    (hjK : j < blockCount N γ)
    (hprevlt : j = 0 ∨ (j ≠ 0 ∧ blockTime N γ (j - 1) < s)) :
    ((max (blockTime N γ j) 1 : ℕ) : ℝ) / ((max s 1 : ℕ) : ℝ) ≤ γ + 2 := by
  rcases hprevlt with hj0 | ⟨hjnonzero, hprev⟩
  · have hsle0 : s ≤ blockTime N γ 0 := by simpa [hj0] using hs
    have hs0 : s = 0 := by
      have hsle : s ≤ 0 := by simpa [Critical2DKPZ.blockTime] using hsle0
      omega
    have hsimple : (1 : ℝ) ≤ γ + 2 := by linarith only [hγ]
    simpa [Critical2DKPZ.blockTime, hj0, hs0] using hsimple
  · have hj1 : 1 ≤ j := by omega
    have hratioPrev :
        ((max (blockTime N γ j) 1 : ℕ) : ℝ) /
          ((max (blockTime N γ (j - 1)) 1 : ℕ) : ℝ) ≤ γ + 2 := by
      by_cases hjone : j = 1
      · have hOneSub : j - 1 = 0 := by omega
        simpa [hjone, hOneSub] using
          (Critical2DKPZ.MomentBounds.blockTime_first_endpoint_ratio_le hγ hγleN)
      · have hjtwo : 2 ≤ j := by omega
        exact Critical2DKPZ.MomentBounds.blockTime_endpoint_ratio_le hγ hjtwo hjK
    have hmaxprevNat : max (blockTime N γ (j - 1)) 1 ≤ max s 1 :=
      max_le_max (Nat.le_of_lt hprev) le_rfl
    have hmaxprev :
        ((max (blockTime N γ (j - 1)) 1 : ℕ) : ℝ) ≤ ((max s 1 : ℕ) : ℝ) := by
      exact_mod_cast hmaxprevNat
    have hratioMono :
        ((max (blockTime N γ j) 1 : ℕ) : ℝ) / ((max s 1 : ℕ) : ℝ) ≤
          ((max (blockTime N γ j) 1 : ℕ) : ℝ) /
            ((max (blockTime N γ (j - 1)) 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hmaxprev
    exact hratioMono.trans hratioPrev

private theorem log_ratio_le_of_grid_increment {x y a b ε Δ : ℝ} (hx : 0 < x)
    (hb : 1 ≤ b) (hby : b ≤ y) (hΔ : 0 ≤ Δ) (hε : 0 ≤ ε)
    (hxa : x ≤ a + Δ) (hab : a / b ≤ Real.exp ε) :
    Real.log (x / y) ≤ ε + Δ := by
  have hbpos : 0 < b := zero_lt_one.trans_le hb
  have hypos : 0 < y := hbpos.trans_le hby
  apply (Real.log_le_iff_le_exp (div_pos hx hypos)).2
  calc
    x / y ≤ x / b := div_le_div_of_nonneg_left hx.le hbpos hby
    _ ≤ (a + Δ) / b := div_le_div_of_nonneg_right hxa hbpos.le
    _ ≤ Real.exp ε + Δ := by
      rw [add_div]
      exact add_le_add hab (div_le_self hΔ hb)
    _ ≤ Real.exp ε * (1 + Δ) := by
      have hmul : Δ ≤ Real.exp ε * Δ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right
          (Real.one_le_exp_iff.mpr hε) hΔ
      linarith
    _ ≤ Real.exp ε * Real.exp Δ :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp Δ]) (Real.exp_nonneg ε)
    _ = Real.exp (ε + Δ) := (Real.exp_add ε Δ).symm

private theorem small_time_sum_le_quarter {H J L Cgrid G : ℝ}
    (hHone : 1 ≤ H) (hJpos : 0 < J) (hG : 0 < G) (hLnonneg : 0 ≤ L)
    (hJlower : H ≤ G * J) :
    |Cgrid| / J ^ ((1 : ℝ) / 4) + 4 * L / H ≤
      (|Cgrid| * G ^ ((1 : ℝ) / 4) + 4 * L) / H ^ ((1 : ℝ) / 4) := by
  have hHpos : 0 < H := zero_lt_one.trans_le hHone
  have hHpowPos := Real.rpow_pos_of_pos hHpos ((1 : ℝ) / 4)
  have hJpowPos := Real.rpow_pos_of_pos hJpos ((1 : ℝ) / 4)
  have hHpowLower : H ^ ((1 : ℝ) / 4) ≤ G ^ ((1 : ℝ) / 4) * J ^ ((1 : ℝ) / 4) := by
    rw [← Real.mul_rpow hG.le hJpos.le]
    exact Real.rpow_le_rpow hHpos.le hJlower (by norm_num)
  have hGridScaled : |Cgrid| / J ^ ((1 : ℝ) / 4) ≤
      |Cgrid| * G ^ ((1 : ℝ) / 4) / H ^ ((1 : ℝ) / 4) := by
    apply (div_le_div_iff₀ hJpowPos hHpowPos).2
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hHpowLower (abs_nonneg Cgrid)
  have hHpowLe : H ^ ((1 : ℝ) / 4) ≤ H := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hHone (by norm_num : (1 : ℝ) / 4 ≤ 1)
  rw [add_div]
  exact add_le_add hGridScaled
    (div_le_div_of_nonneg_left (by positivity) hHpowPos hHpowLe)

private theorem abs_log_lower_of_le_exp {δ C : ℝ} (hδ : 0 < δ) (hδlt : δ < 1)
    (h : δ ≤ Real.exp (-C)) : C ≤ |Real.log δ| := by
  rw [abs_of_neg (Real.log_neg hδ hδlt)]
  have hl := Real.log_le_log hδ h
  rw [Real.log_exp] at hl
  linarith

/-- The grid comparison and off-grid estimate imply the small-time origin bound. -/
theorem smallTimeOriginBound_of (hC6 : BlockMomentsBound) (hQ : TiltedRatioBound)
    (A : ℝ) : SmallTimeOriginBound A := by
  obtain ⟨ρ₀, hρ₀, hGridForρ⟩ := log_secondMoment_div_inv_moment_grid_le_of hC6 hQ A
  obtain ⟨Cgrid, J₀, hGrid⟩ := hGridForρ (ρ₀ ^ 2)
  obtain ⟨Cgap, hGapEventually⟩ := renewalGap_criticalBeta_sub_log_bounded A
  obtain ⟨Cperiod, hPeriod⟩ := replicaOverlap_sub_log_bounded
  have hρpos : 0 < ρ₀ := lt_trans (by norm_num) hρ₀
  have hlogρ : 0 < Real.log ρ₀ := Real.log_pos hρ₀
  have hinvPos : 0 < ρ₀⁻¹ := inv_pos.mpr hρpos
  have hinvLt : ρ₀⁻¹ < 1 := (inv_lt_one₀ hρpos).2 hρ₀
  have hinvSqLt : ρ₀⁻¹ ^ 2 < 1 := by
    have hprod := mul_pos hinvPos (by linarith : 0 < 1 - ρ₀⁻¹)
    nlinarith [hprod]
  let Hgap := 4 * (Real.log 2 + |Cgap| + 1)
  let δ₀ := min (ρ₀⁻¹ ^ 2)
    (min (Real.exp (-(4 * (J₀ : ℝ) * Real.log ρ₀)))
      (min (Real.exp (-Hgap)) (1 / 4)))
  let CperiodAbs := |Cperiod|
  let CgapAbs := |Cgap|
  let Csmall := |Cgrid| * (4 * Real.log ρ₀) ^ ((1 : ℝ) / 4) +
    4 * (Real.log (ρ₀ ^ 2 + 2) + CperiodAbs)
  have hδ₀pos : 0 < δ₀ := by
    dsimp [δ₀]
    positivity
  have hδ₀lt : δ₀ < 1 := by
    dsimp [δ₀]
    exact lt_of_le_of_lt (min_le_left _ _) hinvSqLt
  have hδ₀leρ : δ₀ ≤ ρ₀⁻¹ ^ 2 := min_le_left _ _
  have hδ₀leJ : δ₀ ≤ Real.exp (-(4 * (J₀ : ℝ) * Real.log ρ₀)) :=
    le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ₀leGap : δ₀ ≤ Real.exp (-Hgap) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ₀leQuarter : δ₀ ≤ (1 / 4 : ℝ) :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
  refine ⟨δ₀, Csmall, hδ₀pos, hδ₀lt, ?_⟩
  intro δ hδ hδle
  let q := Real.sqrt δ
  let H := |Real.log δ|
  let γ := gridRatio δ ρ₀
  let J := gridBlocks δ ρ₀
  have hδlt : δ < 1 := lt_of_le_of_lt hδle (lt_of_le_of_lt hδ₀leρ hinvSqLt)
  have hlogδ : Real.log δ < 0 := Real.log_neg hδ hδlt
  have hHpos : 0 < H := by dsimp [H]; rw [abs_of_neg hlogδ]; exact neg_pos.mpr hlogδ
  have hHgap : Hgap ≤ H := abs_log_lower_of_le_exp hδ hδlt (hδle.trans hδ₀leGap)
  have hHgrid : 4 * (J₀ : ℝ) * Real.log ρ₀ ≤ H :=
    abs_log_lower_of_le_exp hδ hδlt (hδle.trans hδ₀leJ)
  have hδρ : δ ≤ ρ₀⁻¹ ^ 2 := le_trans hδle hδ₀leρ
  have hGridBounds := gridBlocks_bounds hρ₀ hδ hδρ
  have h4logρ : 0 < 4 * Real.log ρ₀ := by positivity
  have hJ₀real : (J₀ : ℝ) ≤ (J : ℝ) := by
    calc
      (J₀ : ℝ) ≤ H / (4 * Real.log ρ₀) := by
        apply (le_div_iff₀ h4logρ).2
        calc
          (J₀ : ℝ) * (4 * Real.log ρ₀) = 4 * (J₀ : ℝ) * Real.log ρ₀ := by ring
          _ ≤ H := hHgrid
      _ ≤ (J : ℝ) := hGridBounds.2.1
  have hJ₀le : J₀ ≤ J := by exact_mod_cast hJ₀real
  have hJpos : 0 < (J : ℝ) := by exact_mod_cast (show 0 < J from hGridBounds.1)
  have hGridRatioMem := gridRatio_mem hρ₀ hδ hδρ
  have hγ : 1 < γ := lt_of_lt_of_le hρ₀ hGridRatioMem.1
  have hγupper : γ ≤ ρ₀ ^ 2 := hGridRatioMem.2
  have hGridEventual := hGrid γ ⟨hGridRatioMem.1, hGridRatioMem.2⟩
  have hAlignmentEventual := blockTime_gridRatio hρ₀ hδ hδρ
  have hOffGridEventual := smoothedP2Plane_secondMoment_sub_le A
  have hClockEventual := blockTime_monotone hγ
  let Nmin := max ⌈γ⌉₊ ⌈2 / q⌉₊
  have hNlarge := eventually_ge_atTop Nmin
  refine ⟨fun _ => 0, tendsto_const_nhds, ?_⟩
  filter_upwards [hGridEventual, hAlignmentEventual, hOffGridEventual,
    hGapEventually, hNlarge, hClockEventual] with N hGridN hAlignment hOffGrid hGapN hNlarge hClock
  intro ϑ hϑ s hsEven hs
  let n := Critical2DKPZ.evenCeil (q * N)
  let K := blockCount N γ
  let b := K - J
  have hAlignmentK := hAlignment.1
  have hJleK : J ≤ K := by
    dsimp [J, K, γ] at hAlignmentK ⊢
    omega
  have hb : b = K - J := rfl
  have hEnd : blockTime N γ b = n := by
    simpa [b, K, J, n, γ] using hAlignment.2.2
  have hsupport : b + J₀ ≤ K := by
    dsimp [b, K, J, γ] at *
    omega
  have hKminusb : (K : ℝ) - (b : ℝ) = (J : ℝ) := by
    change (K : ℝ) - ((K - J : ℕ) : ℝ) = (J : ℝ)
    rw [Nat.cast_sub hJleK]
    ring
  have hγleN : γ ≤ (N : ℝ) := (Nat.le_ceil γ).trans
    (by exact_mod_cast ((Nat.le_max_left ⌈γ⌉₊ ⌈2 / q⌉₊).trans hNlarge))
  obtain ⟨hnle, hnOne, hratioN⟩ := small_time_rounded_clock hδ
    (hδle.trans hδ₀leQuarter) ((Nat.le_max_right ⌈γ⌉₊ ⌈2 / q⌉₊).trans hNlarge)
  have hgapQuarter := renewalGap_small_time_lower hδ hδlt hHgap hnOne hratioN
    (hGapN ϑ hϑ n hnle)
  have hgapPos : 0 < renewalGap (criticalBeta ϑ N) n :=
    lt_of_lt_of_le (by positivity : 0 < H / 4) hgapQuarter
  let M := fun a : ℕ =>
    ∫ ω, smoothedP2Plane (criticalBeta ϑ N) a n 0 ω ^ 2 ∂disorderLaw
  let I := fun a : ℕ =>
    ∫ ω, (smoothedP2Plane (criticalBeta ϑ N) a n 0 ω)⁻¹ ∂disorderLaw
  have hExists : ∃ j : ℕ, j ≤ b ∧ s ≤ blockTime N γ j := by
    refine ⟨b, le_rfl, ?_⟩
    rw [hEnd]
    exact hs
  let j := Nat.find hExists
  have hjSpec : j ≤ b ∧ s ≤ blockTime N γ j := by
    simpa [j] using Nat.find_spec hExists
  have hjEnd : blockTime N γ j ≤ n := by
    calc
      blockTime N γ j ≤ blockTime N γ b := hClock hjSpec.1
      _ = n := hEnd
  have hGridLog := hGridN ϑ hϑ j b hjSpec.1 hsupport
  rw [hEnd] at hGridLog
  have hGridLog' : Real.log (M (blockTime N γ j) / I (blockTime N γ j)) ≤
      Cgrid / ((K : ℝ) - b) ^ ((1 : ℝ) / 4) := by
    simpa [M, I] using hGridLog
  have hKminusb' : (K : ℝ) - b = (J : ℝ) := hKminusb
  rw [hKminusb'] at hGridLog'
  have hJpowPos : 0 < (J : ℝ) ^ ((1 : ℝ) / 4) :=
    Real.rpow_pos_of_pos hJpos _
  have hGridLogAbs : Real.log (M (blockTime N γ j) / I (blockTime N γ j)) ≤
      |Cgrid| / (J : ℝ) ^ ((1 : ℝ) / 4) :=
    hGridLog'.trans (div_le_div_of_nonneg_right (le_abs_self Cgrid) hJpowPos.le)
  let ε := |Cgrid| / (J : ℝ) ^ ((1 : ℝ) / 4)
  have hεnonneg : 0 ≤ ε := by dsimp [ε]; positivity
  have hGridMomentOne : 1 ≤ M (blockTime N γ j) := by
    simpa [M] using smoothedP2Plane_secondMoment_ge_one
      (criticalBeta ϑ N) (blockTime N γ j) n
  have hGridInverseOne : 1 ≤ I (blockTime N γ j) := by
    simpa [I] using one_le_integral_inv_smoothedP2Plane
      (criticalBeta ϑ N) (blockTime N γ j) n 0
  have hGridRatioPos : 0 < M (blockTime N γ j) / I (blockTime N γ j) :=
    div_pos (lt_of_lt_of_le zero_lt_one hGridMomentOne)
      (lt_of_lt_of_le zero_lt_one hGridInverseOne)
  have hGridExp : M (blockTime N γ j) / I (blockTime N γ j) ≤ Real.exp ε :=
    (Real.log_le_iff_le_exp hGridRatioPos).1 (by simpa [ε] using hGridLogAbs)
  have hprevlt : j = 0 ∨ (j ≠ 0 ∧ blockTime N γ (j - 1) < s) := by
    by_cases hj0 : j = 0
    · exact Or.inl hj0
    · right
      constructor
      · exact hj0
      have hnot : ¬ (j - 1 ≤ b ∧ s ≤ blockTime N γ (j - 1)) :=
        Nat.find_min hExists (by omega)
      have hprevle : j - 1 ≤ b := by omega
      have hsnot : ¬ s ≤ blockTime N γ (j - 1) := fun h => hnot ⟨hprevle, h⟩
      omega
  have hscaleRatio := blockTime_ratio_le_of_first_crossing hγ hγleN hjSpec.2
    (by dsimp [b] at hjSpec; have := hGridBounds.1; omega) hprevlt
  let L := Real.log (ρ₀ ^ 2 + 2) + CperiodAbs
  have hOverlapBound :
      Real.pi * (replicaOverlap (blockTime N γ j) - replicaOverlap s) ≤ L := by
    have hratio : ((max (blockTime N γ j) 1 : ℕ) : ℝ) / ((max s 1 : ℕ) : ℝ) ≤
        ρ₀ ^ 2 + 2 := hscaleRatio.trans (add_le_add hγupper le_rfl)
    have hoverlap := Critical2DKPZ.MomentBounds.replicaOverlap_sub_le_of_ratio_bound
      Cperiod hPeriod hjSpec.2 hratio
    have hPi := (le_div_iff₀ Real.pi_pos).1 hoverlap
    dsimp [L, CperiodAbs]
    nlinarith [le_abs_self Cperiod]
  have hLnonneg : 0 ≤ L := by
    dsimp [L]
    have hlog : 0 ≤ Real.log (ρ₀ ^ 2 + 2) :=
      Real.log_nonneg (by linarith only [sq_nonneg ρ₀])
    positivity
  have hMdiff := hOffGrid ϑ hϑ s (blockTime N γ j) n hjSpec.2 hjEnd hgapPos
  have hMdiffUpper : M s - M (blockTime N γ j) ≤
      Real.pi * (replicaOverlap (blockTime N γ j) - replicaOverlap s) /
        renewalGap (criticalBeta ϑ N) n := by
    simpa [M] using hMdiff.2
  let Δ := 4 * L / H
  have hΔnonneg : 0 ≤ Δ := by dsimp [Δ]; positivity
  have hMupper : M s ≤ M (blockTime N γ j) + Δ := by
    have hfrac :
        Real.pi * (replicaOverlap (blockTime N γ j) - replicaOverlap s) /
          renewalGap (criticalBeta ϑ N) n ≤ Δ := by
      dsimp [Δ]
      calc
        _ ≤ L / renewalGap (criticalBeta ϑ N) n :=
          div_le_div_of_nonneg_right hOverlapBound hgapPos.le
        _ ≤ L / (H / 4) := div_le_div_of_nonneg_left hLnonneg (by positivity) hgapQuarter
        _ = 4 * L / H := by field_simp [ne_of_gt hHpos]
    linarith [hMdiffUpper, hfrac]
  have hIanti : I (blockTime N γ j) ≤ I s := by
    simpa [I] using integral_inv_smoothedP2Plane_anti
      (criticalBeta ϑ N) 0 hjSpec.2 hjEnd
  have hMpos : 0 ≤ M s := integral_nonneg fun ω => sq_nonneg _
  have hMs : 0 < M s := zero_lt_one.trans_le
    (smoothedP2Plane_secondMoment_ge_one (criticalBeta ϑ N) s n)
  have hlogFinal := log_ratio_le_of_grid_increment hMs hGridInverseOne hIanti
    hΔnonneg hεnonneg hMupper hGridExp
  have hHone : 1 ≤ H := by
    dsimp [Hgap] at hHgap
    linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2), abs_nonneg Cgap]
  have hJlower : H ≤ 4 * Real.log ρ₀ * (J : ℝ) := by
    have h := (div_le_iff₀ h4logρ).mp hGridBounds.2.1
    nlinarith only [h]
  have htotal := small_time_sum_le_quarter (Cgrid := Cgrid)
    hHone hJpos h4logρ hLnonneg hJlower
  have hfinal := hlogFinal.trans htotal
  simpa [M, I, H, Csmall, L] using hfinal

end Critical2DKPZ.OnePoint

end
