/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.ODefs.API
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Radii
import LeanPool.FPPFluctuations.Curvature.Approach.Total.Scales
import LeanPool.FPPFluctuations.Curvature.Profile.Cost.Radius
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Int.Interval

/-! Scale separation, room at the end cuts, and the number of fine locations. -/

public section

open Filter
open scoped Topology

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- The dyadic radius divides the fine range in the units needed for logarithmic slack and
layer ends. -/
theorem resample_scale_schedule (μ : PtNorm 1) {c : ℝ} (hc : 0 < c)
    (growth : ∀ t : ℝ, |t| ≤ 5 / 4 → ∀ r s : ℝ, 1 ≤ r → r ≤ s →
      c * (s / r) ^ (1 / 10 : ℝ) * scaleR μ r t ≤ scaleR μ s t ∧
      scaleR μ s t ≤ Real.sqrt (s / r) * scaleR μ r t ∧ c * s ^ (1 / 4 : ℝ) ≤ scaleR μ s t)
    {lam₁ lam₂ υ Cp : ℝ} (hlam₁ : 0 < lam₁) (hlam₂ : lam₂ < 1 / 20) (hυ : 0 < υ)
    (hCp : 0 < Cp) (A Bp B M : ℝ) (hB : 0 < B) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 < K ∧ ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ t : ℝ, |t| ≤ 5 / 4 →
      let n : ℝ := ((k ^ 20 : ℕ) : ℝ)
      let L : ℝ := ((k ^ 19 : ℕ) : ℝ)
      let Rstar := 2 * n ^ (1 - lam₁ + υ)
      let Ps := Real.log n ^ A
      let Pe := Cp * Real.log n ^ Bp
      let Q := fun s => scaleR μ s t
      let W := fun s => scaleW μ s t
      2 ≤ k ∧ M ≤ n ^ υ ∧ 1 + c⁻¹ ^ 2 ≤ Real.log n ∧
        (∀ l : ℝ, L ≤ l → W L ≤ c⁻¹ ^ 2 * W l) ∧
      ∀ j ∈ radiiExps (k ^ 20) (k ^ 19) lam₁ lam₂,
        let r := (2 : ℝ) ^ j * L
        let s := r * n ^ υ
        L ≤ r ∧ r ≤ n ∧ r ≤ 4 * n ^ (101 / 100 : ℝ) / (2 * B) ∧ L ≤ s ∧ 2 * s ≤ Rstar ∧
        0 < Q r ∧ 1 ≤ W r ∧ W r ≤ K * n ∧
        Ps * Q L ≤ Q r ∧ Ps * W L ≤ W r ∧ Pe * Q L ≤ Q r ∧ Pe * W L ≤ W r := by
  obtain ⟨K₁, hK₁, hK⟩ := profileCost_scaleR_one_upper μ
  have hn := encounter_tendsto_size
  have hL : Tendsto (fun k : ℕ => ((k ^ 19 : ℕ) : ℝ)) atTop atTop := by
    simpa only [Nat.cast_pow, Real.rpow_natCast, Function.comp_def] using
      (tendsto_rpow_atTop (show (0 : ℝ) < (19 : ℕ) by norm_num)).comp tendsto_natCast_atTop_atTop
  have hlarge := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp hL
    |>.const_mul_atTop hc).eventually_ge_atTop (2 : ℝ)
  let β := (1 / 20 - lam₂) / 10
  have hβ : 0 < β := by dsimp [β]; linarith
  let c₀ := min c (c ^ 2)
  have hc₀ : 0 < c₀ := lt_min hc (sq_pos_of_pos hc)
  obtain ⟨k₁, hk₁⟩ := encounter_eventually_log_slack A β c₀ hβ hc₀
  obtain ⟨k₂, hk₂⟩ := encounter_eventually_log_slack Bp β (c₀ / Cp) hβ (div_pos hc₀ hCp)
  refine ⟨K₁ ^ 2, sq_pos_of_pos hK₁, ?_⟩
  apply eventually_atTop.mp
  filter_upwards [hlarge, eventually_ge_atTop (2 : ℕ), eventually_ge_atTop k₁,
    eventually_ge_atTop k₂, ((tendsto_rpow_atTop hυ).comp hn).eventually_ge_atTop M,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop (1 + c⁻¹ ^ 2),
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 100)).comp hn).eventually_ge_atTop B]
    with k hlarge hk h₁ h₂ hυn hlog hBn
  intro t ht
  dsimp only
  let n : ℝ := ((k ^ 20 : ℕ) : ℝ)
  let L : ℝ := ((k ^ 19 : ℕ) : ℝ)
  have hk₀ : 0 < k := by omega
  have hk₁' : (1 : ℝ) ≤ k := by exact_mod_cast hk₀
  have hn₁ : 1 ≤ n := by simpa only [n, Nat.cast_pow] using one_le_pow₀ (n := 20) hk₁'
  have hnp : 0 < n := zero_lt_one.trans_le hn₁
  have hL₁ : 1 ≤ L := by simpa only [L, Nat.cast_pow] using one_le_pow₀ (n := 19) hk₁'
  have hLp : 0 < L := zero_lt_one.trans_le hL₁
  have hLQ : 2 ≤ scaleR μ L t := hlarge.trans (growth t ht L L hL₁ le_rfl).2.2
  have hQ (s : ℝ) (hs : L ≤ s) : 2 ≤ scaleR μ s t := calc
    _ ≤ c * L ^ (1 / 4 : ℝ) := hlarge
    _ ≤ c * s ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hLp.le hs (by norm_num)) hc.le
    _ ≤ _ := (growth t ht L s hL₁ hs).2.2
  refine ⟨hk, hυn, hlog, ?_, ?_⟩
  · intro l hl
    obtain ⟨hlo, hup, _⟩ := growth t ht L l hL₁ hl
    exact (encounter_scaleW_ratio μ t L l c hc hl hLp (by linarith only [hLQ])
      (by linarith only [hQ l hl]) hlo hup).2.2
  · intro j hj
    let r := (2 : ℝ) ^ j * L
    have hLR : L ≤ r := le_mul_of_one_le_left hLp.le (one_le_pow₀ (by norm_num))
    have hrp := hLp.trans_le hLR
    have hR₁ : 1 ≤ r := hL₁.trans hLR
    have hR := (Finset.mem_filter.mp hj).2
    have hRN : r ≤ n := hR.2.trans (by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hn₁
        (by linarith only [hlam₁] : 1 - lam₁ ≤ 1))
    have hRS : r ≤ 4 * n ^ (101 / 100 : ℝ) / (2 * B) := by
      have hB' : B ≤ n ^ (1 / 100 : ℝ) := hBn
      apply (le_div_iff₀ (by positivity)).mpr
      rw [show (101 / 100 : ℝ) = 1 + 1 / 100 by norm_num, Real.rpow_add hnp, Real.rpow_one]
      nlinarith only [mul_le_mul_of_nonneg_right hB' hnp.le,
        mul_le_mul_of_nonneg_right hRN (show 0 ≤ 2 * B by positivity), hB, hnp]
    have hLS : L ≤ r * n ^ υ := hLR.trans (le_mul_of_one_le_right hrp.le (hM.trans hυn))
    have hSR : 2 * (r * n ^ υ) ≤ 2 * n ^ (1 - lam₁ + υ) := by
      rw [Real.rpow_add hnp]
      gcongr
      exact hR.2
    have hQr := hQ r hLR
    have hQpos : 0 < scaleR μ r t := by linarith only [hQr]
    have hQupper := (growth t ht 1 r le_rfl hR₁).2.1
    have hQupper' : scaleR μ r t ≤ Real.sqrt r * K₁ := by
      rw [div_one] at hQupper
      exact hQupper.trans (mul_le_mul_of_nonneg_left (hK t ht) (Real.sqrt_nonneg _))
    have hWupper : scaleW μ r t ≤ K₁ ^ 2 * n := by
      have hh := pow_le_pow_left₀ hQpos.le hQupper' 2
      rw [mul_pow, Real.sq_sqrt hrp.le, mul_comm r] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left hRN (sq_nonneg _))
    have hratio : n ^ (1 / 20 - lam₂) ≤ r / L := by
      apply (le_div_iff₀ hLp).mpr
      rw [show L = n ^ (19 / 20 : ℝ) from encounter_layer_eq_rpow hk₀, ← Real.rpow_add hnp,
        show 1 / 20 - lam₂ + 19 / 20 = 1 - lam₂ by ring]
      exact hR.1
    have hpow : n ^ β ≤ (r / L) ^ (1 / 10 : ℝ) := by
      dsimp only [β]
      rw [div_eq_mul_inv, show (10 : ℝ)⁻¹ = 1 / 10 by ring, Real.rpow_mul hnp.le]
      exact Real.rpow_le_rpow (by positivity) hratio (by norm_num)
    obtain ⟨hlo, hup, _⟩ := growth t ht L r hL₁ hLR
    have hh := (encounter_scaleW_ratio μ t L r c hc hLR hLp (by linarith only [hLQ]) hQpos.le hlo
    hup).1
    have hpow₁ : 1 ≤ (r / L) ^ (1 / 10 : ℝ) :=
      Real.one_le_rpow ((one_le_div hLp).mpr hLR) (by norm_num)
    have hpair (X : ℝ) (hX : X ≤ c₀ * n ^ β) :
        X * scaleR μ L t ≤ scaleR μ r t ∧ X * scaleW μ L t ≤ scaleW μ r t := by
      have hX' := hX.trans (mul_le_mul_of_nonneg_left hpow hc₀.le)
      have hXR := hX'.trans (mul_le_mul_of_nonneg_right (min_le_left c (c ^ 2)) (by positivity))
      have hXW : X ≤ c ^ 2 * ((r / L) ^ (1 / 10 : ℝ)) ^ 2 :=
        hX'.trans (mul_le_mul (min_le_right c (c ^ 2)) (by nlinarith only [hpow₁])
          (by positivity) (sq_nonneg c))
      exact ⟨(mul_le_mul_of_nonneg_right hXR (by linarith only [hLQ])).trans hlo,
        (mul_le_mul_of_nonneg_right hXW (sq_nonneg _)).trans hh⟩
    have hP := hpair _ (hk₁ k h₁)
    have hE := hpair (Cp * Real.log n ^ Bp) (by
      have he := mul_le_mul_of_nonneg_left (hk₂ k h₂) hCp.le
      rwa [← mul_assoc, mul_div_cancel₀ _ hCp.ne'] at he)
    exact ⟨hLR, hRN, hRS, hLS, hSR, hQpos, by dsimp only [scaleW]; nlinarith only [hQr],
      hWupper, hP.1, hP.2, hE.1, hE.2⟩

/-- The padded pass-test cuts lie between the problem's exterior faces. -/
theorem resample_end_room {L ρ T₀ : ℕ} (hL : 0 < L) (hρ : 1 ≤ ρ) (a b i : ℤ)
    (ha : ((T₀ : ℝ) + 4) * ((ρ : ℝ) * L) ≤ (((i - a) * L : ℤ) : ℝ))
    (hb : ((T₀ : ℝ) + 4) * ((ρ : ℝ) * L) ≤ (((b - i) * L : ℤ) : ℝ)) :
    a ≤ gridCut ρ i - (T₀ + 3) * ρ ∧ gridCut ρ i + (T₀ + 3) * ρ ≤ b := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hρ' : (0 : ℝ) ≤ ρ := by positivity
  have hc := abs_le.mp (abs_gridCut_sub_le ρ hρ i)
  push_cast at ha hb hc
  rw [← mul_assoc] at ha hb
  have hla := le_of_mul_le_mul_right ha hL'
  have hlb := le_of_mul_le_mul_right hb hL'
  constructor
  · exact_mod_cast (show (a : ℝ) ≤ gridCut ρ i - ((T₀ : ℝ) + 3) * ρ by
      nlinarith only [hla, hc.1, hρ'])
  · exact_mod_cast (show (gridCut ρ i : ℝ) + ((T₀ : ℝ) + 3) * ρ ≤ b by
      nlinarith only [hlb, hc.2, hρ'])

/-- A polynomial bound on the number of fine locations, uniform under horizontal translation. -/
theorem resample_fine_sites_card {n L : ℕ} (hn : 1 ≤ n) (hL : 1 ≤ L) (a b : ℤ)
    (hab : a < b) (hlen : (((b - a) * L : ℤ) : ℝ) ≤ 3 * (n : ℝ) ^ (101 / 100 : ℝ)) :
    ((Finset.Icc a b ×ˢ Finset.Icc (-(n : ℤ) ^ 3) ((n : ℤ) ^ 3)).card : ℝ) ≤
      12 * (n : ℝ) ^ (5 : ℕ) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hab' : (0 : ℝ) ≤ (b : ℝ) - a := by exact_mod_cast sub_nonneg.mpr hab.le
  have hp : (n : ℝ) ^ (101 / 100 : ℝ) ≤ (n : ℝ) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
  have hn₃ : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ hn'
  have hn₂ : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn'
  have hLcard : 0 ≤ b + 1 - a := by omega
  have hn3 : 0 ≤ (n : ℤ) ^ 3 := by positivity
  have hRcard : 0 ≤ (n : ℤ) ^ 3 + 1 - -(n : ℤ) ^ 3 := by omega
  rw [Finset.card_product, Nat.cast_mul, Int.card_Icc, Int.card_Icc,
    ← Int.cast_natCast, Int.toNat_of_nonneg hLcard, ← Int.cast_natCast, Int.toNat_of_nonneg hRcard]
  push_cast at hlen ⊢
  have hA : (b : ℝ) + 1 - a ≤ 4 * (n : ℝ) ^ 2 := by
    linarith only [le_mul_of_one_le_right hab' hL', hlen, hp, hn₂]
  have hB : (n : ℝ) ^ 3 + 1 - -(n : ℝ) ^ 3 ≤ 3 * (n : ℝ) ^ 3 := by linarith only [hn₃]
  calc
    _ ≤ (4 * (n : ℝ) ^ 2) * (3 * (n : ℝ) ^ 3) :=
      mul_le_mul hA hB (by linarith only [hab', hn₃]) (by positivity)
    _ = _ := by ring

end FPPCurvature
