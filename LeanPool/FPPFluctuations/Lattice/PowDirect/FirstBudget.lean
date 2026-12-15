/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowDirect
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Ring

/-! The two ranges of the first-movement supporting-functional budget (power.tex, lines 322–325). -/

public section

open Filter
open scoped Topology

namespace FPPLattice

/-- The probability tests begin at `log n * (log (log n)) ^ 10`. -/
@[expose] noncomputable def powFirstTestRadius (n : ℕ) : ℝ :=
  Real.log n * Real.log (Real.log n) ^ (10 : ℕ)

/-- The movement cutoff grows to infinity, and its logarithm is at least half the
logarithm of the outer logarithmic scale. -/
theorem pow_direct_eventually_first_move_bounds {a : ℝ} (ha : 0 < a) (ha₁ : a < 1) :
    ∀ᶠ n : ℕ in atTop,
      let L := Real.log n
      let U := Real.log L
      let R := (powFirstMove a n : ℝ) / 4
      1 ≤ L ∧ 2 ≤ U ∧ 2 ≤ R ∧ U / 2 ≤ Real.log R ∧
        U - U ^ (a / 200) - Real.log 4 ≤ Real.log R ∧
        (powFirstMove a n : ℝ) / 100 ≤ n := by
  let σ := a / 200
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hσ₁ : σ < 1 := by dsimp [σ]; linarith only [ha₁]
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU := Real.tendsto_log_atTop.comp hL
  have hp := (tendsto_rpow_neg_atTop (sub_pos.mpr hσ₁)).comp hU
  filter_upwards [hL.eventually_ge_atTop 1,
    hU.eventually_ge_atTop (max 2 (4 * Real.log 4)),
    hp.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
    eventually_ge_atTop 2] with n hLn hUn hpn hn
  let L := Real.log n
  let U := Real.log L
  let X := L * Real.exp (-(U ^ σ))
  let R := (powFirstMove a n : ℝ) / 4
  have hU₂ : 2 ≤ U := (le_max_left _ _).trans hUn
  have hU₀ : 0 < U := by linarith only [hU₂]
  have hX : 0 < X := mul_pos (zero_lt_one.trans_le hLn) (Real.exp_pos _)
  have hceil : X ≤ (powFirstMove a n : ℝ) := Nat.le_ceil X
  have hXR : X / 4 ≤ R := div_le_div_of_nonneg_right hceil (by norm_num)
  have hR : 0 < R := (by positivity : 0 < X / 4).trans_le hXR
  have heq : Real.log (X / 4) = U - U ^ σ - Real.log 4 := by
    rw [Real.log_div hX.ne' (by norm_num), Real.log_mul
      (zero_lt_one.trans_le hLn).ne' (Real.exp_ne_zero _), Real.log_exp]
    dsimp only [U]
    ring
  have hbound := Real.log_le_log (by positivity : 0 < X / 4) hXR
  rw [heq] at hbound
  have hpower : U ^ σ ≤ U / 4 := by
    have hh := mul_le_mul_of_nonneg_right hpn.le hU₀.le
    change U ^ (-(1 - σ)) * U ≤ (1 / 4) * U at hh
    have he : U ^ (-(1 - σ)) * U = U ^ σ := by
      conv_lhs => arg 2; rw [← Real.rpow_one U]
      rw [← Real.rpow_add hU₀, show -(1 - σ) + 1 = σ by ring]
    rw [he] at hh
    linarith only [hh]
  have hFour : 4 * Real.log 4 ≤ U := (le_max_right 2 _).trans hUn
  have hhalf : U / 2 ≤ Real.log R := by linarith only [hbound, hpower, hFour]
  have hR₂ : 2 ≤ R := by
    apply (Real.log_le_log_iff (by norm_num) hR).mp
    have hlog₂ : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        (Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ)))
    linarith only [hlog₂, hhalf, hU₂]
  have hXn : X ≤ L := mul_le_of_le_one_right (zero_le_one.trans hLn)
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg hU₀.le _)))
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlast : (powFirstMove a n : ℝ) / 100 ≤ n := by
    have hh := Nat.ceil_lt_add_one hX.le
    change (powFirstMove a n : ℝ) < X + 1 at hh
    linarith only [hh, hXn, Real.log_le_sub_one_of_pos hn₀, hn₀]
  exact ⟨hLn, hU₂, hR₂, hhalf, hbound, hlast⟩

private theorem pow_direct_log_doubling_charge {T r : ℝ} (hr : 2 ≤ r) (hrT : r ≤ T) :
    Real.log 2 ≤ max 0 (Real.log (2 * T) - Real.log (max 2 r)) -
      max 0 (Real.log (2 * T) - Real.log (max 2 (2 * r))) := by
  have hr₀ : 0 < r := by linarith only [hr]
  have hr₂ : 2 ≤ 2 * r := by linarith only [hr]
  have hlog := Real.log_le_log (by positivity : 0 < 2 * r)
    (mul_le_mul_of_nonneg_left hrT (by norm_num : 0 ≤ (2 : ℝ)))
  rw [max_eq_right hr, max_eq_right hr₂, max_eq_right (sub_nonneg.mpr hlog),
    max_eq_right (sub_nonneg.mpr ((Real.log_le_log hr₀ (by linarith only [hr])).trans hlog)),
    Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hr₀.ne']
  linarith

/-- The regularity error below the test radius and the power error above it can
both be paid by a nonnegative antitone budget whose initial value tends to zero. -/
theorem pow_direct_eventually_first_budget {a J H θ : ℝ} (ha : 0 < a) (ha₁ : a < 1)
    (hJ : 0 ≤ J) (hH : 0 ≤ H) (hθ : 0 < θ) :
    ∀ᶠ n : ℕ in atTop,
      let R := (powFirstMove a n : ℝ) / 4
      let T := powFirstTestRadius n
      let L := Real.log n
      let U := Real.log L
      ∃ budget : ℝ → ℝ, Antitone budget ∧ (∀ r, 0 ≤ budget r) ∧ budget R ≤ θ ∧
        (∀ r, R ≤ r → r ≤ T →
          J * (U / 2) ^ (-(a / 50)) ≤ budget r - budget (2 * r)) ∧
        (∀ r, R ≤ r → T ≤ r →
          H * (L / r) ^ (1 / 50 : ℝ) ≤ budget r - budget (2 * r)) := by
  let p : ℝ := 1 / 50
  let σ : ℝ := a / 200
  let c := Real.log 2
  let b := 1 - (2 : ℝ) ^ (-p)
  have hp : 0 < p := by dsimp [p]; norm_num
  have hσ : 0 < σ := by dsimp [σ]; positivity
  have hc : 0 < c := Real.log_pos (by norm_num)
  have hb : 0 < b := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos
  hp))
  have hL : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hU := Real.tendsto_log_atTop.comp hL
  let M := Real.log 8 + 10 / σ + 1
  let Q := J / c * (1 / 2 : ℝ) ^ (-(a / 50)) * M
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hq : Tendsto (fun n : ℕ => Q * Real.log (Real.log n) ^ (-(3 * σ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by positivity : 0 < 3
    * σ)).comp hU).const_mul Q
  have hpow : Tendsto (fun n : ℕ => (H / b) * Real.log (Real.log n) ^ (-(10 * p))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_apply] using ((tendsto_rpow_neg_atTop (by positivity : 0 <
    10 * p)).comp hU).const_mul (H / b)
  filter_upwards [pow_direct_eventually_first_move_bounds ha ha₁,
    (hq.eventually (eventually_lt_nhds (by positivity : 0 < θ / 2))),
    (hpow.eventually (eventually_lt_nhds (by positivity : 0 < θ / 2)))] with n hn hqn hpn
  dsimp only at hn
  obtain ⟨hL₁, hU₂, hR₂, _, hRlog, _⟩ := hn
  let R := (powFirstMove a n : ℝ) / 4
  let T := powFirstTestRadius n
  let L := Real.log n
  let U := Real.log L
  have hL₀ : 0 < L := zero_lt_one.trans_le hL₁
  have hU₁ : 1 ≤ U := by linarith only [hU₂]
  have hU₀ : 0 < U := zero_lt_one.trans_le hU₁
  have hT₀ : 0 < T := by dsimp [T, powFirstTestRadius]; positivity
  let j := J / c * (U / 2) ^ (-(a / 50))
  let low (r : ℝ) := j * max 0 (Real.log (2 * T) - Real.log (max 2 r))
  let high (r : ℝ) := (H / b) * (L / max T (max 2 r)) ^ p
  have hj : 0 ≤ j := by dsimp [j]; positivity
  have hl₀ (r : ℝ) : 0 ≤ low r := mul_nonneg hj (le_max_left _ _)
  have hh₀ (r : ℝ) : 0 ≤ high r := by dsimp [high]; positivity
  have hl : Antitone low := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left (max_le_max_left _ (sub_le_sub_left (Real.log_le_log
      (by linarith only [le_max_left (2 : ℝ) x]) (max_le_max_left _ hxy)) _)) hj
  have hh : Antitone high := by
    intro x y hxy
    have hx : 0 < max T (max 2 x) := hT₀.trans_le (le_max_left _ _)
    apply mul_le_mul_of_nonneg_left _ (div_nonneg hH hb.le)
    exact Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left hL₀.le hx (max_le_max_left _ (max_le_max_left _ hxy))) hp.le
  refine ⟨fun r => low r + high r, fun x y hxy => add_le_add (hl hxy) (hh hxy),
    fun r => add_nonneg (hl₀ r) (hh₀ r), ?_, ?_, ?_⟩
  · have hlogT : Real.log (2 * T) = c + U + 10 * Real.log U := by
      change Real.log (2 * (L * U ^ (10 : ℕ))) = _
      rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (mul_ne_zero hL₀.ne' (pow_ne_zero _ hU₀.ne')),
        Real.log_mul hL₀.ne' (pow_ne_zero _ hU₀.ne'), ← Real.rpow_natCast,
        Real.log_rpow hU₀]
      norm_num [c, U]
      ring_nf
    have hlog8 : Real.log 8 = c + Real.log 4 := by
      rw [show (8 : ℝ) = 2 * 4 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    have hlogU := Real.log_le_rpow_div hU₀.le hσ
    have hUσ : 1 ≤ U ^ σ := Real.one_le_rpow hU₁ hσ.le
    have hdiff : max 0 (Real.log (2 * T) - Real.log (max 2 R)) ≤ M * U ^ σ := by
      rw [max_eq_right hR₂, hlogT]
      apply max_le (by positivity)
      change U - U ^ σ - Real.log 4 ≤ Real.log R at hRlog
      dsimp only [M]
      have hlogU' : 10 * Real.log U ≤ (10 / σ) * U ^ σ :=
        (mul_le_mul_of_nonneg_left hlogU (by norm_num : 0 ≤ (10 : ℝ))).trans_eq (by ring)
      have hlog8' := mul_le_mul_of_nonneg_left hUσ (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 8))
      change c + U + 10 * Real.log U - Real.log R ≤ (Real.log 8 + 10 / σ + 1) * U ^ σ
      linarith only [hlog8, hRlog, hlogU', hlog8']
    have hlow : low R ≤ Q * U ^ (-(3 * σ)) := by
      refine (mul_le_mul_of_nonneg_left hdiff hj).trans_eq ?_
      dsimp only [j, Q]
      rw [div_eq_mul_inv U 2, mul_comm U, Real.mul_rpow (by norm_num : 0 ≤ (2 : ℝ)⁻¹) hU₀.le]
      have he : U ^ (-(a / 50)) * U ^ σ = U ^ (-(3 * σ)) := by
        rw [← Real.rpow_add hU₀]
        congr 1
        dsimp only [σ]
        ring
      rw [← he]
      ring_nf
    have hhigh : high R ≤ (H / b) * U ^ (-(10 * p)) := by
      apply mul_le_mul_of_nonneg_left _ (div_nonneg hH hb.le)
      refine (Real.rpow_le_rpow (by positivity)
        (div_le_div_of_nonneg_left hL₀.le hT₀ (le_max_left _ _)) hp.le).trans_eq ?_
      change (L / (L * U ^ (10 : ℕ))) ^ p = _
      rw [div_mul_eq_div_div, div_self hL₀.ne', one_div, ← Real.rpow_natCast,
        ← Real.rpow_neg hU₀.le, ← Real.rpow_mul hU₀.le]
      congr 1
      ring
    linarith only [hlow, hhigh, hqn, hpn]
  · intro r hr hrT
    have hcharge := mul_le_mul_of_nonneg_left (pow_direct_log_doubling_charge (hR₂.trans hr) hrT) hj
    have he : j * c = J * (U / 2) ^ (-(a / 50)) := by dsimp [j]; field_simp
    rw [he, mul_sub] at hcharge
    change _ ≤ (low r + high r) - (low (2 * r) + high (2 * r))
    have hmono := hh (show r ≤ 2 * r by linarith only [hR₂, hr])
    change _ ≤ low r - low (2 * r) at hcharge
    linarith only [hcharge, hmono]
  · intro r hr hTr
    have hr₂ := hR₂.trans hr
    have hr₀ : 0 < r := by linarith only [hr₂]
    have hr₂' : 2 ≤ 2 * r := by linarith only [hr₂]
    have hTr' : T ≤ 2 * r := hTr.trans (by linarith only [hr₂])
    have he : (L / (2 * r)) ^ p = (L / r) ^ p * (2 : ℝ) ^ (-p) := by
      rw [show L / (2 * r) = L / r * (2 : ℝ)⁻¹ by ring,
        Real.mul_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num), Real.inv_rpow (by
        norm_num)]
    have hcharge : high r - high (2 * r) = H * (L / r) ^ p := by
      dsimp only [high]
      rw [max_eq_right hr₂, max_eq_right hr₂', max_eq_right hTr, max_eq_right hTr', he]
      rw [show H / b * (L / r) ^ p - H / b * ((L / r) ^ p * (2 : ℝ) ^ (-p)) =
        (H / b * b) * (L / r) ^ p by dsimp only [b]; ring, div_mul_cancel₀ _ hb.ne']
    have hmono := hl (show r ≤ 2 * r by linarith only [hr₂])
    change H * (L / r) ^ p ≤ (low r + high r) - (low (2 * r) + high (2 * r))
    linarith only [hcharge, hmono]

end FPPLattice
