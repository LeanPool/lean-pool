/-
Copyright (c) 2026 G. D. Partin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: G. D. Partin
-/

/- Adapted from the MIT-licensed gpartin/LeanQuantumSpeedLimitDerivation. -/
module

public import LeanPool.C19QuantumSpeedLimit.PeriodicPacket
import Mathlib.Data.Fin.Tuple.Reflection

/-! # The exact C19 free band and its largest admissible phase separation -/

@[expose] public section

namespace C19SpeedLimit

open LeanDirac Complex
noncomputable section

private theorem abs_cos_prod_le_one (x y z : ℝ) :
    |Real.cos x * Real.cos y * Real.cos z| ≤ 1 := by
  simp only [abs_mul]
  have hc (q : ℝ) : |Real.cos q| ≤ 1 := abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  have hxy : |Real.cos x| * |Real.cos y| ≤ 1 := by
    simpa using mul_le_mul (hc x) (hc y) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
  simpa using mul_le_mul hxy (hc z) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

private theorem multilinear_lower (x y z : ℝ)
    (hx : -1 ≤ x) (hy : -1 ≤ y) (hz : -1 ≤ z) (hxyz : x * y * z ≤ 1) :
    -2 ≤ x + y + z + x*y + x*z + y*z := by
  nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ 1+x by linarith)
    (show 0 ≤ 1+y by linarith)) (show 0 ≤ 1+z by linarith)]

/-- The six face and twelve edge contributions give this exact trigonometric
polynomial. The mixed cosine products are the edge contributions. -/
theorem c19_symbol_cos (k : LatticeMomentum) :
    let x := Real.cos (k 0)
    let y := Real.cos (k 1)
    let z := Real.cos (k 2)
    c19TransportSymbol k = 48 - 8 * (x + y + z + x*y + x*z + y*z) := by
  dsimp only
  simp only [c19TransportSymbol, c19Character, normSq_one_sub_exp_I, Fin.sum_univ_ofNat]
  norm_num [c19Weight, c19PhaseAngle, Fin.sum_univ_three, c19Coord,
    Real.cos_add, Real.cos_sub, Real.cos_neg, sub_eq_add_neg]
  ring

theorem c19_symbol_upper (k : LatticeMomentum) : c19TransportSymbol k ≤ 64 := by
  rw [c19_symbol_cos]
  linarith [multilinear_lower (Real.cos (k 0)) (Real.cos (k 1)) (Real.cos (k 2))
    (Real.neg_one_le_cos _) (Real.neg_one_le_cos _) (Real.neg_one_le_cos _)
    ((le_abs_self _).trans (abs_cos_prod_le_one _ _ _))]

theorem modalRate_upper (L : ℕ) (k : PeriodicCubicSite L) : modalRate L k ≤ 425 := by
  unfold modalRate
  linarith [c19_symbol_upper (momentum L k)]

/-- The uniform mode and an edge checkerboard on the period-four lattice. -/
def lowMode : PacketMode 4 := (0, 0)
/-- A period-four spatial mode that attains the upper edge of the free band. -/
def highMode : PacketMode 4 := (![2, 2, 0], 1)

theorem lowMode_rate : packetRates 4 lowMode = 361 := by
  have hp : momentum 4 lowMode.1 = 0 := by
    funext i
    simp [momentum, lowMode]
  unfold packetRates modalRate
  rw [hp]
  rw [show c19TransportSymbol (0 : LatticeMomentum) = 0 from c19_transport_symbol_zero, add_zero]

theorem highMode_rate : packetRates 4 highMode = 425 := by
  have hchart : momentum 4 highMode.1 = ![Real.pi, Real.pi, 0] := by
    funext i
    fin_cases i <;> norm_num [momentum, highMode, ZMod.val_ofNat] <;> ring
  unfold packetRates modalRate
  rw [hchart, c19_symbol_cos]
  norm_num [Real.cos_pi]

/-- Strict stability of the complete free matter band, including unpopulated
momentum modes. The upper endpoint is excluded because it has a double root. -/
def StableBand (h : ℝ) : Prop := 0 < h ∧ h ^ 2 * 425 < 4

/-- The marginal timestep at which the top band rate has a double root. -/
def bandTopStep : ℝ := 2 / Real.sqrt 425

theorem bandTopStep_pos : 0 < bandTopStep := by unfold bandTopStep; positivity

theorem bandTopStep_sq : bandTopStep ^ 2 = 4 / 425 := by
  unfold bandTopStep
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 425)]
  norm_num

theorem stableBand_of_interior {h : ℝ} (hp : 0 < h) (hh : h < bandTopStep) : StableBand h := by
  refine ⟨hp, ?_⟩
  have hs := mul_pos (sub_pos.mpr hh) (add_pos bandTopStep_pos hp)
  nlinarith [bandTopStep_sq]

theorem stable_packet_modes (L : ℕ) {h : ℝ} (hs : StableBand h) :
    ∀ k, h^2 * packetRates L k ≤ 4 := by
  intro k
  exact (mul_le_mul_of_nonneg_left (modalRate_upper L k.1) (sq_nonneg h)).trans hs.2.le

theorem tickAngle_monotone_rate (h : ℝ) {A B : ℝ} (hAB : A ≤ B) :
    tickAngle h A ≤ tickAngle h B := by
  unfold tickAngle
  exact Real.arccos_le_arccos (by nlinarith [mul_le_mul_of_nonneg_left hAB (sq_nonneg h)])

theorem tickAngle_eq_twice_arcsin {h K : ℝ}
    (hh : 0 ≤ h) (hK : 0 ≤ K) (hs : h ^ 2 * K ≤ 4) :
    tickAngle h K = 2 * Real.arcsin (h * Real.sqrt K / 2) := by
  let u := h * Real.sqrt K / 2
  have hu : 0 ≤ u := by unfold u; positivity
  have hu2 : u^2 = h ^ 2 * K / 4 := by
    unfold u
    rw [div_pow, mul_pow, Real.sq_sqrt hK]
    norm_num
  have hu1 : u ≤ 1 := by nlinarith [hu2]
  have ha := Real.arcsin_nonneg.mpr hu
  have hb := Real.arcsin_le_pi_div_two u
  have hc : Real.cos (2 * Real.arcsin u) = 1 - h^2*K/2 := by
    rw [Real.cos_two_mul_eq_one_sub, Real.sin_arcsin (by linarith) hu1, hu2]
    ring
  unfold tickAngle
  rw [← hc, Real.arccos_cos (by linarith) (by linarith)]

/-- The eigenphase separation across the entire band is strictly less than
π/3 throughout the strictly stable interval. -/
theorem stableBand_gap_lt {h : ℝ} (hs : StableBand h) :
    tickAngle h 425 - tickAngle h 361 < Real.pi / 3 := by
  let u := h * Real.sqrt 425 / 2
  let r := 19 / Real.sqrt 425
  let v := r * u
  have h425 : 0 < Real.sqrt 425 := by positivity
  have hr : 0 ≤ r := by unfold r; positivity
  have hr2 : r^2 = 361/425 := by
    unfold r
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 425)]
    norm_num
  have hr1 : r ≤ 1 := by nlinarith
  have hu : 0 ≤ u := div_nonneg (mul_nonneg hs.1.le h425.le) (by norm_num)
  have hu2 : u^2 = h^2 * 425 / 4 := by
    unfold u
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 425)]
    norm_num
  have hu1 : u ≤ 1 := by nlinarith [hs.2]
  have hv : 0 ≤ v := by unfold v; positivity
  have hvu : v ≤ u := by dsimp [v]; nlinarith [mul_nonneg hu (sub_nonneg.mpr hr1)]
  have hvdef : v = h * Real.sqrt 361 / 2 := by
    have h19 : Real.sqrt 361 = 19 := by norm_num
    unfold v r u
    rw [h19]
    field_simp
  have hc : r ≤ Real.cos (Real.arcsin u - Real.arcsin v) := by
    have hd : r^2 * (1-u^2) ≤ 1-v^2 := by
      unfold v
      rw [mul_pow]
      nlinarith
    have hroot := Real.sqrt_le_sqrt hd
    rw [Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr] at hroot
    have he := mul_le_mul_of_nonneg_left hroot (Real.sqrt_nonneg (1-u^2))
    have hu12 : 0 ≤ 1-u^2 := by nlinarith
    rw [show Real.sqrt (1-u^2) * (r * Real.sqrt (1-u^2)) = r * (1-u^2) by
      rw [← mul_assoc, mul_comm (Real.sqrt (1-u^2)) r, mul_assoc, ← sq,
        Real.sq_sqrt hu12]] at he
    rw [Real.cos_sub, Real.cos_arcsin, Real.cos_arcsin,
      Real.sin_arcsin (by linarith) hu1, Real.sin_arcsin (by linarith) (hvu.trans hu1)]
    unfold v
    nlinarith
  have hcos : Real.cos (Real.pi/6) < r := by
    rw [Real.cos_pi_div_six]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hnon := Real.sqrt_nonneg 3
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ Real.sqrt 3 / 2 + r by positivity)]
  have hx0 := sub_nonneg.mpr (Real.arcsin_le_arcsin hvu)
  have hxπ : Real.arcsin u - Real.arcsin v ≤ Real.pi := by
    linarith [Real.arcsin_le_pi_div_two u, Real.arcsin_nonneg.mpr hv, Real.pi_pos]
  have hx : Real.arcsin u - Real.arcsin v < Real.pi/6 := by
    by_contra! hh
    have hc' := Real.strictAntiOn_cos.antitoneOn
      (show Real.pi / 6 ∈ Set.Icc 0 Real.pi from ⟨by positivity, by linarith [Real.pi_pos]⟩)
      ⟨hx0,hxπ⟩ hh
    linarith
  rw [tickAngle_eq_twice_arcsin hs.1.le (by norm_num : (0 : ℝ) ≤ 425) hs.2.le,
    tickAngle_eq_twice_arcsin hs.1.le (by norm_num : (0 : ℝ) ≤ 361)
      ((mul_le_mul_of_nonneg_left (by norm_num : (361 : ℝ) ≤ 425) (sq_nonneg h)).trans hs.2.le),
    ← hvdef]
  change 2 * Real.arcsin u - 2 * Real.arcsin v < _
  linarith

/-- The limiting band separation exceeds π/4. The endpoint is used only
for bracketing the strictly interior equality witness. -/
theorem bandTop_gap_gt : Real.pi/4 < tickAngle bandTopStep 425 - tickAngle bandTopStep 361 := by
  have ha : 1 - bandTopStep^2 * 425 / 2 = -1 := by rw [bandTopStep_sq]; norm_num
  have hb : 1 - bandTopStep^2 * 361 / 2 = -(297/425) := by rw [bandTopStep_sq]; norm_num
  unfold tickAngle
  rw [ha, hb, Real.arccos_neg_one, Real.arccos_neg]
  have hcos : (297/425 : ℝ) < Real.cos (Real.pi/4) := by
    rw [Real.cos_pi_div_four]
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    by_contra! hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hh)
      (show 0 ≤ (297/425 : ℝ) + Real.sqrt 2 / 2 by positivity)]
  have hc := Real.arccos_lt_arccos (by norm_num : -1 ≤ (297/425 : ℝ)) hcos
    (Real.cos_le_one _)
  rw [Real.arccos_cos (by positivity : 0 ≤ Real.pi/4) (by linarith [Real.pi_pos])] at hc
  linarith

theorem exists_band_tick_four_step :
    ∃ h, StableBand h ∧ 4 * (tickAngle h 425 - tickAngle h 361) = Real.pi := by
  let f : ℝ → ℝ := fun h => tickAngle h 425 - tickAngle h 361
  have hcont (K : ℝ) : Continuous (fun h : ℝ => tickAngle h K) :=
    Real.continuous_arccos.comp (continuous_const.sub
      (((continuous_id.pow 2).mul_const K).div_const 2))
  have hz : f 0 = 0 := by simp [f, tickAngle]
  have hh : Real.pi/4 ∈ Set.Icc (f 0) (f bandTopStep) :=
    ⟨by rw [hz]; positivity, bandTop_gap_gt.le⟩
  obtain ⟨h,hmem,he⟩ := intermediate_value_Icc bandTopStep_pos.le
    ((hcont 425).sub (hcont 361)).continuousOn hh
  change f h = Real.pi/4 at he
  have hp : 0 < h := by
    rcases hmem.1.eq_or_lt with hzero | hpos
    · subst h
      rw [hz] at he
      linarith [Real.pi_pos]
    · exact hpos
  have hlt : h < bandTopStep := by
    rcases hmem.2.eq_or_lt with htop | hlt
    · subst h
      have hg := bandTop_gap_gt
      change Real.pi/4 < f bandTopStep at hg
      linarith
    · exact hlt
  exact ⟨h, stableBand_of_interior hp hlt, by change 4 * f h = _; rw [he]; ring⟩

end

end C19SpeedLimit
