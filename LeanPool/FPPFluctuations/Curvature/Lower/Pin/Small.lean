/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import LeanPool.FPPFluctuations.Curvature.Found.Useful.Defs
public import LeanPool.FPPFluctuations.Curvature.Lower.Defs.Defs
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.Weights.IsIIDWeights
public import LeanPool.FPPLimitShape.CurvatureVariance.Statements.TimeConstant.IsTimeConstant
import LeanPool.FPPFluctuations.Curvature.Found.Useful.Basic
import LeanPool.FPPFluctuations.Lattice.IntPinLogic.Averaging
import LeanPool.FPPFluctuations.Lattice.PowGain.Costs
import LeanPool.FPPFluctuations.Lattice.PowPinMonge
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The pin change and the average clipped gain on a grid (pl:1549–1560, 1615–1625). -/

public section

namespace FPPCurvature

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open CurvatureVariance FPPLattice

private theorem pin_cost_finite_ae
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ) {κ : ℝ} (hκ : 0 < κ)
    (n : ℕ) (hn : 2 ≤ n) (p b₀ : ℝ)
    (hp : |p| + |(Real.log n ^ 3)⁻¹| ≤ μ.val (pt2 0 1) - κ) :
    ∀ᵐ ω ∂P, ∀ k a : ℤ, ∃ x : ℝ, pinCost n p b₀ k a ω = (x : EReal) := by
  let κ' : ℝ≥0 := ⟨κ, hκ.le⟩
  have hκ' : 0 < κ' := hκ
  obtain ⟨_, _, _, _, hattain⟩ :=
    pow_ae_terminalMin_attained_of_atom_lt_half F hU.exp_moment hU.assumptionW.2
      P hP μ hμ κ' hκ'
  refine ae_all_iff.2 fun k => ae_all_iff.2 fun a => ?_
  let f (y : ℤ) := -(p * ((y : ℝ) - k)) + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a|
  have hprice (y : ℤ) :
      f y = -p * (y : ℝ) + (p * k + (Real.log n ^ 3)⁻¹ * |(y : ℝ) - a|) := by
    dsimp [f]
    ring
  have hf (y y' : ℤ) :
      |f y - f y'| ≤ (μ.val (pt2 0 1) - κ') * |(y : ℝ) - y'| := by
    rw [hprice y, hprice y']
    exact (pow_gain_termCost_lipschitz p (Real.log n ^ 3)⁻¹ (p * k) a y y').trans
      (mul_le_mul_of_nonneg_right hp (abs_nonneg _))
  filter_upwards [(hattain n hn f hf k).2.1] with ω ⟨y, hy⟩
  change ∃ x : ℝ, termCost n ω f (vtx 0 k) - (b₀ : EReal) = (x : EReal)
  rw [hy, ← EReal.coe_sub]
  exact ⟨_, rfl⟩

private theorem pin_cost_eq_centered_pow (μ : PtNorm 1) (n : ℕ)
    (p b₀ : ℝ) (k a : ℤ) (ω : Config 1) :
    pinCost n p b₀ k a ω =
      powPinCost μ n 0 p (Real.log n ^ 3)⁻¹ k a ω + ((n * slopeCost μ 0 - b₀ : ℝ) : EReal) := by
  rw [pinCost_eq_powPinCost]
  simp only [mul_zero, pinCost, sub_eq_add_neg, add_assoc, ← EReal.coe_neg,
    ← EReal.coe_add]
  congr 2
  ring

private theorem pin_clipK_eq_intLagCost (H x y : ℝ) :
    clipK H x y = intLagCost H (x : EReal) (y : EReal) := by
  unfold clipK intLagCost clipH intClipCost
  congr 1
  funext c
  rw [← EReal.coe_add]
  simp only [← EReal.coe_strictMono.monotone.map_min,
    ← EReal.coe_strictMono.monotone.map_max, EReal.toReal_coe]
  rw [min_comm H]

private theorem pin_integral_clipK_eq_intLagCost
    {P : Measure (Config 1)} {X Y : Config 1 → EReal} {H : ℝ}
    (hX : ∀ᵐ ω ∂P, ∃ x : ℝ, X ω = (x : EReal))
    (hY : ∀ᵐ ω ∂P, ∃ y : ℝ, Y ω = (y : EReal)) :
    (∫ ω, clipK H (X ω).toReal (Y ω).toReal ∂P) =
      ∫ ω, intLagCost H (X ω) (Y ω) ∂P := by
  apply integral_congr_ae
  filter_upwards [hX, hY] with ω ⟨x, hx⟩ ⟨y, hy⟩
  rw [hx, hy, EReal.toReal_coe, EReal.toReal_coe, pin_clipK_eq_intLagCost]

/-- Place a grid inside the two windows. Round the first start down from the
upper end of its interval and round the first pin up from the left endpoint.
Each start block accounts for `m` consecutive pins. This is the grid construction
from `Lattice/IntPin.lean`. -/
private theorem pin_exists_grid {R : ℝ} (m : ℕ) (hm : 0 < m)
    (hR : 16 * (m : ℝ) ≤ R) (center : ℝ) :
    ∃ (B : ℕ) (i a : ℤ), i < 0 ∧ R / (16 * (m : ℝ)) ≤ (B : ℝ) ∧
      (∀ u : ℕ, u < B →
        -(R / 2) ≤ ((i - (u : ℤ) * (m : ℤ) : ℤ) : ℝ) ∧
        ((i - (u : ℤ) * (m : ℤ) : ℤ) : ℝ) ≤ -(R / 4)) ∧
      (∀ v : ℕ, v < B * m → |((a + (v : ℤ) : ℤ) : ℝ) - center| ≤ R) := by
  let B : ℕ := ⌊R / (8 * (m : ℝ))⌋₊
  let i : ℤ := ⌊-(R / 4)⌋
  let a : ℤ := ⌈center - R⌉
  have hm₁ : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hR₁ : 16 ≤ R := by linarith only [hm₁, hR]
  have hR₀ : 0 < R := by linarith only [hR₁]
  have hden : 0 < 8 * (m : ℝ) := by positivity
  have hBhi : (B : ℝ) ≤ R / (8 * (m : ℝ)) := Nat.floor_le (by positivity)
  have hBlo : R / (8 * (m : ℝ)) < (B : ℝ) + 1 := Nat.lt_floor_add_one _
  have hBmul : (B : ℝ) * m ≤ R / 8 := by
    have hh := (le_div_iff₀ hden).mp hBhi
    linarith only [hh]
  have hB : R / (16 * (m : ℝ)) ≤ (B : ℝ) := by
    have hden' : 0 < 16 * (m : ℝ) := by positivity
    apply (div_le_iff₀ hden').mpr
    have hh := (div_lt_iff₀ hden).mp hBlo
    linarith only [hh, hR]
  have hi₁ : (i : ℝ) ≤ -(R / 4) := Int.floor_le _
  have hi₂ : -(R / 4) < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have hi : i < 0 := by
    exact_mod_cast (show (i : ℝ) < 0 by linarith only [hi₁, hR₀])
  refine ⟨B, i, a, hi, hB, ?_, ?_⟩
  · intro u hu
    have huB : (u : ℝ) ≤ B := by exact_mod_cast hu.le
    have huHi := (mul_le_mul_of_nonneg_right huB hm₀.le).trans hBmul
    have huLo : 0 ≤ (u : ℝ) * m := by positivity
    push_cast
    constructor <;> linarith only [hi₁, hi₂, huHi, huLo, hR₁]
  · intro v hv
    have hvB : (v : ℝ) ≤ (B : ℝ) * m := by exact_mod_cast hv.le
    have hvHi := hvB.trans hBmul
    have hvLo : (0 : ℝ) ≤ v := Nat.cast_nonneg _
    have ha₁ : center - R ≤ (a : ℝ) := Int.le_ceil _
    have ha₂ : (a : ℝ) < center - R + 1 := Int.ceil_lt_add_one _
    push_cast
    apply abs_le.mpr
    constructor <;> linarith only [ha₁, ha₂, hvHi, hvLo, hR₁]

/-- Apply the landed clipped grid bound after identifying the two lag integrals. -/
private theorem pin_width_le_of_gain
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (μ : PtNorm 1)
    (n : ℕ) (hn : 2 ≤ n) (p b₀ : ℝ) (hlam : 0 ≤ (Real.log n ^ 3)⁻¹)
    {l H : ℝ} (hH : 0 ≤ H) (center : ℤ) (m : ℕ) (hm : 0 < m)
    (hl : 16 * (m : ℝ) ≤ l) {b : ℝ}
    (hb : 4 * ((Real.log n ^ 3)⁻¹ * m) ^ 2 < b)
    (hfinite : ∀ᵐ ω ∂P, ∀ i a : ℤ, ∃ x : ℝ, pinCost n p b₀ i a ω = (x : EReal))
    (hgain : ∀ i a : ℤ, -l / 2 ≤ i → i ≤ -l / 4 → |(a : ℝ) - center| ≤ l →
      (∫ ω, clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
        (pinCost n p b₀ 0 a ω).toReal ∂P) ≤
      (∫ ω, clipK H (pinCost n p b₀ i a ω).toReal (pinCost n p b₀ 0 a ω).toReal ∂P) - b) :
    (b / 256) * l / (m : ℝ) ≤ H ^ 2 := by
  let lam := (Real.log n ^ 3)⁻¹
  let δ : ℝ := lam * m
  let L := pinCost n p b₀
  let Q := powPinCost μ n 0 p lam
  let d : ℝ := n * slopeCost μ 0 - b₀
  have hm₀ : (0 : ℝ) < m := by exact_mod_cast hm
  have hmargin : b / 2 ≤ b - δ ^ 2 := by
    change 4 * δ ^ 2 < b at hb
    linarith only [hb, sq_nonneg δ]
  have hb₀ : 0 < b := (by positivity : 0 ≤ 4 * δ ^ 2).trans_lt hb
  have hL (k a : ℤ) : Measurable (L k a) :=
    (pow_gain_measurable_termCost n _ k).sub_const _
  have hpow : ∀ᵐ ω ∂P,
      (∀ k a : ℤ, ∃ x : ℝ, Q k a ω = (x : EReal)) ∧
      (∀ k a : ℤ, (L k a ω).toReal = (Q k a ω).toReal + d) := by
    filter_upwards [hfinite] with ω hω
    have hrep (k a : ℤ) : Q k a ω = (((L k a ω).toReal - d : ℝ) : EReal) := by
      obtain ⟨x, hx⟩ := hω k a
      have he : L k a ω = Q k a ω + (d : EReal) := pin_cost_eq_centered_pow μ n p b₀ k a ω
      change L k a ω = (x : EReal) at hx
      calc
        Q k a ω = Q k a ω + (d : EReal) - (d : EReal) := EReal.add_sub_cancel_right.symm
        _ = _ := by
          rw [← he, hx, EReal.toReal_coe]
          exact (EReal.coe_sub x d).symm
    refine ⟨fun k a => ⟨_, hrep k a⟩, fun k a => ?_⟩
    rw [hrep, EReal.toReal_coe, sub_add_cancel]
  have hmono (k : ℤ) (hk : k < 0) :
      ∀ᵐ ω ∂P, Monotone fun z : ℤ => (L k z ω).toReal - (L 0 z ω).toReal := by
    filter_upwards [hpow] with ω ⟨hQ, he⟩
    intro a₁ a₂ ha
    rcases ha.lt_or_eq with ha | rfl
    · simp only [he, add_sub_add_right_eq_sub]
      exact pow_pin_monge μ n hn 0 p lam hlam ω hQ k 0 a₁ a₂ hk ha
    · exact le_rfl
  have hLip (k : ℤ) (_hk : k < 0) :
      ∀ᵐ ω ∂P, ∀ z, |(L k (z - (m : ℤ)) ω).toReal - (L k z ω).toReal| ≤ δ := by
    filter_upwards [hpow] with ω ⟨hQ, he⟩
    intro z
    have hh := pow_pin_cost_abs_sub_le μ n hn 0 p lam hlam ω k (z - (m : ℤ)) z
      (hQ _ _) (hQ _ _)
    simpa only [he, add_sub_add_right_eq_sub, Int.cast_sub, Int.cast_natCast, sub_sub_cancel_left,
      abs_neg, abs_of_nonneg hm₀.le] using hh
  have hgain' (i a : ℤ) (hi₁ : -l / 2 ≤ i) (hi₂ : (i : ℝ) ≤ -l / 4)
      (ha : |(a : ℝ) - center| ≤ l) :
      (∫ ω, intLagCost H (L (i - (m : ℤ)) (a - (m : ℤ)) ω) (L 0 a ω) ∂P) + b ≤
        ∫ ω, intLagCost H (L i a ω) (L 0 a ω) ∂P := by
    have hf (k z : ℤ) : ∀ᵐ ω ∂P, ∃ x : ℝ, L k z ω = (x : EReal) :=
      hfinite.mono fun _ hω => hω k z
    have hh := hgain i a hi₁ hi₂ ha
    rw [pin_integral_clipK_eq_intLagCost (hf _ _) (hf 0 a),
      pin_integral_clipK_eq_intLagCost (hf i a) (hf 0 a)] at hh
    exact le_sub_iff_add_le.mp hh
  obtain ⟨B, i, a, hi, hB, hiwindow, hawindow⟩ := pin_exists_grid m hm hl (center : ℝ)
  have hB₀ : (0 : ℝ) < B :=
    (div_pos (show 0 < l by linarith only [hl, hm₀]) (by positivity)).trans_le hB
  have hA₀ : 0 < (B : ℝ) * m := mul_pos hB₀ hm₀
  have hgrid := int_clipped_transfer_grid_bound P hH L hL hfinite hmono
    (B * m) B m i a hi b δ hLip (fun u hu v hv => by
      apply hgain'
      · simpa only [neg_div] using (hiwindow u hu).1
      · simpa only [neg_div] using (hiwindow u hu).2
      · exact hawindow v hv)
  push_cast at hgrid
  have hsum : (B : ℝ) * (b - δ ^ 2) ≤ 8 * H ^ 2 := by
    apply (mul_le_mul_iff_right₀ hA₀).mp
    linarith only [hgrid]
  have hfinal : l / (16 * (m : ℝ)) * (b / 2) ≤ 8 * H ^ 2 :=
    (mul_le_mul hB hmargin (by positivity) hB₀.le).trans hsum
  calc
    _ = (l / (16 * (m : ℝ)) * (b / 2)) / 8 := by ring
    _ ≤ _ := (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by linarith only [hfinal])

private theorem pin_eventually_movement_bounds (movementParameter : Option ℕ)
    (hm : ∀ m, movementParameter = some m → 0 < m) :
    ∀ᶠ n : ℕ in atTop, 0 < planarMovement movementParameter n ∧
      (planarMovement movementParameter n : ℝ) ≤ 2 * Real.log n := by
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  cases movementParameter with
  | none =>
    have hloglog := Real.tendsto_log_atTop.comp hlog
    filter_upwards [firstMove_asymptotics.1.eventually_ge_atTop 1,
      firstMove_asymptotics.2, hloglog.eventually_ge_atTop 1,
      hlog.eventually_ge_atTop 0] with n hpos hmove hll hl
    have hden : 1 ≤ Real.log (Real.log n) ^ 4 := one_le_pow₀ hll
    change 0 < firstMove n ∧ (firstMove n : ℝ) ≤ 2 * Real.log n
    exact ⟨by exact_mod_cast (zero_lt_one.trans_le hpos),
      hmove.1.trans (div_le_self (by positivity) hden)⟩
  | some m =>
    filter_upwards [hlog.eventually_ge_atTop (m : ℝ)] with n hn
    change 0 < m ∧ (m : ℝ) ≤ 2 * Real.log n
    exact ⟨hm m rfl, by linarith only [hn, Nat.cast_nonneg (α := ℝ) m]⟩

private theorem pin_eventually_small_penalty (movementParameter : Option ℕ)
    (hm : ∀ m, movementParameter = some m → 0 < m) {b κ c₀ : ℝ}
    (hb : 0 < b) (hκ : 0 < κ) (hc₀ : 0 < c₀) :
    ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ 0 < planarMovement movementParameter n ∧
      16 * (planarMovement movementParameter n : ℝ) ≤ (n : ℝ) ^ c₀ ∧
      0 ≤ (Real.log n ^ 3)⁻¹ ∧ (Real.log n ^ 3)⁻¹ ≤ κ ∧
      4 * ((Real.log n ^ 3)⁻¹ * (planarMovement movementParameter n : ℝ)) ^ 2 < b := by
  let d : ℝ := min κ (min 1 (b / 8))
  have hd : 0 < d := lt_min hκ (lt_min zero_lt_one (by positivity))
  have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hsmall := ((isLittleO_log_rpow_atTop hc₀).comp_tendsto
    tendsto_natCast_atTop_atTop).bound (show 0 < (1 / 32 : ℝ) by norm_num)
  filter_upwards [eventually_ge_atTop (2 : ℕ), pin_eventually_movement_bounds movementParameter hm,
    hlog.eventually_ge_atTop (max 1 (2 / d)), hsmall] with n hn ⟨hmn, hmove⟩ hlogn hs
  have hlog₁ := (le_max_left 1 (2 / d)).trans hlogn
  have hlog₀ : 0 < Real.log n := zero_lt_one.trans_le hlog₁
  have hdlog := (div_le_iff₀ hd).mp ((le_max_right 1 (2 / d)).trans hlogn)
  have hm₁ : (1 : ℝ) ≤ planarMovement movementParameter n := by exact_mod_cast hmn
  let δ : ℝ := (Real.log n ^ 3)⁻¹ * (planarMovement movementParameter n : ℝ)
  have hδ₀ : 0 ≤ δ := by dsimp [δ]; positivity
  have hδ : δ ≤ d := by
    calc
      δ = (planarMovement movementParameter n : ℝ) / Real.log n ^ 3 := by
        dsimp [δ]
        rw [div_eq_mul_inv, mul_comm]
      _ ≤ d := (div_le_iff₀ (pow_pos hlog₀ 3)).2 (by
        calc
          (planarMovement movementParameter n : ℝ) ≤ 2 * Real.log n := hmove
          _ ≤ (Real.log n * d) * Real.log n :=
            mul_le_mul_of_nonneg_right hdlog hlog₀.le
          _ ≤ d * Real.log n ^ 3 := by
            have hh := mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right (show Real.log n ≤ Real.log n ^ 2 by
                simpa only [pow_two, one_mul] using
                  mul_le_mul_of_nonneg_right hlog₁ hlog₀.le) hlog₀.le) hd.le
            convert hh using 1 <;> ring)
  refine ⟨hn, hmn, ?_, by positivity, ?_, ?_⟩
  · change ‖Real.log n‖ ≤ (1 / 32 : ℝ) * ‖(n : ℝ) ^ c₀‖ at hs
    rw [Real.norm_of_nonneg hlog₀.le, Real.norm_of_nonneg (by positivity)] at hs
    linarith only [hs, hmove]
  · have hh := mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ (Real.log n ^ 3)⁻¹)
    simpa only [mul_one] using hh.trans (hδ.trans (min_le_left _ _))
  · have hδ₁ := hδ.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hδb := hδ.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hh := mul_le_mul_of_nonneg_right hδ₁ hδ₀
    change 4 * δ ^ 2 < b
    nlinarith only [hh, hδb, hb]

/-- `p:small` (pl:1549–1560), for both choices of movement, given the clipped gain. -/
theorem pin_small_of_contactBound_of_inputs
    (h_pin_clip_gain_of_contactBound : ∀
        (F : Measure ℝ≥0) [IsProbabilityMeasure F] (_hU : UsefulLaw F)
        (P : Measure (Config 1)) [IsProbabilityMeasure P] (_hP : IsIIDWeights P F)
        (μ : PtNorm 1) (_hμ : IsTimeConstant P μ)
        (c₀ C₀ κ : ℝ) (_hc₀ : 0 < c₀) (_hC₀ : 0 < C₀) (_hκ : 0 < κ),
        ∃ b : ℝ, 0 < b ∧ ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
          (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
          ContactBound P μ a →
          ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
          let m := planarMovement movementParameter n
          ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
            (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
            |p| ≤ μ.val (pt2 0 1) - 2 * κ →
            (∀ y : ℝ, |y - a₀| ≤ 3 * l →
              |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
            H₀ ≤ H → H ≤ ε * l →
            (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
              (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
                Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
            ∀ i a : ℤ, -l / 2 ≤ i → i ≤ -l / 4 → |(a : ℝ) - a₀| ≤ l →
              Integrable (fun ω => clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
                (pinCost n p b₀ 0 a ω).toReal) P ∧
              Integrable (fun ω => clipK H (pinCost n p b₀ i a ω).toReal
                (pinCost n p b₀ 0 a ω).toReal) P ∧
              (∫ ω, clipK H (pinCost n p b₀ (i - m) (a - m) ω).toReal
                  (pinCost n p b₀ 0 a ω).toReal ∂P) ≤
                (∫ ω, clipK H (pinCost n p b₀ i a ω).toReal (pinCost n p b₀ 0 a ω).toReal ∂P) - b)
    (F : Measure ℝ≥0) [IsProbabilityMeasure F] (hU : UsefulLaw F)
    (P : Measure (Config 1)) [IsProbabilityMeasure P] (hP : IsIIDWeights P F)
    (μ : PtNorm 1) (hμ : IsTimeConstant P μ)
    (c₀ C₀ κ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hκ : 0 < κ) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ (a : ℝ) (movementParameter : Option ℕ),
      (match movementParameter with | none => 0 < a | some m => a = 200 ∧ m₀ ≤ m) →
      ContactBound P μ a →
      ∃ c : ℝ, 0 < c ∧ ∃ H₀ ε : ℝ, 0 < H₀ ∧ 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
      ∀ (l : ℝ) (a₀ : ℤ) (p b₀ H : ℝ),
        (n : ℝ) ^ c₀ ≤ l → l ≤ C₀ * n → |(a₀ : ℝ)| ≤ C₀ * n →
        |p| ≤ μ.val (pt2 0 1) - 2 * κ →
        (∀ y : ℝ, |y - a₀| ≤ 3 * l →
          |deriv (slopeCost μ) (y / n) - p| ≤ (Real.log n ^ 40)⁻¹) →
        H₀ ≤ H → H ≤ ε * l →
        (∀ i a : ℤ, |(i : ℝ)| ≤ l → |(a : ℝ) - a₀| ≤ l →
          (19 / 20 : ℝ≥0∞) ≤ P {ω | pinCost n p b₀ i a ω ∈
            Set.Icc (((-(H / 4)) : ℝ) : EReal) ((H / 4 : ℝ) : EReal)}) →
        c * l / (planarMovement movementParameter n : ℝ) ≤ H ^ 2 := by
  obtain ⟨b, hb, m₀, hm₀, hclip⟩ :=
    h_pin_clip_gain_of_contactBound F hU P hP μ hμ c₀ C₀ κ hc₀ hC₀ hκ
  refine ⟨m₀, hm₀, fun a movementParameter hchoice hcontact => ?_⟩
  obtain ⟨H₀, ε, hH₀, hε, n₀, hclip⟩ := hclip a movementParameter hchoice hcontact
  have hm : ∀ m, movementParameter = some m → 0 < m := by
    intro m he
    rw [he] at hchoice
    exact (zero_lt_one.trans_le hm₀).trans_le hchoice.2
  obtain ⟨N, hN⟩ := eventually_atTop.1 (pin_eventually_small_penalty movementParameter hm hb hκ hc₀)
  refine ⟨b / 256, by positivity, H₀, ε, hH₀, hε, max n₀ N, ?_⟩
  intro n hn l a₀ p b₀ H hl hln ha₀ hp hderiv hlarge hsmall hprob
  obtain ⟨hn₂, hmn, hml, hlam, hlamκ, herr⟩ := hN n ((le_max_right n₀ N).trans hn)
  have hfinite := pin_cost_finite_ae F hU P hP μ hμ hκ n hn₂ p b₀ (by
    rw [abs_of_nonneg hlam]
    linarith only [hp, hlamκ])
  apply pin_width_le_of_gain P μ n hn₂ p b₀ hlam (hH₀.le.trans hlarge) a₀
    (planarMovement movementParameter n) hmn (hml.trans hl) herr hfinite
  intro i z hi₁ hi₂ hz
  exact (hclip n ((le_max_left n₀ N).trans hn) l a₀ p b₀ H hl hln ha₀ hp hderiv
    hlarge hsmall hprob i z hi₁ hi₂ hz).2.2

end FPPCurvature
