/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVGoodExteriorClearance

/-! # DV bridge comparison scales -/

@[expose] public section

namespace PathLaws.LastPassage

/-- The mesh choice in Dauvergne–Virág (67) makes the squared physical
spacing divided by cell time at least the sixth power of the component cap scale. -/
theorem dv_bridge_mesh_scale {k ℓ : ℕ} {t γ : ℝ}
    (hk : 3 ≤ k) (ht : 0 < t)
    (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ) :
    0 < ℓ ∧ 0 < t / (ℓ : ℝ) ∧
    ((k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)) ^ 2 / (t / ℓ) ≥
      ((k : ℝ) ^ (γ / 12)) ^ 6 := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hp : 0 < (k : ℝ) ^ ((2 : ℝ) / 3 + γ) := Real.rpow_pos_of_pos hkpos _
  have hlreal : (0 : ℝ) < ℓ := lt_of_lt_of_le (mul_pos ht hp) hmesh
  have hl : 0 < ℓ := by exact_mod_cast hlreal
  refine ⟨hl, div_pos ht hlreal, ?_⟩
  -- The mesh lower bound cancels the time parameter.
  have hratio : (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ (ℓ : ℝ) / t :=
    (le_div_iff₀ ht).2 (by nlinarith [hmesh])
  have hpow : ((k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)) ^ 2 *
      (k : ℝ) ^ ((2 : ℝ) / 3 + γ) = ((k : ℝ) ^ (γ / 12)) ^ 6 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le,
      ← Real.rpow_add hkpos, ← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
    congr 1; ring
  have hm := mul_le_mul_of_nonneg_left hratio
    (sq_nonneg ((k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4)))
  rw [hpow] at hm
  convert hm using 1; field_simp

/-- The strict component-size cutoff in Dauvergne–Virág (47) is exactly
an integer threshold one above the floor of the real cap. -/
theorem dv_bridge_integer_cap {U : ℝ} (hU : 0 ≤ U) (M : ℕ) :
    U < M ↔ Nat.floor U + 1 ≤ M := by
  rw [← Nat.floor_lt hU]
  omega

/-- The cell length required by `good_exterior_conditioned_clearance` follows
from the mesh hypothesis in Dauvergne–Virág (59). -/
theorem dv_bridge_cell_time {k ℓ : ℕ} {t γ : ℝ}
    (hk : 3 ≤ k) (ht : 0 < t)
    (hmesh : t * (k : ℝ) ^ ((2 : ℝ) / 3 + γ) ≤ ℓ) :
    t / (ℓ : ℝ) ≤ (k : ℝ) ^ (-(2 : ℝ) / 3 - γ) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hp : 0 < (k : ℝ) ^ ((2 : ℝ) / 3 + γ) := Real.rpow_pos_of_pos hkpos _
  have hl : (0 : ℝ) < ℓ := lt_of_lt_of_le (mul_pos ht hp) hmesh
  have hi : (k : ℝ) ^ (-(2 : ℝ) / 3 - γ) =
      ((k : ℝ) ^ ((2 : ℝ) / 3 + γ))⁻¹ := by
    rw [show -(2 : ℝ) / 3 - γ = -((2 : ℝ) / 3 + γ) by ring,
      Real.rpow_neg hkpos.le]
  rw [hi, div_le_iff₀ hl]
  exact (le_inv_mul_iff₀ hp).2 (by nlinarith [hmesh])

/-- The dimensionless spacing in Dauvergne–Virág (47), at rank `2 * k`,
corresponds exactly to physical spacing `q * δ`. -/
theorem dv_bridge_dimensionless_spacing {k : ℕ} (hk : 3 ≤ k) (γ q : ℝ) :
    (q * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)) *
      ((2 * k : ℕ) : ℝ) ^ (-(1 : ℝ) / 3) =
    q * (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  push_cast
  rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hkpos.le]
  have htwo : (2 : ℝ) ^ ((1 : ℝ) / 3) * 2 ^ (-(1 : ℝ) / 3) = 1 := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    norm_num
  have hkpow : (k : ℝ) ^ (-γ / 4) * (k : ℝ) ^ (-(1 : ℝ) / 3) =
      (k : ℝ) ^ (-(1 : ℝ) / 3 - γ / 4) := by
    rw [← Real.rpow_add hkpos]
    congr 1; ring
  calc
    _ = q * ((2 : ℝ) ^ ((1 : ℝ) / 3) * 2 ^ (-(1 : ℝ) / 3)) *
        ((k : ℝ) ^ (-γ / 4) * (k : ℝ) ^ (-(1 : ℝ) / 3)) := by ring
    _ = _ := by rw [htwo, hkpow]; ring

/-- The component cap scale in Dauvergne–Virág Lemma 7.3 is positive,
and its integer floor is at least one. -/
theorem dv_bridge_component_cap_positive {k : ℕ} {γ : ℝ}
    (hk : 3 ≤ k) (hγ : 0 ≤ γ) :
    1 ≤ (k : ℝ) ^ (γ / 12) ∧ 1 ≤ Nat.floor ((k : ℝ) ^ (γ / 12)) := by
  have hkone : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hU : 1 ≤ (k : ℝ) ^ (γ / 12) := Real.one_le_rpow hkone (by positivity)
  exact ⟨hU, Nat.le_floor (by simpa using hU)⟩

/-- For the choices in Dauvergne–Virág Lemma 7.3, the floor cap and
`b = U²` satisfy the budget in `good_exterior_conditioned_clearance`. -/
theorem dv_bridge_clearance_budget {k : ℕ} {γ : ℝ}
    (hk : 3 ≤ k) (hγ : 0 ≤ γ) :
    let U := (k : ℝ) ^ (γ / 12)
    let m := Nat.floor U
    1 ≤ U ^ 2 ∧ U ^ 2 ≤ (k : ℝ) ^ (γ / 4) / (m : ℝ) := by
  dsimp only
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hU := (dv_bridge_component_cap_positive hk hγ).1
  have hm := (dv_bridge_component_cap_positive hk hγ).2
  have hmpos : (0 : ℝ) < (Nat.floor ((k : ℝ) ^ (γ / 12)) : ℝ) := by
    exact_mod_cast (by omega : 0 < Nat.floor ((k : ℝ) ^ (γ / 12)))
  have hfloor := Nat.floor_le (show 0 ≤ (k : ℝ) ^ (γ / 12) by positivity)
  -- The floor is at most U, and the budget numerator is U cubed.
  have hcube : ((k : ℝ) ^ (γ / 12)) ^ 3 = (k : ℝ) ^ (γ / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
    congr 1; ring
  constructor
  · nlinarith
  · apply (le_div_iff₀ hmpos).2
    rw [← hcube]
    nlinarith [sq_nonneg ((k : ℝ) ^ (γ / 12))]

/-- A sufficiently large universal cutoff in Dauvergne–Virág Lemma 7.3
makes the logarithmic scale exceed any fixed threshold and the rank exceed
any fixed lower bound. -/
theorem dv_bridge_cutoff_large (H : ℝ) (hH : 0 ≤ H) (N : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      H < γ * Real.log (k : ℝ) ∧ N < k := by
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hbase : 0 < Real.log (Real.log (3 : ℝ)) := Real.log_pos hlog3
  have hlogN : 0 ≤ Real.log (N : ℝ) := Real.log_natCast_nonneg N
  let c := (2 * Real.log (N : ℝ) + H + 1) / Real.log (Real.log (3 : ℝ))
  have hc : 0 < c := div_pos (by linarith) hbase
  refine ⟨c, hc, ?_⟩
  intro k γ hk hγ hcut
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) < k := by linarith
  have hlk : 0 < Real.log (k : ℝ) := Real.log_pos hk1
  have hlogmono : Real.log (3 : ℝ) ≤ Real.log (k : ℝ) :=
    Real.log_le_log (by norm_num) hk3
  have hloglog : Real.log (Real.log (3 : ℝ)) ≤ Real.log (Real.log (k : ℝ)) :=
    Real.log_le_log (by linarith) hlogmono
  have hA : c * Real.log (Real.log (3 : ℝ)) < γ * Real.log (k : ℝ) := by
    have h := (div_lt_iff₀ hlk).1 hcut
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hloglog hc.le) h
  have hcval : c * Real.log (Real.log (3 : ℝ)) =
      2 * Real.log (N : ℝ) + H + 1 := by dsimp [c]; field_simp
  rw [hcval] at hA
  -- A bounded rank would contradict the upper bound γ ≤ 2.
  refine ⟨by linarith, ?_⟩
  by_contra hn
  have hkn : (k : ℝ) ≤ N := by exact_mod_cast (Nat.le_of_not_gt hn)
  have hln : Real.log (k : ℝ) ≤ Real.log (N : ℝ) := Real.log_le_log (by linarith) hkn
  have hm := mul_le_mul_of_nonneg_right hγ hlk.le
  nlinarith

/-- The floor cap from Dauvergne–Virág Lemma 7.3 leaves a separating rank
when the rank exceeds sixteen. -/
theorem dv_bridge_component_cap_separation {k : ℕ} {γ : ℝ}
    (hk : 16 < k) (hγ : γ ≤ 2) :
    4 * Nat.floor ((k : ℝ) ^ (γ / 12)) < k := by
  have hkreal : (16 : ℝ) < k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hkone : (1 : ℝ) ≤ k := by linarith
  have hU : (k : ℝ) ^ (γ / 12) ≤ (k : ℝ) ^ ((1 : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le hkone (by linarith)
  have hspos : 0 < (k : ℝ) ^ ((1 : ℝ) / 2) := Real.rpow_pos_of_pos hkpos _
  have hsq : ((k : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le]
    norm_num
  have hs : 4 < (k : ℝ) ^ ((1 : ℝ) / 2) := by nlinarith
  -- Compare U with the square root and then round U down.
  have hf := Nat.floor_le (show 0 ≤ (k : ℝ) ^ (γ / 12) by positivity)
  have hr : (4 : ℝ) * (Nat.floor ((k : ℝ) ^ (γ / 12)) : ℝ) < k := by
    nlinarith
  exact_mod_cast hr

/-- The strict cutoff in Dauvergne–Virág Lemma 7.3 supplies the numerical
hypotheses of `good_exterior_conditioned_clearance` for `m = floor U`
and `b = U²`. -/
theorem dv_bridge_clearance_scales :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      let U := (k : ℝ) ^ (γ / 12)
      let m := Nat.floor U
      0 ≤ γ ∧ 1 ≤ m ∧ 4 * m < k ∧ 1 ≤ U ^ 2 ∧
      U ^ 2 ≤ (k : ℝ) ^ (γ / 4) / (m : ℝ) ∧
      4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
        ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3)))) ≤
        γ * Real.log k := by
  let H : ℝ := 4 * Real.log (1 + 3 / ((3 * Real.pi / 2) ^ ((2 : ℝ) / 3) *
    ((2 : ℝ) ^ ((2 : ℝ) / 3) - ((3 : ℝ) / 2) ^ ((2 : ℝ) / 3))))
  obtain ⟨c, hc, hcut⟩ := dv_bridge_cutoff_large (max H 0) (le_max_right H 0) 16
  refine ⟨c, hc, ?_⟩
  intro k γ hk hγ hcutoff
  obtain ⟨hA, hk16⟩ := hcut k γ hk hγ hcutoff
  have hl : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  have hγpos : 0 < γ := by
    have : 0 < γ * Real.log (k : ℝ) := lt_of_le_of_lt (le_max_right H 0) hA
    exact pos_of_mul_pos_left this hl.le
  have hcap := dv_bridge_component_cap_positive hk hγpos.le
  have hbudget := dv_bridge_clearance_budget hk hγpos.le
  dsimp only at hbudget ⊢
  exact ⟨hγpos.le, hcap.2, dv_bridge_component_cap_separation hk16 hγ,
    hbudget.1, hbudget.2, le_trans (le_max_left H 0) hA.le⟩

/-- The integer threshold in Dauvergne–Virág (47) loses at most one
when the real component cap is rounded up, and its sixth-floor exponent
loses at most five before division by two. -/
theorem dv_bridge_component_floor_bounds {U : ℝ} (hU : 0 ≤ U) :
    U < (Nat.floor U + 1 : ℕ) ∧ (Nat.floor U + 1 : ℕ) ≤ U + 1 ∧
    (Nat.floor U + 1 : ℕ) ≤ 6 * ((Nat.floor U + 1) / 6) + 5 := by
  refine ⟨Nat.lt_succ_floor U, ?_, ?_⟩
  · push_cast; linarith [Nat.floor_le hU]
  · omega

/-- Under the strict cutoff, the dimensionless spacings for physical
spacings `δ` and `5δ` both lie in the range of Dauvergne–Virág (47). -/
theorem dv_bridge_component_spacings :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      (0 < (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4) ∧
        (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4) ≤ 1) ∧
      (0 < 5 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4) ∧
        5 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4) ≤ 1) := by
  obtain ⟨c, hc, hcut⟩ := dv_bridge_cutoff_large (4 * Real.log 10)
    (by positivity) 0
  refine ⟨c, hc, ?_⟩
  intro k γ hk hγ hcutoff
  have hA := (hcut k γ hk hγ hcutoff).1
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have htwo : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have he : (k : ℝ) ^ (-γ / 4) ≤ 1 / 10 := by
    -- The cutoff makes the exponential factor at most one tenth.
    rw [Real.rpow_def_of_pos hkpos]
    have he' : Real.exp (Real.log (k : ℝ) * (-γ / 4)) ≤ Real.exp (-Real.log 10) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 10)] at he'
    simpa using he'
  have hpow : 0 < (k : ℝ) ^ (-γ / 4) := Real.rpow_pos_of_pos hkpos _
  have htwo_pos : 0 < (2 : ℝ) ^ ((1 : ℝ) / 3) := by positivity
  constructor <;> constructor
  · positivity
  · nlinarith
  · positivity
  · nlinarith

/-- The channel union in Dauvergne–Virág (68) uses at most `2 * k * ℓ`
row-cell pairs. -/
theorem dv_bridge_row_cell_count {k ℓ : ℕ} (s : Finset (Fin (2 * k) × Fin ℓ)) :
    s.card ≤ 2 * k * ℓ := by
  calc
    s.card ≤ Finset.univ.card := Finset.card_le_univ s
    _ = 2 * k * ℓ := by simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin]

/-- The strict cutoff in Dauvergne–Virág Lemma 7.3 makes the scale
`A = γ log k` dominate both a fixed constant and `log log k`, while
`U = exp (A / 12)` dominates `log k` by any fixed factor. -/
theorem dv_bridge_cutoff_log_scales (R : ℝ) (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      R < γ * Real.log (k : ℝ) ∧
      R * Real.log (Real.log (k : ℝ)) < γ * Real.log (k : ℝ) ∧
      R * Real.log (k : ℝ) ≤ (k : ℝ) ^ (γ / 12) := by
  obtain ⟨c₀, hc₀, hlarge⟩ := dv_bridge_cutoff_large (2 * R) (by positivity) 0
  let c := max c₀ (max R 24)
  have hc : 0 < c := lt_of_lt_of_le hc₀ (le_max_left _ _)
  refine ⟨c, hc, ?_⟩
  intro k γ hk hγ hcut
  have hkreal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
  have hl3 : 1 < Real.log (3 : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hlone : 1 < Real.log (k : ℝ) :=
    lt_of_lt_of_le hl3 (Real.log_le_log (by norm_num) hkreal)
  have hll : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hlone
  have hc₀le : c₀ ≤ c := le_max_left _ _
  have hRle : R ≤ c := (le_max_left R 24).trans (le_max_right _ _)
  have h24 : (24 : ℝ) ≤ c := (le_max_right R 24).trans (le_max_right _ _)
  have hcut₀ : c₀ * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ :=
    lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hc₀le hll.le) hl.le) hcut
  have hA : 2 * R < γ * Real.log (k : ℝ) := (hlarge k γ hk hγ hcut₀).1
  have hmain := (div_lt_iff₀ hl).1 hcut
  have hsmall : R * Real.log (Real.log (k : ℝ)) < γ * Real.log (k : ℝ) :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hRle hll.le) hmain
  have hlog : R < Real.log (k : ℝ) := by
    have h := mul_le_mul_of_nonneg_right hγ hl.le
    nlinarith
  have hexp : Real.exp (2 * Real.log (Real.log (k : ℝ))) ≤
      (k : ℝ) ^ (γ / 12) := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < k)]
    apply Real.exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_right h24 hll.le
    nlinarith
  have hsq : Real.exp (2 * Real.log (Real.log (k : ℝ))) =
      (Real.log (k : ℝ)) ^ 2 := by
    rw [show (2 : ℝ) * Real.log (Real.log (k : ℝ)) =
      Real.log (Real.log (k : ℝ)) + Real.log (Real.log (k : ℝ)) by ring,
      Real.exp_add, Real.exp_log hl]
    ring
  rw [hsq] at hexp
  exact ⟨by linarith, hsmall, by nlinarith⟩

/-- The cutoff in Dauvergne–Virág Lemma 7.3 makes the squared cap exceed
the fixed logarithmic threshold required in Step 4. -/
theorem dv_bridge_cutoff_square (β : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (k : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      β * Real.log (k : ℝ) < ((k : ℝ) ^ (γ / 12)) ^ 2 := by
  let R := max (β + 1) 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨c, hc, hs⟩ := dv_bridge_cutoff_log_scales R hR
  refine ⟨c, hc, ?_⟩
  intro k γ hk hγ hcut
  have hL : 1 < Real.log (k : ℝ) := by
    have h3 : 1 < Real.log (3 : ℝ) := by
      exact (Real.lt_log_iff_exp_lt (by norm_num)).2
        (lt_trans Real.exp_one_lt_d9 (by norm_num))
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hU := (hs k γ hk hγ hcut).2.2
  have hRβ : β + 1 ≤ R := le_max_left _ _
  have hR1 : 1 ≤ R := le_max_right _ _
  have hU1 : 1 ≤ (k : ℝ) ^ (γ / 12) := by nlinarith
  have hsq : (k : ℝ) ^ (γ / 12) ≤ ((k : ℝ) ^ (γ / 12)) ^ 2 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr hRβ) (by linarith : 0 ≤ Real.log (k : ℝ))]

/-- The logarithms of the conditional clearance term in Dauvergne–Virág
(61) and channel term in (67)–(68), including a factor two for their sum, are
absorbed by one exponential rate. -/
theorem dv_bridge_conditional_log_absorption (B D : ℝ) (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (k : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      let U := (k : ℝ) ^ (γ / 12)
      Real.log (16 * (k : ℝ)) - U ^ 4 / 64 ≤ -d * γ * U ∧
      Real.log (4 * (k : ℝ)) + B * U - D * U ^ 6 ≤ -d * γ * U := by
  let R : ℝ := 1024 + (B + 2) / D
  have hR : 0 < R := by dsimp [R]; positivity
  have hR1024 : 1024 ≤ R := by
    dsimp [R]
    have h := div_nonneg (show 0 ≤ B + 2 by linarith) hD.le
    linarith
  have hRD : B + 2 ≤ D * R := by
    dsimp [R]
    have : 0 ≤ D * 1024 := by positivity
    field_simp
    nlinarith
  obtain ⟨c, hc, hscale⟩ := dv_bridge_cutoff_log_scales R hR
  refine ⟨c, 1 / 1024, hc, by norm_num, ?_⟩
  intro k γ hk hγ hcut
  obtain ⟨hA, _, hUlog⟩ := hscale k γ hk hγ hcut
  let U : ℝ := (k : ℝ) ^ (γ / 12)
  let L : ℝ := Real.log (k : ℝ)
  have hkreal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hL : 1 < L := by
    dsimp [L]
    have hl3 : 1 < Real.log (3 : ℝ) := by
      apply (Real.lt_log_iff_exp_lt (by norm_num)).2
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_lt_of_le hl3 (Real.log_le_log (by norm_num) hkreal)
  change R * L ≤ U at hUlog
  have hU : R ≤ U := by nlinarith
  have hγpos : 0 < γ := by
    have : 0 < γ * L := lt_trans hR hA
    exact pos_of_mul_pos_left this (by linarith : 0 ≤ L)
  have hlog16 : Real.log (16 * (k : ℝ)) ≤ 17 * L := by
    rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hkpos.ne']
    have h := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 16)
    nlinarith
  have hlog4 : Real.log (4 * (k : ℝ)) ≤ 5 * L := by
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) hkpos.ne']
    have h := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 4)
    nlinarith
  have hU4 : 4 * U ≤ U ^ 4 := by nlinarith [sq_nonneg (U ^ 2 - 1)]
  have hU6 : U ^ 2 ≤ U ^ 6 := by
    have h := sq_nonneg (U ^ 3 - U)
    nlinarith [sq_nonneg (U ^ 2 - 1)]
  have hquad : (B + 2) * U ≤ D * U ^ 2 := by
    have hDU : B + 2 ≤ D * U := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hDU) (le_of_lt (show 0 < U by linarith))]
  have hγU : γ * U ≤ 2 * U := mul_le_mul_of_nonneg_right hγ (by linarith)
  have hlogU : 17 * L ≤ U / 32 := by nlinarith
  have hDpow : D * U ^ 2 ≤ D * U ^ 6 := mul_le_mul_of_nonneg_left hU6 hD.le
  dsimp only
  change Real.log (16 * (k : ℝ)) - U ^ 4 / 64 ≤ -(1 / 1024) * γ * U ∧
    Real.log (4 * (k : ℝ)) + B * U - D * U ^ 6 ≤ -(1 / 1024) * γ * U
  constructor <;> nlinarith

/-- The conditional clearance from Dauvergne–Virág (61) and `2 * k * ℓ`
channel-union prefactor from (67)–(68) are absorbed into one exponential. -/
theorem dv_bridge_conditional_absorption (B D : ℝ) (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (k ℓ : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      let U := (k : ℝ) ^ (γ / 12)
      8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) +
        2 * (k : ℝ) * ℓ * Real.exp (B * U - D * U ^ 6) ≤
          (ℓ : ℝ) * Real.exp (-d * γ * U) := by
  obtain ⟨c, d, hc, hd, hlog⟩ := dv_bridge_conditional_log_absorption B D hB hD
  refine ⟨c, d, hc, hd, ?_⟩
  intro k ℓ γ hk hγ hcut
  obtain ⟨h₁, h₂⟩ := hlog k γ hk hγ hcut
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have he₁ := Real.exp_le_exp.mpr h₁
  have he₂ := Real.exp_le_exp.mpr h₂
  rw [show Real.log (16 * (k : ℝ)) - ((k : ℝ) ^ (γ / 12)) ^ 4 / 64 =
      Real.log (16 * (k : ℝ)) + (-(((k : ℝ) ^ (γ / 12)) ^ 4) / 64) by ring,
    Real.exp_add, Real.exp_log (by positivity)] at he₁
  rw [show Real.log (4 * (k : ℝ)) + B * (k : ℝ) ^ (γ / 12) -
      D * ((k : ℝ) ^ (γ / 12)) ^ 6 =
      Real.log (4 * (k : ℝ)) + (B * (k : ℝ) ^ (γ / 12) -
        D * ((k : ℝ) ^ (γ / 12)) ^ 6) by ring,
    Real.exp_add, Real.exp_log (by positivity)] at he₂
  have hl : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h₁' := mul_le_mul_of_nonneg_left he₁ hl
  have h₂' := mul_le_mul_of_nonneg_left he₂ hl
  dsimp only
  nlinarith

/-- The logarithmic powers appearing in the component estimate (47) are
absorbed after retaining the exact integer sixth-floor loss. Here `B` bounds
the fixed logarithmic constants in that estimate. -/
theorem dv_bridge_component_log_model (B : ℝ) (hB : 0 ≤ B) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (k : ℕ) (γ : ℝ), 3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      let A := γ * Real.log (k : ℝ)
      let U := (k : ℝ) ^ (γ / 12)
      let m := Nat.floor U
      Real.log (2 * (k : ℝ)) + (m : ℝ) * (A / 12 +
          Real.log (Real.log (k : ℝ)) + B) +
        3 * ((m / 6 : ℕ) : ℝ) * (B - A / 4) ≤ -d * γ * U := by
  let R : ℝ := 10000 * (B + 1)
  have hR : 0 < R := by dsimp [R]; positivity
  have hRbig : 10000 ≤ R := by dsimp [R]; nlinarith
  obtain ⟨c, hc, hscale⟩ := dv_bridge_cutoff_log_scales R hR
  refine ⟨c, 1 / 1000, hc, by norm_num, ?_⟩
  intro k γ hk hγ hcut
  obtain ⟨hA, hll, hUlog⟩ := hscale k γ hk hγ hcut
  let L := Real.log (k : ℝ)
  let A := γ * L
  let U := (k : ℝ) ^ (γ / 12)
  let m := Nat.floor U
  let J : ℝ := ((m / 6 : ℕ) : ℝ)
  have hkreal : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hkpos : (0 : ℝ) < k := by linarith
  have hL : 1 < L := by
    dsimp [L]
    have hl3 : 1 < Real.log (3 : ℝ) := by
      apply (Real.lt_log_iff_exp_lt (by norm_num)).2
      exact lt_trans Real.exp_one_lt_d9 (by norm_num)
    exact lt_of_lt_of_le hl3 (Real.log_le_log (by norm_num) hkreal)
  change R < A at hA
  change R * Real.log L < A at hll
  change R * L ≤ U at hUlog
  have hU : R ≤ U := by nlinarith
  have hγpos : 0 < γ := by
    have : 0 < γ * L := lt_trans hR hA
    exact pos_of_mul_pos_left this (by linarith : 0 ≤ L)
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have hlogsmall : Real.log L ≤ A / 10000 := by nlinarith
  have hBsmall : B ≤ A / 10000 := by dsimp [R] at hA; nlinarith
  have hmnonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hJnonneg : 0 ≤ J := by dsimp [J]; positivity
  have hmU : (m : ℝ) ≤ U := Nat.floor_le (by positivity)
  have hUm : U < (m : ℝ) + 1 := by simpa [m] using Nat.lt_floor_add_one U
  have h6low : (m : ℝ) ≤ 6 * J + 5 := by
    have hn : m ≤ 6 * (m / 6) + 5 := by omega
    dsimp [J]
    exact_mod_cast hn
  have h6high : 6 * J ≤ (m : ℝ) := by
    have hn : 6 * (m / 6) ≤ m := Nat.mul_div_le m 6
    dsimp [J]
    exact_mod_cast hn
  -- Keep both sides of the sixth-floor estimate before absorbing its loss.
  have hmul1 := mul_le_mul_of_nonneg_left hlogsmall hmnonneg
  have hmul2 := mul_le_mul_of_nonneg_left hBsmall hmnonneg
  have hmul3 := mul_le_mul_of_nonneg_left h6low (show 0 ≤ A by linarith)
  have hmul4 := mul_le_mul_of_nonneg_right h6high hB
  have hlog2 : Real.log (2 * (k : ℝ)) ≤ 3 * L := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hkpos.ne']
    have h := Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  have hlogU : 3 * L ≤ U / 1000 := by nlinarith
  -- The cutoff absorbs the rank prefactor and the bounded loss of five.
  have hAm : 0 ≤ A * ((m : ℝ) - U + 1) :=
    mul_nonneg (by linarith) (by linarith)
  have hAU : 0 ≤ (A - R) * U := by positivity
  have hγU : γ * U ≤ 2 * U := mul_le_mul_of_nonneg_right hγ (by positivity)
  dsimp only
  change Real.log (2 * (k : ℝ)) + (m : ℝ) * (A / 12 + Real.log L + B) +
    3 * J * (B - A / 4) ≤ -(1 / 1000) * γ * U
  nlinarith

/-- The literal logarithmic factor in Dauvergne–Virág (47), at physical
spacing `q * δ` for `1 ≤ q ≤ 5`, is bounded by the component rate. -/
theorem dv_bridge_component_log_factor (C : ℝ) (hC : 1 ≤ C) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (k : ℕ) (γ q : ℝ), 3 ≤ k → γ ≤ 2 →
      1 ≤ q → q ≤ 5 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      let U := (k : ℝ) ^ (γ / 12)
      let m := Nat.floor U
      let ε := q * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
      Real.log (2 * (k : ℝ)) + (m : ℝ) *
        Real.log (C * m * Real.log (2 * (k : ℝ) / ε)) +
        3 * ((m / 6 : ℕ) : ℝ) * Real.log ε ≤ -d * γ * U := by
  let B := max (max (Real.log (3 * C)) (Real.log 10)) 0
  have hB : 0 ≤ B := le_max_right _ _
  obtain ⟨c₁, d, hc₁, hd, hmodel⟩ := dv_bridge_component_log_model B hB
  obtain ⟨c₂, hc₂, hspacing⟩ := dv_bridge_component_spacings
  obtain ⟨c₃, hc₃, hlarge⟩ := dv_bridge_cutoff_large 1 (by norm_num) 0
  let c := max c₁ (max c₂ c₃)
  have hc : 0 < c := lt_of_lt_of_le hc₁ (le_max_left _ _)
  refine ⟨c, d, hc, hd, ?_⟩
  intro k γ q hk hγ hq hq5 hcut
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hlog3 : 1 < Real.log (3 : ℝ) := by
    apply (Real.lt_log_iff_exp_lt (by norm_num)).2
    exact lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hL : 1 < Real.log (k : ℝ) :=
    lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hll : 0 ≤ Real.log (Real.log (k : ℝ)) := Real.log_nonneg hL.le
  have htransfer : ∀ a : ℝ, a ≤ c →
      a * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ := by
    intro a ha
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha hll) (by linarith)) hcut
  have hc₂le : c₂ ≤ c := (le_max_left c₂ c₃).trans (le_max_right _ _)
  have hc₃le : c₃ ≤ c := (le_max_right c₂ c₃).trans (le_max_right _ _)
  have hA := (hlarge k γ hk hγ (htransfer c₃ hc₃le)).1
  have hγpos : 0 < γ := pos_of_mul_pos_left (by linarith : 0 < γ * Real.log k) (by linarith)
  let U := (k : ℝ) ^ (γ / 12)
  let m := Nat.floor U
  let r := (2 : ℝ) ^ ((1 : ℝ) / 3)
  let ε := q * r * (k : ℝ) ^ (-γ / 4)
  have hU : 1 ≤ U := (dv_bridge_component_cap_positive hk hγpos.le).1
  have hm : 1 ≤ m := (dv_bridge_component_cap_positive hk hγpos.le).2
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hmU : (m : ℝ) ≤ U := Nat.floor_le (by positivity)
  have hr : 1 ≤ r := Real.one_le_rpow (by norm_num) (by norm_num)
  have hr2 : r ≤ 2 := by
    calc
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = 2 := Real.rpow_one _
  have hqr : 1 ≤ q * r := by nlinarith
  have hqr10 : q * r ≤ 10 := by nlinarith
  have hepspos : 0 < ε := by dsimp [ε]; positivity
  have hepsone : ε ≤ 1 := by
    have h := (hspacing k γ hk hγ (htransfer c₂ hc₂le)).2.2
    change 5 * r * (k : ℝ) ^ (-γ / 4) ≤ 1 at h
    dsimp [ε]
    nlinarith [Real.rpow_pos_of_pos hkpos (-γ / 4)]
  have hlogeps : Real.log ε = Real.log (q * r) - γ * Real.log (k : ℝ) / 4 := by
    dsimp [ε]
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hkpos]
    ring
  have hlogqr0 : 0 ≤ Real.log (q * r) := Real.log_nonneg hqr
  have hlogqrB : Real.log (q * r) ≤ B :=
    (Real.log_le_log (by positivity) hqr10).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hlogquot : Real.log (2 * (k : ℝ) / ε) ≤ 3 * Real.log (k : ℝ) := by
    rw [Real.log_div (by positivity) hepspos.ne', Real.log_mul (by norm_num) hkpos.ne', hlogeps]
    have htwo := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by linarith : (2 : ℝ) ≤ k)
    have hmγ := mul_le_mul_of_nonneg_right hγ (by linarith : 0 ≤ Real.log (k : ℝ))
    nlinarith
  have hlogquotpos : 0 < Real.log (2 * (k : ℝ) / ε) := by
    apply Real.log_pos
    apply (lt_div_iff₀ hepspos).2
    nlinarith
  have hlogU : Real.log U = γ * Real.log (k : ℝ) / 12 := by
    dsimp [U]; rw [Real.log_rpow hkpos]; ring
  have hlogm : Real.log (m : ℝ) ≤ γ * Real.log (k : ℝ) / 12 := by
    rw [← hlogU]
    exact Real.log_le_log hmpos hmU
  have hloginner : Real.log (C * m * Real.log (2 * (k : ℝ) / ε)) ≤
      γ * Real.log (k : ℝ) / 12 + Real.log (Real.log (k : ℝ)) + B := by
    rw [Real.log_mul (by positivity) hlogquotpos.ne', Real.log_mul (by positivity) hmpos.ne']
    have h := Real.log_le_log hlogquotpos hlogquot
    rw [Real.log_mul (by norm_num) (by linarith : Real.log (k : ℝ) ≠ 0)] at h
    have hC' : Real.log C + Real.log 3 ≤ B := by
      rw [← Real.log_mul (by linarith : C ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)]
      convert (le_max_left (Real.log (3 * C)) (Real.log 10)).trans (le_max_left _ 0) using 1;
        ring_nf
    linarith
  have hlogepsB : Real.log ε ≤ B - γ * Real.log (k : ℝ) / 4 := by linarith
  have hmul := mul_le_mul_of_nonneg_left hloginner (le_of_lt hmpos)
  have hmul' := mul_le_mul_of_nonneg_left hlogepsB (show 0 ≤ 3 * ((m / 6 : ℕ) : ℝ) by positivity)
  have hresult := hmodel k γ hk hγ (htransfer c₁ (le_max_left _ _))
  change Real.log (2 * (k : ℝ)) + (m : ℝ) * _ +
    3 * ((m / 6 : ℕ) : ℝ) * _ ≤ -d * γ * U at hresult ⊢
  linarith

end PathLaws.LastPassage
