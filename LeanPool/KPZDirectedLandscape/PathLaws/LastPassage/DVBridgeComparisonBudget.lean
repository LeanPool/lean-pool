/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

import Mathlib.Analysis.Complex.ExponentialBounds
public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeComparisonScales

/-! # DV bridge comparison budget -/

@[expose] public section

namespace PathLaws.LastPassage

private theorem exp_nat_mul_log {j : ℕ} {x : ℝ} (hx : 0 < x) :
    Real.exp ((j : ℝ) * Real.log x) = x ^ j := by
  rw [Real.exp_natCast_mul, Real.exp_log hx]

/-- Exponentiating the logarithmic component estimate in Dauvergne–Virág
(47), using positivity of the three factors, gives its literal per-cell bound.
At `m = floor U`, the event `M > U` is contained in `M ≥ m` by
`dv_bridge_integer_cap`. The multiplier `q = 5` is used for the union over
cells in Lemma 7.3 Step 4, and `q = 1` for the term after (68). -/
theorem dv_bridge_component_probability (C : ℝ) (hC : 1 ≤ C) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (k : ℕ) (γ q : ℝ),
      3 ≤ k → γ ≤ 2 → 1 ≤ q → q ≤ 5 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      let U := (k : ℝ) ^ (γ / 12)
      let m := Nat.floor U
      let ε := q * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
      2 * (k : ℝ) *
          (C * m * Real.log (2 * (k : ℝ) / ε)) ^ m *
          ε ^ (3 * (m / 6 : ℕ)) ≤ Real.exp (-d * γ * U) := by
  obtain ⟨c₀, d, hc₀, hd, hjoint⟩ := dv_bridge_component_log_factor C hC
  obtain ⟨cs, hcs, hspacing⟩ := dv_bridge_component_spacings
  let c := max c₀ cs
  have hc : 0 < c := lt_of_lt_of_le hc₀ (le_max_left _ _)
  refine ⟨c, d, hc, hd, ?_⟩
  intro k γ q hk hγ hq hq5 hcut
  have hL : 1 < Real.log (k : ℝ) := by
    have h3 : 1 < Real.log (3 : ℝ) := by
      apply (Real.lt_log_iff_exp_lt (by norm_num)).2
      exact Real.exp_one_lt_three
    exact lt_of_lt_of_le h3 (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hll : 0 < Real.log (Real.log (k : ℝ)) := Real.log_pos hL
  have htransfer : ∀ a : ℝ, a ≤ c →
      a * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ := by
    intro a ha
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right ha hll.le) (by linarith)) hcut
  have hlog := hjoint k γ q hk hγ hq hq5 (htransfer c₀ (le_max_left _ _))
  let U : ℝ := (k : ℝ) ^ (γ / 12)
  let m : ℕ := Nat.floor U
  let ε : ℝ := q * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
  have hfactor : 0 < 2 * (k : ℝ) := by
    have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hbase : 0 < C * (m : ℝ) * Real.log (2 * (k : ℝ) / ε) := by
    have hmpos : 0 < (m : ℝ) := by
      have hγpos : 0 < γ := lt_trans
        (div_pos (mul_pos hc hll) (by linarith : 0 < Real.log (k : ℝ))) hcut
      have hm : 1 ≤ m := (dv_bridge_component_cap_positive hk hγpos.le).2
      exact_mod_cast (show (0 : ℕ) < m by omega)
    have hεpos : 0 < ε := by dsimp [ε]; positivity
    have hεone : ε ≤ 1 := by
      have hs := hspacing k γ hk hγ (htransfer cs (le_max_right _ _))
      have he5 : 5 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4) ≤ 1 := hs.2.2
      dsimp [ε]
      have hpositive : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4) := by positivity
      nlinarith
    have hquotpos : 0 < Real.log (2 * (k : ℝ) / ε) := by
      apply Real.log_pos
      apply (lt_div_iff₀ hεpos).2
      have hkreal : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
      nlinarith [hεone]
    dsimp [m]
    positivity
  have hthird : 0 < ε := by dsimp [ε]; positivity
  let base := C * (m : ℝ) * Real.log (2 * (k : ℝ) / ε)
  change Real.log (2 * (k : ℝ)) + (m : ℝ) * Real.log base +
    3 * ((m / 6 : ℕ) : ℝ) * Real.log ε ≤ -d * γ * U at hlog
  have hsum := Real.exp_le_exp.mpr hlog
  rw [Real.exp_add, Real.exp_add] at hsum
  have hbasepow : Real.exp ((m : ℝ) * Real.log base) = base ^ m :=
    exp_nat_mul_log hbase
  have hthirdCast : 3 * ((m / 6 : ℕ) : ℝ) = ((3 * (m / 6) : ℕ) : ℝ) := by
    push_cast
    rfl
  have hthirdpow :
      Real.exp (3 * ((m / 6 : ℕ) : ℝ) * Real.log ε) =
        ε ^ (3 * (m / 6)) := by
    rw [hthirdCast]
    exact exp_nat_mul_log hthird
  rw [Real.exp_log hfactor, hbasepow, hthirdpow] at hsum
  change 2 * (k : ℝ) * base ^ m * ε ^ (3 * (m / 6)) ≤
    Real.exp (-d * γ * U)
  exact hsum

private theorem cutoff_le {a b L : ℝ} (hab : a ≤ b) (hL : 1 < L) :
    a * Real.log L / L ≤ b * Real.log L / L :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hab (Real.log_pos hL).le)
    (zero_le_one.trans hL.le)

private theorem exp_rate_le {d₁ d₂ γ U : ℝ} (hd : d₂ ≤ d₁) (hγ : 0 ≤ γ) (hU : 0 ≤ U) :
    Real.exp (-d₁ * γ * U) ≤ Real.exp (-d₂ * γ * U) :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (neg_le_neg hd) hγ) hU)

/-- The numerical budget for Dauvergne–Virág Lemma 7.3 Step 4 and Theorem 7.2
(63), (67)–(68). At `m = floor U`, `dv_bridge_integer_cap` gives
`M > U → m + 1 ≤ M`, hence the event is contained in `M ≥ m`.
Proposition 5.9 (47) at rank `2 * k` gives the component factor with
`q = 1` for the global estimate after (68) and with `q = 5` for the local
estimate in Step 4. The global estimate carries the factor `ℓ` from (47).
The union over cells supplies `ℓ` for the local estimate and the wall and
midpoint error. The conditional clearance (61) and channel (67)–(68)
terms already carry their grid weights. -/
theorem dv_bridge_exact_probability_budget (C B D : ℝ) (β : ℝ) (hC : 1 ≤ C)
    (hB : 0 ≤ B) (hD : 0 < D) :
    ∃ c d : ℝ, 0 < c ∧ 0 < d ∧ ∀ (k ℓ : ℕ) (γ : ℝ),
      3 ≤ k → γ ≤ 2 →
      c * Real.log (Real.log (k : ℝ)) / Real.log (k : ℝ) < γ →
      let U := (k : ℝ) ^ (γ / 12)
      let m := Nat.floor U
      let ε₁ := (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
      let ε₅ := 5 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
      β * Real.log (k : ℝ) < U ^ 2 ∧
        (ℓ : ℝ) * (2 * (k : ℝ) * (C * m * Real.log (2 * (k : ℝ) / ε₁)) ^ m *
            ε₁ ^ (3 * (m / 6 : ℕ)) +
          2 * (k : ℝ) * (C * m * Real.log (2 * (k : ℝ) / ε₅)) ^ m *
            ε₅ ^ (3 * (m / 6 : ℕ)) +
          C * Real.exp (-U ^ 2 / 10)) +
        8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64) +
        2 * (k : ℝ) * ℓ * Real.exp (B * U - D * U ^ 6) ≤
          (ℓ : ℝ) * Real.exp (-d * γ * U) := by
  obtain ⟨c, d, hc, hd, hconditional⟩ := dv_bridge_conditional_absorption B D hB hD
  obtain ⟨cc, dd, _, hdd, hcomponent⟩ := dv_bridge_component_probability C hC
  obtain ⟨cb, _, hsquare⟩ := dv_bridge_cutoff_square β
  let d₀ : ℝ := min (min d dd) (1 / 20)
  have hd₀ : 0 < d₀ := lt_min (lt_min hd hdd) (by norm_num)
  let dFinal : ℝ := d₀ / 2
  let R : ℝ := max 1 (Real.log (3 + C) / dFinal)
  have hRone : 1 ≤ R := le_max_left _ _
  obtain ⟨cr, _, hscales⟩ := dv_bridge_cutoff_log_scales R (zero_lt_one.trans_le hRone)
  let cFinal := max (max c cc) (max cb cr)
  have hcFinal : 0 < cFinal := hc.trans_le ((le_max_left c cc).trans (le_max_left _ _))
  have hdFinal : 0 < dFinal := half_pos hd₀
  refine ⟨cFinal, dFinal, hcFinal, hdFinal, ?_⟩
  intro k ℓ γ hk hγ hcut
  let L : ℝ := Real.log (k : ℝ)
  have hL : 1 < L := by
    have h3 : 1 < Real.log (3 : ℝ) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).2 Real.exp_one_lt_three
    exact h3.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast hk))
  have hLpos : 0 < L := zero_lt_one.trans hL
  -- A single cutoff supplies the Step 4 threshold and the estimates below.
  have htransfer {a : ℝ} (ha : a ≤ cFinal) : a * Real.log L / L < γ :=
    (cutoff_le ha hL).trans_lt hcut
  have hcutConditional : c * Real.log L / L < γ :=
    htransfer ((le_max_left c cc).trans (le_max_left _ _))
  have hcutComponent : cc * Real.log L / L < γ :=
    htransfer ((le_max_right c cc).trans (le_max_left _ _))
  let U : ℝ := (k : ℝ) ^ (γ / 12)
  let m : ℕ := Nat.floor U
  have hβ : β * L < U ^ 2 :=
    hsquare k γ hk hγ (htransfer ((le_max_left cb cr).trans (le_max_right _ _)))
  obtain ⟨hγL, _, hUlog⟩ :=
    hscales k γ hk hγ (htransfer ((le_max_right cb cr).trans (le_max_right _ _)))
  have hγpos : 0 < γ :=
    pos_of_mul_pos_left ((zero_lt_one.trans_le hRone).trans hγL) hLpos.le
  have hUone : 1 ≤ U := (dv_bridge_component_cap_positive hk hγpos.le).1
  have hU : 0 ≤ U := zero_le_one.trans hUone
  have hℓ : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  -- Compare the component and conditional rates with the common rate.
  let E : ℝ := Real.exp (-d₀ * γ * U)
  have hcomponentRate : Real.exp (-dd * γ * U) ≤ E :=
    exp_rate_le ((min_le_left (min d dd) (1 / 20)).trans (min_le_right d dd)) hγpos.le hU
  have hrejectRate : Real.exp (-d * γ * U) ≤ E :=
    exp_rate_le ((min_le_left (min d dd) (1 / 20)).trans (min_le_left d dd)) hγpos.le hU
  -- Specialize (47) at the global and local spacings, respectively.
  let component (ε : ℝ) : ℝ :=
    2 * (k : ℝ) * (C * m * Real.log (2 * (k : ℝ) / ε)) ^ m * ε ^ (3 * (m / 6 : ℕ))
  let ε₁ : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
  let ε₅ : ℝ := 5 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)
  have h1raw : component (1 * (2 : ℝ) ^ ((1 : ℝ) / 3) * (k : ℝ) ^ (-γ / 4)) ≤
      Real.exp (-dd * γ * U) :=
    hcomponent k γ 1 hk hγ le_rfl (by norm_num) hcutComponent
  rw [one_mul] at h1raw
  have h1 : component ε₁ ≤ E := h1raw.trans hcomponentRate
  have h5raw : component ε₅ ≤ Real.exp (-dd * γ * U) :=
    hcomponent k γ 5 hk hγ (by norm_num) le_rfl hcutComponent
  have h5 : component ε₅ ≤ E := h5raw.trans hcomponentRate
  -- The wall and midpoint tail from Step 4 also decays at the common rate.
  let wall : ℝ := C * Real.exp (-U ^ 2 / 10)
  have hdγ : d₀ * γ ≤ 1 / 10 := calc
    d₀ * γ ≤ (1 / 20) * γ := mul_le_mul_of_nonneg_right (min_le_right _ _) hγpos.le
    _ ≤ 1 / 10 := by linarith only [hγ]
  have hdγU : d₀ * γ * U ≤ U ^ 2 / 10 := calc
    d₀ * γ * U ≤ (1 / 10) * U := mul_le_mul_of_nonneg_right hdγ hU
    _ ≤ U ^ 2 / 10 := by nlinarith only [mul_le_mul_of_nonneg_right hUone hU]
  have hwall : wall ≤ C * E := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by linarith only [hdγU])) (zero_le_one.trans hC)
  -- The conditional estimate already contains both grid weights.
  let clearance : ℝ := 8 * (k : ℝ) * ℓ * Real.exp (-(U ^ 4) / 64)
  let channel : ℝ := 2 * (k : ℝ) * ℓ * Real.exp (B * U - D * U ^ 6)
  have hreject : clearance + channel ≤ (ℓ : ℝ) * Real.exp (-d * γ * U) :=
    hconditional k ℓ γ hk hγ hcutConditional
  have hreject' : clearance + channel ≤ (ℓ : ℝ) * E :=
    hreject.trans (mul_le_mul_of_nonneg_left hrejectRate hℓ)
  have hlocal : component ε₁ + component ε₅ + wall ≤ E + E + C * E :=
    add_le_add (add_le_add h1 h5) hwall
  have htotal : (ℓ : ℝ) * (component ε₁ + component ε₅ + wall) +
      (clearance + channel) ≤ (ℓ : ℝ) * ((3 + C) * E) := calc
    _ ≤ (ℓ : ℝ) * (E + E + C * E) + (ℓ : ℝ) * E :=
      add_le_add (mul_le_mul_of_nonneg_left hlocal hℓ) hreject'
    _ = _ := by ring
  -- Reserve half of the common exponent to absorb the coefficient.
  have hγU : R ≤ γ * U := calc
    R ≤ R * (γ * L) := le_mul_of_one_le_right (zero_le_one.trans hRone) (hRone.trans hγL.le)
    _ = γ * (R * L) := by ring
    _ ≤ γ * U := mul_le_mul_of_nonneg_left hUlog hγpos.le
  have hreserve : Real.log (3 + C) ≤ dFinal * γ * U := calc
    Real.log (3 + C) ≤ R * dFinal :=
      (div_le_iff₀ hdFinal).mp (le_max_right 1 _)
    _ = dFinal * R := mul_comm _ _
    _ ≤ dFinal * (γ * U) := mul_le_mul_of_nonneg_left hγU hdFinal.le
    _ = _ := (mul_assoc _ _ _).symm
  have hC3 : 0 < 3 + C := by linarith only [hC]
  have habsorb : (3 + C) * E ≤ Real.exp (-dFinal * γ * U) := calc
    _ = Real.exp (Real.log (3 + C) + (-d₀ * γ * U)) := by
      rw [Real.exp_add, Real.exp_log hC3]
    _ ≤ Real.exp (dFinal * γ * U + (-d₀ * γ * U)) :=
      Real.exp_le_exp.mpr (add_le_add hreserve le_rfl)
    _ = _ := by
      congr 1
      dsimp only [dFinal]
      ring
  refine ⟨hβ, ?_⟩
  change (ℓ : ℝ) * (component ε₁ + component ε₅ + wall) + clearance + channel ≤
    (ℓ : ℝ) * Real.exp (-dFinal * γ * U)
  rw [add_assoc]
  exact htotal.trans (mul_le_mul_of_nonneg_left habsorb hℓ)

end PathLaws.LastPassage
