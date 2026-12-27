/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.CasimirInterfaceGap.Basic
public import LeanPool.CasimirInterfaceGap.Attainment
public import LeanPool.CasimirInterfaceGap.Evolution

/-! # Casimir interface gap: regimes, balance, pull-in

Candidate model only. Claims only what Lean proves.
No added numbers: gains, spring coefficient, rest
gap, and scaling are declared inputs. Gain regimes
are exact. A declared spring holding the gap against
the candidate pressure balances exactly when spring
force equals pressure, cannot balance at or beyond
the rest gap, and the net-force slope across two
gaps is governed exactly by a positive Casimir
secant stiffness compared with the spring stiffness.
The real equilibrium threshold is handled in `Spring`. Greg D. Partin's C19 foundation is
credited distinctly in the card and formalization;
Partin is not a coauthor and no C19 result is used.
Background: Joseph Bolle, Zenodo DOI
10.5281/zenodo.24525538, CC BY 4.0, distinct from
this Apache-2.0 source.
-/

namespace LeanPool.CasimirInterfaceGap

public section

theorem deviation_one_abs (target gain x : Rat) :
    absR (relaxIter target gain x 1 - target)
      = absR (1 - gain) * absR (x - target) := by
  have h := deviation_abs target gain x 1
  grind [powR]

theorem deviation_one_sign {target gain x : Rat}
    (hx : target < x) :
    (gain < 1 → target < relaxIter target gain x 1)
    ∧ (gain = 1 → relaxIter target gain x 1 = target)
    ∧ (1 < gain → relaxIter target gain x 1 < target) := by
  have h := relaxIter_one target gain x
  refine ⟨fun hg => by
      have hprod : (0 : Rat)
          < (1 - gain) * (x - target) :=
        Rat.mul_pos (by grind) (by grind)
      grind, fun hg => by grind,
    fun hg => by
      have hprod : (0 : Rat)
          < (gain - 1) * (x - target) :=
        Rat.mul_pos (by grind) (by grind)
      grind⟩

/-- Main: exact gain regimes for the one-step
deviation: gain zero leaves it fixed, gain one reaches the target, and
gains strictly between zero and two reduce its magnitude. At gain two the
deviation is negated. Outside the closed interval from zero to two its
magnitude grows. -/
theorem gain_regimes
    {target gain x : Rat} (hx : x ≠ target) :
    (gain = 0 → relaxIter target gain x 1 = x)
    ∧ (gain = 1 → relaxIter target gain x 1 = target)
    ∧ (0 < gain → gain < 2 →
      absR (relaxIter target gain x 1 - target)
        < absR (x - target))
    ∧ (gain = 2 →
      relaxIter target gain x 1 - target
        = -(x - target))
    ∧ (gain < 0 ∨ 2 < gain →
      absR (x - target)
        < absR (relaxIter target gain x 1 - target)) := by
  have hdev := relaxIter_one target gain x
  have habs := deviation_one_abs target gain x
  have hxabs : (0 : Rat) < absR (x - target) :=
    absR_pos_of_ne (by grind)
  refine ⟨fun hg => by rw [hdev, hg]; grind,
    fun hg => by rw [hdev, hg]; grind,
    ?_, fun hg => by rw [hdev, hg]; grind, ?_⟩
  · intro h0 h2
    have hfactor : absR (1 - gain) < 1 :=
      stable_factor_abs_lt_one h0 h2
    rw [habs]
    have hmul := Rat.mul_lt_mul_of_pos_right hfactor
      hxabs
    grind
  · intro hg
    have hfactor : 1 < absR (1 - gain) := by
      cases hg with
      | inl h1 =>
        rw [absR_of_nonneg (by grind)]; grind
      | inr h1 =>
        rw [absR_of_nonpos (by grind)]; grind
    rw [habs]
    have hmul := Rat.mul_lt_mul_of_pos_right hfactor
      hxabs
    grind

/-- Net force on the gap: declared spring toward the
rest gap minus candidate pressure. -/
@[expose] def netForce (c D k d sigma : Rat) : Rat :=
  c * (D - d) - pressure k d sigma

/-- Casimir stiffness across two gaps: pressure drop
per gap increase, positive. -/
@[expose] def casimirStiffness (k d1 d2 sigma : Rat) :
    Rat :=
  k * (pow4 (effGap d2 sigma) - pow4 (effGap d1 sigma))
    / ((d2 - d1) * pow4 (effGap d1 sigma)
      * pow4 (effGap d2 sigma))

theorem netForce_balance_iff (c D k d sigma : Rat) :
    netForce c D k d sigma = 0
      ↔ c * (D - d) = pressure k d sigma := by
  unfold netForce
  constructor <;> intro h <;> grind

theorem netForce_neg_of_ge_rest {c D k d sigma : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hs : 0 ≤ sigma) (h : D ≤ d) :
    netForce c D k d sigma < 0 := by
  unfold netForce
  have hp := pressure_pos hk hd hs
  have hspring : c * (D - d) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by grind) (by grind)
  grind

theorem netForce_pos_imp_lt_rest {c D k d sigma : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hs : 0 ≤ sigma)
    (h : 0 < netForce c D k d sigma) :
    d < D := by
  by_cases hle : D ≤ d
  · have := netForce_neg_of_ge_rest hc hk hd hs hle
    grind
  · grind

theorem casimirStiffness_pos {k d1 d2 sigma : Rat}
    (hk : 0 < k) (hd1 : 0 < d1) (hs : 0 ≤ sigma)
    (h : d1 < d2) :
    0 < casimirStiffness k d1 d2 sigma := by
  unfold casimirStiffness effGap
  have he1 : (0 : Rat) < d1 + sigma := by grind
  have hpow := pow4_lt_pow4 he1
    (show d1 + sigma < d2 + sigma by grind)
  have hnum : (0 : Rat)
      < k * (pow4 (d2 + sigma) - pow4 (d1 + sigma)) :=
    Rat.mul_pos hk (by grind)
  have hden : (0 : Rat)
      < (d2 - d1) * pow4 (d1 + sigma)
        * pow4 (d2 + sigma) :=
    Rat.mul_pos
      (Rat.mul_pos (by grind) (pow4_pos he1))
      (pow4_pos (by grind : (0 : Rat) < d2 + sigma))
  exact div_pos_of_pos_of_pos hnum hden

theorem netForce_slope {c D k d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hd2 : 0 < d2) (hs : 0 ≤ sigma)
    (h : d1 ≠ d2) :
    netForce c D k d2 sigma - netForce c D k d1 sigma
      = (casimirStiffness k d1 d2 sigma - c)
        * (d2 - d1) := by
  unfold netForce casimirStiffness pressure effGap
  have hp1 : pow4 (d1 + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d1 + sigma by grind)
    grind
  have hp2 : pow4 (d2 + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d2 + sigma by grind)
    grind
  have hden : ((d2 - d1) * pow4 (d1 + sigma)
      * pow4 (d2 + sigma)) ≠ 0 := by
    have h1 : (0 : Rat) < pow4 (d1 + sigma) :=
      pow4_pos (by grind)
    have h2 : (0 : Rat) < pow4 (d2 + sigma) :=
      pow4_pos (by grind)
    by_cases hc : (d2 - d1) * pow4 (d1 + sigma)
        * pow4 (d2 + sigma) = 0
    · cases Rat.mul_eq_zero.mp hc with
      | inl h3 =>
        cases Rat.mul_eq_zero.mp h3 with
        | inl h4 => grind
        | inr h4 => grind
      | inr h3 => grind
    · exact hc
  apply cancel_right hden
  have e1 : (k * (pow4 (d2 + sigma) - pow4 (d1 + sigma))
        / ((d2 - d1) * pow4 (d1 + sigma)
          * pow4 (d2 + sigma)) - c) * (d2 - d1)
      * ((d2 - d1) * pow4 (d1 + sigma)
        * pow4 (d2 + sigma))
      = k * (pow4 (d2 + sigma) - pow4 (d1 + sigma))
          * (d2 - d1)
        - c * (d2 - d1)
          * ((d2 - d1) * pow4 (d1 + sigma)
            * pow4 (d2 + sigma)) := by
    have hh := Rat.div_mul_cancel
      (a := k * (pow4 (d2 + sigma) - pow4 (d1 + sigma)))
      hden
    grind
  rw [e1]
  have e2 : (c * (D - d2) - k / pow4 (d2 + sigma)
        - (c * (D - d1) - k / pow4 (d1 + sigma)))
      * ((d2 - d1) * pow4 (d1 + sigma)
        * pow4 (d2 + sigma))
      = (-c * (d2 - d1) + k / pow4 (d1 + sigma)
          - k / pow4 (d2 + sigma))
        * ((d2 - d1) * pow4 (d1 + sigma)
          * pow4 (d2 + sigma)) := by grind
  rw [e2]
  have h3 : (k / pow4 (d1 + sigma))
      * ((d2 - d1) * pow4 (d1 + sigma)
        * pow4 (d2 + sigma))
      = k * (d2 - d1) * pow4 (d2 + sigma) := by
    have hh := Rat.div_mul_cancel (a := k) hp1
    grind
  have h4 : (k / pow4 (d2 + sigma))
      * ((d2 - d1) * pow4 (d1 + sigma)
        * pow4 (d2 + sigma))
      = k * (d2 - d1) * pow4 (d1 + sigma) := by
    have hh := Rat.div_mul_cancel (a := k) hp2
    grind
  grind

/-- A spring balances when force equals pressure, so any positive balanced
gap lies below the rest gap. The net-force difference between two gaps equals
their separation times the Casimir secant stiffness minus the spring stiffness. -/
theorem spring_balance_pullin
    {c D k d d1 d2 sigma : Rat}
    (hc : 0 < c) (hk : 0 < k) (hd : 0 < d)
    (hd1 : 0 < d1) (hs : 0 ≤ sigma) (h12 : d1 < d2) :
    (netForce c D k d sigma = 0
      ↔ c * (D - d) = pressure k d sigma)
    ∧ (D ≤ d → netForce c D k d sigma < 0)
    ∧ (0 < netForce c D k d sigma → d < D)
    ∧ 0 < casimirStiffness k d1 d2 sigma
    ∧ netForce c D k d2 sigma - netForce c D k d1 sigma
      = (casimirStiffness k d1 d2 sigma - c)
        * (d2 - d1)
    ∧ (c < casimirStiffness k d1 d2 sigma →
      netForce c D k d1 sigma
        < netForce c D k d2 sigma)
    ∧ (casimirStiffness k d1 d2 sigma < c →
      netForce c D k d2 sigma
        < netForce c D k d1 sigma) := by
  have hd2 : 0 < d2 := by grind
  have hslope := netForce_slope (c := c) (D := D)
    (k := k) (sigma := sigma) hd1 hd2 hs (by grind)
  refine ⟨netForce_balance_iff c D k d sigma,
    fun hle => netForce_neg_of_ge_rest hc hk hd hs hle,
    fun hpos => netForce_pos_imp_lt_rest hc hk hd hs hpos,
    casimirStiffness_pos hk hd1 hs h12, hslope,
    fun hlt => by
      have hprod : (0 : Rat)
          < (casimirStiffness k d1 d2 sigma - c)
            * (d2 - d1) :=
        Rat.mul_pos (by grind) (by grind)
      grind,
    fun hlt => by
      have hprod : (casimirStiffness k d1 d2 sigma - c)
            * (d2 - d1) < 0 := by
        have hh := Rat.mul_pos
          (show (0 : Rat)
            < c - casimirStiffness k d1 d2 sigma by grind)
          (show (0 : Rat) < d2 - d1 by grind)
        grind
      grind⟩

theorem pressure_scaling {k d sigma t : Rat}
    (hd : 0 < d) (hs : 0 ≤ sigma) (ht : 0 < t) :
    pressure (pow4 t * k) (t * d) (t * sigma)
      = pressure k d sigma := by
  unfold pressure effGap
  have e : t * d + t * sigma = t * (d + sigma) := by
    grind
  rw [e, pow4_mul]
  have hp : pow4 t ≠ 0 := by
    have := pow4_pos ht; grind
  have hpe : pow4 (d + sigma) ≠ 0 := by
    have := pow4_pos (show (0 : Rat) < d + sigma by grind)
    grind
  have hden : pow4 t * pow4 (d + sigma) ≠ 0 := by
    by_cases hc : pow4 t * pow4 (d + sigma) = 0
    · cases Rat.mul_eq_zero.mp hc with
      | inl h1 => exact absurd h1 hp
      | inr h1 => exact absurd h1 hpe
    · exact hc
  apply cancel_right hden
  have h1 := Rat.div_mul_cancel
    (a := pow4 t * k) hden
  have h2 := Rat.div_mul_cancel (a := k) hpe
  grind

theorem pressure_width_gap_trade (k d sigma : Rat) :
    pressure k (d + sigma) 0 = pressure k d sigma := by
  unfold pressure effGap
  grind

theorem suppression_strict_mono_sigma {d s1 s2 : Rat}
    (hd : 0 < d) (hs1 : 0 ≤ s1) (h : s1 < s2) :
    suppression d s2 < suppression d s1 := by
  unfold suppression effGap
  have hfrac : d / (d + s2) < d / (d + s1) := by
    have he1 : (0 : Rat) < d + s1 := by grind
    have hlt : d + s1 < d + s2 := by grind
    have := div_lt_div_of_pos (k := d) hd he1 hlt
    exact this
  have hpos : (0 : Rat) < d / (d + s2) :=
    div_pos_of_pos_of_pos hd (by grind)
  exact pow4_lt_pow4 hpos hfrac

theorem rootReadout_excess {d1 d2 sigma : Rat}
    (hd1 : 0 < d1) (hs : 0 ≤ sigma) :
    rootReadout d1 d2 sigma - 1
      = (d2 - d1) / effGap d1 sigma := by
  unfold rootReadout effGap
  have he : d1 + sigma ≠ 0 := by grind
  apply cancel_right he
  have h1 := Rat.div_mul_cancel
    (a := d2 + sigma) he
  have h2 := Rat.div_mul_cancel (a := d2 - d1) he
  grind

/-- Main: width and scaling regimes. Pressure is
invariant under joint scaling of coefficient, gap,
and width; width trades exactly against bare gap;
suppression strictly deepens with width; root
readout excess over one is exactly gap difference
over effective gap, falling as width grows. -/
theorem width_scaling_regimes
    {k d d1 d2 s1 s2 t : Rat}
    (hd : 0 < d) (hd1 : 0 < d1) (hs1 : 0 ≤ s1)
    (h : s1 < s2) (h12 : d1 < d2) (ht : 0 < t) :
    pressure (pow4 t * k) (t * d) (t * s1)
        = pressure k d s1
      ∧ pressure k (d + s1) 0 = pressure k d s1
      ∧ suppression d s2 < suppression d s1
      ∧ rootReadout d1 d2 s1 - 1
        = (d2 - d1) / effGap d1 s1
      ∧ rootReadout d1 d2 s2 - 1
        < rootReadout d1 d2 s1 - 1 := by
  refine ⟨pressure_scaling hd hs1 ht,
    pressure_width_gap_trade k d s1,
    suppression_strict_mono_sigma hd hs1 h,
    rootReadout_excess hd1 hs1, ?_⟩
  rw [rootReadout_excess hd1 (by grind : (0 : Rat) ≤ s2),
    rootReadout_excess hd1 hs1]
  unfold effGap
  have he1 : (0 : Rat) < d1 + s1 := by grind
  have hlt : d1 + s1 < d1 + s2 := by grind
  exact div_lt_div_of_pos (by grind) he1 hlt

end
