/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.EquivalencePrincipleInterface.Attainment

/-! # Regimes of the interface fall

Candidate model only. Claims only what Lean proves.
No added numbers: every regime boundary below is a
declared-input comparison that falls out of the
relations: zero width, width against scale, equal,
opposite, and zero couplings, field sign and scale,
and the saturation bounds of the Eötvös readout.
-/

namespace LeanPool.EquivalencePrincipleInterface

public section

/-! ## Width regimes -/

theorem width_zero_universality
    (g H c1 c2 : Rat) (hg : g ≠ 0) :
    eotvos g (hesitance 0 H) c1 c2 = 0
    ∧ diffAccel g (hesitance 0 H) c1 c2 = 0 := by
  rw [hesitance_zero_width]
  exact ⟨eotvos_zero_hesitance hg,
    diffAccel_zero_hesitance g c1 c2⟩

theorem width_below_scale
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : sigma < H) :
    hesitance sigma H < 1 / 2 :=
  (hesitance_lt_half_iff hH hs).mpr h

theorem width_at_scale
    {H : Rat} (hH : 0 < H) :
    hesitance H H = 1 / 2 :=
  (hesitance_eq_half_iff hH (by grind)).mpr rfl

theorem width_above_scale
    {sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma)
    (h : H < sigma) :
    1 / 2 < hesitance sigma H :=
  (hesitance_gt_half_iff hH hs).mpr h

theorem eotvos_mono_width
    {g sigma1 sigma2 H c1 c2 : Rat} (hg : g ≠ 0)
    (hH : 0 < H) (hs1 : 0 ≤ sigma1)
    (h : sigma1 < sigma2) (hc : c2 < c1)
    (hb1 : 0 < 2 + hesitance sigma1 H * (c1 + c2))
    (hb2 : 0 < 2 + hesitance sigma2 H * (c1 + c2)) :
    eotvos g (hesitance sigma1 H) c1 c2
      < eotvos g (hesitance sigma2 H) c1 c2 :=
  eotvos_mono_hesitance hg hc
    (hesitance_mono_width hH hs1 h) hb1 hb2

theorem diffAccel_mono_width
    {g sigma1 sigma2 H c1 c2 : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs1 : 0 ≤ sigma1)
    (h : sigma1 < sigma2) (hc : c2 < c1) :
    diffAccel g (hesitance sigma1 H) c1 c2
      < diffAccel g (hesitance sigma2 H) c1 c2 := by
  rw [diffAccel_eq, diffAccel_eq]
  have hh := hesitance_mono_width hH hs1 h
  have hprod : 0 < g * (c1 - c2)
      * (hesitance sigma2 H - hesitance sigma1 H) :=
    Rat.mul_pos (Rat.mul_pos hg (by grind)) (by grind)
  grind

theorem diffAccel_abs_bound_width
    {g sigma H c1 c2 : Rat} (hg : 0 ≤ g)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    absR (diffAccel g (hesitance sigma H) c1 c2)
      ≤ g * absR (c1 - c2) := by
  rw [diffAccel_eq]
  have hh0 := hesitance_nonneg hs hH
  have hh1 := hesitance_lt_one hs hH
  by_cases hc : 0 ≤ c1 - c2
  · have hprod : (0:Rat)
        ≤ g * hesitance sigma H * (c1 - c2) :=
      Rat.mul_nonneg
        (Rat.mul_nonneg hg hh0) hc
    rw [absR_of_nonneg hprod, absR_of_nonneg hc]
    have h2 : g * hesitance sigma H * (c1 - c2)
        ≤ g * (c1 - c2) := by
      have h3 : hesitance sigma H * (c1 - c2)
          ≤ 1 * (c1 - c2) :=
        Rat.mul_le_mul_of_nonneg_right
          (by grind) hc
      have h4 := Rat.mul_le_mul_of_nonneg_left h3 hg
      grind
    exact h2
  · have hc' : c1 - c2 ≤ 0 := by grind
    have hprod : g * hesitance sigma H * (c1 - c2)
        ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos
        (Rat.mul_nonneg hg hh0) hc'
    rw [absR_of_nonpos hprod, absR_of_nonpos hc']
    have h2 : g * -(c1 - c2)
        - -(g * hesitance sigma H * (c1 - c2))
        = g * (1 - hesitance sigma H) * -(c1 - c2) := by
      grind
    have h3 : (0:Rat)
        ≤ g * (1 - hesitance sigma H) * -(c1 - c2) :=
      Rat.mul_nonneg
        (Rat.mul_nonneg hg (by grind)) (by grind)
    grind

/-! ## Coupling regimes -/

theorem equal_coupling_universality
    (g h c : Rat) (hg : g ≠ 0) :
    eotvos g h c c = 0 ∧ diffAccel g h c c = 0 :=
  ⟨eotvos_equal_coupling hg,
    diffAccel_equal_coupling g h c⟩

theorem opposite_coupling_readout
    {g h c : Rat} (hg : g ≠ 0) :
    eotvos g h c (-c) = 2 * h * c
    ∧ diffAccel g h c (-c) = 2 * g * h * c := by
  refine ⟨eotvos_opposite_coupling hg, ?_⟩
  rw [diffAccel_eq]
  grind

theorem zero_coupling_reference
    {g h c : Rat} (hg : g ≠ 0) :
    accel g h 0 = g
    ∧ eotvos g h c 0 = 2 * h * c / (2 + h * c)
    ∧ diffAccel g h c 0 = g * h * c := by
  refine ⟨accel_zero_coupling g h,
    eotvos_one_zero_coupling hg, ?_⟩
  rw [diffAccel_eq]
  grind

theorem accel_pos_iff
    {g h c : Rat} (hg : 0 < g) :
    0 < accel g h c ↔ -1 < c * h := by
  unfold accel
  constructor
  · intro hpos
    have h2 := pos_of_mul_pos_left hg hpos
    grind
  · intro hc
    exact Rat.mul_pos hg (by grind)

theorem accel_neg_unit_coupling
    {g sigma H : Rat}
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    accel g (hesitance sigma H) (-1)
      = g * H / (H + sigma) := by
  unfold accel hesitance
  have hne : H + sigma ≠ 0 := by grind
  grind

theorem accel_neg_unit_coupling_pos
    {g sigma H : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs : 0 ≤ sigma) :
    0 < accel g (hesitance sigma H) (-1) := by
  rw [accel_neg_unit_coupling hH hs]
  exact div_pos_of_pos_of_pos
    (Rat.mul_pos hg hH) (by grind)

theorem accel_unit_coupling
    {g sigma H : Rat} (hH : 0 < H) (hs : 0 ≤ sigma) :
    accel g (hesitance sigma H) 1
      = g * (H + 2 * sigma) / (H + sigma) := by
  unfold accel hesitance
  have hne : H + sigma ≠ 0 := by grind
  grind

/-! ## Field regimes -/

theorem zero_field_readouts (h c1 c2 : Rat) :
    diffAccel 0 h c1 c2 = 0
    ∧ accel 0 h c1 = 0 ∧ accel 0 h c2 = 0 := by
  refine ⟨diffAccel_zero_field h c1 c2,
    accel_zero_field h c1, accel_zero_field h c2⟩

theorem field_scale_diff_eotvos
    {g h c1 c2 t : Rat} (hg : g ≠ 0) (ht : t ≠ 0) :
    diffAccel (t * g) h c1 c2
      = t * diffAccel g h c1 c2
    ∧ eotvos (t * g) h c1 c2 = eotvos g h c1 c2 :=
  ⟨diffAccel_field_scale g h c1 c2 t,
    eotvos_field_cancel hg ht⟩

theorem diffAccel_field_ratio_regime
    {g1 g2 h c1 c2 : Rat} (hg2 : g2 ≠ 0)
    (hh : h ≠ 0) (hc : c1 ≠ c2) :
    diffAccel g1 h c1 c2 / diffAccel g2 h c1 c2
      = g1 / g2 :=
  diffAccel_field_ratio hg2 hh hc

/-! ## Sign and curvature regimes -/

theorem curvature_sign_regimes
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (n : Nat) :
    (0 < delta
      → 0 < sepAt tau delta d0 u0 (n + 2)
          - 2 * sepAt tau delta d0 u0 (n + 1)
          + sepAt tau delta d0 u0 n)
    ∧ (delta < 0
      → sepAt tau delta d0 u0 (n + 2)
          - 2 * sepAt tau delta d0 u0 (n + 1)
          + sepAt tau delta d0 u0 n < 0)
    ∧ (delta = 0
      → sepAt tau delta d0 u0 (n + 2)
          - 2 * sepAt tau delta d0 u0 (n + 1)
          + sepAt tau delta d0 u0 n = 0) := by
  rw [sep_second_diff]
  refine ⟨?_, ?_, ?_⟩
  · intro hdelta
    exact Rat.mul_pos
      (Rat.mul_pos htau htau) hdelta
  · intro hdelta
    exact mul_neg_of_pos_of_neg
      (Rat.mul_pos htau htau) hdelta
  · intro hdelta
    rw [hdelta]
    grind

theorem velocity_sign_regimes
    {tau delta d0 u0 : Rat} (htau : 0 < tau)
    (n : Nat) :
    (0 < delta
      → velAt tau delta d0 u0 n
        < velAt tau delta d0 u0 (n + 1))
    ∧ (delta < 0
      → velAt tau delta d0 u0 (n + 1)
        < velAt tau delta d0 u0 n)
    ∧ (delta = 0
      → velAt tau delta d0 u0 (n + 1)
        = velAt tau delta d0 u0 n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hdelta
    exact velAt_mono_step htau hdelta n
  · intro hdelta
    exact velAt_anti_mono_step htau hdelta n
  · intro hdelta
    rw [hdelta, velAt_null_closed, velAt_null_closed]

/-! ## Eötvös saturation bounds -/

theorem eotvos_lt_one_of_unit_couplings
    {g h c1 c2 : Rat} (hg : g ≠ 0)
    (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hc1 : 0 ≤ c1) (hc1' : c1 ≤ 1)
    (hc2 : 0 ≤ c2) (_hc2' : c2 ≤ 1) :
    eotvos g h c1 c2 < 1 := by
  rw [eotvos_formula hg]
  have hden : (0:Rat) < 2 + h * (c1 + c2) := by
    have h2 : (0:Rat) ≤ h * (c1 + c2) :=
      Rat.mul_nonneg hh0 (by grind)
    grind
  rw [Rat.div_lt_iff hden]
  have h3 : h * (c1 - c2) ≤ h * 1 :=
    Rat.mul_le_mul_of_nonneg_left (by grind) hh0
  have h4 : (0:Rat) ≤ h * (c1 + c2) :=
    Rat.mul_nonneg hh0 (by grind)
  grind

theorem eotvos_gt_neg_one_of_unit_couplings
    {g h c1 c2 : Rat} (hg : g ≠ 0)
    (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hc1 : 0 ≤ c1) (hc1' : c1 ≤ 1)
    (hc2 : 0 ≤ c2) (hc2' : c2 ≤ 1) :
    -1 < eotvos g h c1 c2 := by
  have hswap := eotvos_lt_one_of_unit_couplings hg
    hh0 hh1 hc2 hc2' hc1 hc1'
  rw [eotvos_swap hg] at hswap
  grind

theorem eotvos_abs_lt_one_of_unit_couplings
    {g h c1 c2 : Rat} (hg : g ≠ 0)
    (hh0 : 0 ≤ h) (hh1 : h < 1)
    (hc1 : 0 ≤ c1) (hc1' : c1 ≤ 1)
    (hc2 : 0 ≤ c2) (hc2' : c2 ≤ 1) :
    absR (eotvos g h c1 c2) < 1 := by
  have h1 := eotvos_lt_one_of_unit_couplings hg
    hh0 hh1 hc1 hc1' hc2 hc2'
  have h2 := eotvos_gt_neg_one_of_unit_couplings hg
    hh0 hh1 hc1 hc1' hc2 hc2'
  by_cases hc : 0 ≤ eotvos g h c1 c2
  · rw [absR_of_nonneg hc]
    exact h1
  · rw [absR_of_nonpos (by grind)]
    grind

theorem eotvos_lt_hesitance_gap
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : 0 < h)
    (hc : c2 < c1) (hsum : 0 < c1 + c2) :
    eotvos g h c1 c2 < h * (c1 - c2) := by
  rw [eotvos_formula hg]
  have hden : (0:Rat) < 2 + h * (c1 + c2) := by
    have h2 : (0:Rat) < h * (c1 + c2) :=
      Rat.mul_pos hh hsum
    grind
  rw [Rat.div_lt_iff hden]
  have hprod : 0 < h * (c1 - c2) * (h * (c1 + c2)) :=
    Rat.mul_pos
      (Rat.mul_pos hh (by grind))
      (Rat.mul_pos hh hsum)
  grind

theorem eotvos_lt_gap_over_sum
    {g h c1 c2 : Rat} (hg : g ≠ 0) (hh : 0 < h)
    (hc : c2 < c1) (hsum : 0 < c1 + c2) :
    eotvos g h c1 c2 < 2 * (c1 - c2) / (c1 + c2) := by
  rw [eotvos_formula hg,
    div_lt_div_iff_pos
      (by
        have h2 : (0:Rat) < h * (c1 + c2) :=
          Rat.mul_pos hh hsum
        grind) hsum]
  have hprod : 0 < (c1 - c2) * 2 :=
    Rat.mul_pos (by grind) (by grind)
  grind

theorem eotvos_pos_bound_width
    {g sigma H c1 c2 : Rat} (hg : g ≠ 0)
    (hH : 0 < H) (hs : 0 < sigma)
    (hc : c2 < c1) (hsum : 0 < c1 + c2) :
    eotvos g (hesitance sigma H) c1 c2
      < hesitance sigma H * (c1 - c2) :=
  eotvos_lt_hesitance_gap hg
    (hesitance_pos hs hH) hc hsum

/-! ## Main declarations: regimes -/

/-- Main: width and coupling regimes. Zero width and
equal couplings are exact universality, width against
scale fixes the hesitance against one half, opposite
couplings give the clean doubled readout, and the
readout is strictly increasing in width at fixed
ordered couplings. -/
theorem width_coupling_regimes
    {g sigma H c1 c2 : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs : 0 ≤ sigma) (hc : c2 < c1)
    (hb : ∀ s : Rat, 0 ≤ s
      → 0 < 2 + hesitance s H * (c1 + c2)) :
    eotvos g (hesitance 0 H) c1 c2 = 0
    ∧ eotvos g (hesitance sigma H) c1 c1 = 0
    ∧ (hesitance sigma H < 1 / 2 ↔ sigma < H)
    ∧ (hesitance sigma H = 1 / 2 ↔ sigma = H)
    ∧ (1 / 2 < hesitance sigma H ↔ H < sigma)
    ∧ eotvos g (hesitance sigma H) c1 (-c1)
      = 2 * hesitance sigma H * c1
    ∧ (∀ s2 : Rat, sigma < s2
        → eotvos g (hesitance sigma H) c1 c2
          < eotvos g (hesitance s2 H) c1 c2) := by
  have hg' : g ≠ 0 := by grind
  refine ⟨(width_zero_universality g H c1 c2 hg').1,
    eotvos_equal_coupling hg',
    hesitance_lt_half_iff hH hs,
    hesitance_eq_half_iff hH hs,
    hesitance_gt_half_iff hH hs,
    eotvos_opposite_coupling hg', ?_⟩
  intro s2 hlt
  exact eotvos_mono_width hg' hH hs hlt hc
    (hb sigma hs) (hb s2 (by grind))

/-- Main: Eötvös saturation. At unit-bounded
nonnegative couplings and hesitance below one the
readout is strictly inside unit magnitude, below the
hesitance-gap product, and below twice the gap over
the coupling sum; differential acceleration is
bounded by field times coupling gap at every width. -/
theorem eotvos_bound_saturation
    {g sigma H c1 c2 : Rat} (hg : 0 < g)
    (hH : 0 < H) (hs : 0 < sigma)
    (hc : c2 < c1) (hsum : 0 < c1 + c2)
    (hc1 : 0 ≤ c1) (hc1' : c1 ≤ 1)
    (hc2 : 0 ≤ c2) (hc2' : c2 ≤ 1) :
    absR (eotvos g (hesitance sigma H) c1 c2) < 1
    ∧ eotvos g (hesitance sigma H) c1 c2
      < hesitance sigma H * (c1 - c2)
    ∧ eotvos g (hesitance sigma H) c1 c2
      < 2 * (c1 - c2) / (c1 + c2)
    ∧ absR (diffAccel g (hesitance sigma H) c1 c2)
      ≤ g * absR (c1 - c2)
    ∧ 0 < eotvos g (hesitance sigma H) c1 c2 := by
  have hg' : g ≠ 0 := by grind
  have hh0 := hesitance_nonneg (sigma := sigma)
    (H := H) (by grind) hH
  have hh1 := hesitance_lt_one (sigma := sigma)
    (H := H) (by grind) hH
  refine ⟨eotvos_abs_lt_one_of_unit_couplings hg'
      hh0 hh1 hc1 hc1' hc2 hc2',
    eotvos_pos_bound_width hg' hH hs hc hsum,
    eotvos_lt_gap_over_sum hg'
      (hesitance_pos hs hH) hc hsum,
    diffAccel_abs_bound_width (g := g) (sigma := sigma)
      (H := H) (by grind) hH (by grind), ?_⟩
  exact (eotvos_pos_iff hg' (hesitance_pos hs hH)
    (by
      have h2 : (0:Rat)
          < hesitance sigma H * (c1 + c2) :=
        Rat.mul_pos (hesitance_pos hs hH) hsum
      grind)).mpr hc
