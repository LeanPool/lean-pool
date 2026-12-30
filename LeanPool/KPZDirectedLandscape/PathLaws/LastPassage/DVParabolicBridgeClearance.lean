/-
Copyright (c) 2026 Christopher Janjigian. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Janjigian
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.PathLaws.LastPassage.DVBridgeChannelClearance

/-! The parabolic-wall channel estimate in Dauvergne–Virág Lemma 7.3, Step 3. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal

namespace PathLaws

/-- The raised parabolic wall in Dauvergne–Virág Lemma 7.3, Step 3,
with height parameter `c`. -/
def dvParabolicWall {T : ℝ} (c : ℝ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun u => c - u.val ^ 2, by fun_prop⟩

/-- Strict row order and avoidance of the raised parabolic wall in
Dauvergne–Virág Lemma 7.3, Step 3. -/
def dvParabolicAvoidance {n : ℕ} {T : ℝ} (c : ℝ) :
    Set (Fin (n + 1) → C(Icc (0 : ℝ) T, ℝ)) :=
  {p | (∀ i : Fin n, ∀ u, p i.castSucc u < p i.succ u) ∧
    (∀ u, dvParabolicWall c u < p 0 u)}

/-- Parabolic avoidance is measurable by `DL.measurableSet_physical_avoiding`,
as required in Dauvergne–Virág Lemma 7.3, Step 3. -/
theorem measurableSet_dvParabolicAvoidance {n : ℕ} {T c : ℝ} :
    MeasurableSet (dvParabolicAvoidance (n := n) (T := T) c) := by
  -- Adjacent order gives strict monotonicity and extends the wall bound to every row.
  have he : dvParabolicAvoidance (n := n) (T := T) c =
      {p | (∀ i u, dvParabolicWall c u < p i u) ∧ ∀ u, StrictMono (fun i => p i u)} := by
    ext p
    constructor
    · rintro ⟨ho, hl⟩
      have hs : ∀ u, StrictMono (fun i => p i u) := fun u =>
        Fin.strictMono_iff_lt_succ.mpr (fun i => ho i u)
      exact ⟨fun i u => lt_of_lt_of_le (hl u) ((hs u).monotone (Fin.zero_le i)), hs⟩
    · rintro ⟨hl, ho⟩
      exact ⟨fun i u => Fin.strictMono_iff_lt_succ.mp (ho u) i, hl 0⟩
  rw [he]
  exact DL.measurableSet_physical_avoiding T (dvParabolicWall c)

/-- The parabolic wall lies below a bottom channel with endpoint margins, as in
Dauvergne–Virág Lemma 7.3, Step 3, equation (61). -/
theorem dv_parabolic_wall_below_channel {T b u c x y p : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hb : 1 ≤ b) (hu₀ : 0 ≤ u) (huT : u ≤ T)
    (hx : b * Real.sqrt T ≤ x - c)
    (hy : b * Real.sqrt T ≤ y - (c - T ^ 2))
    (hp : |p - (x + u / T * (y - x))| < b * Real.sqrt T / 2) :
    c - u ^ 2 < p := by
  -- Interpolate the endpoint margins above the chord of the wall.
  have hg := dv_affine_gap hT ⟨hu₀, huT⟩ hx hy
  have hu_div : u / T * T ^ 2 = u * T := by
    field_simp [hT.ne']
  have hchord : c + b * Real.sqrt T - u * T ≤ x + u / T * (y - x) := by
    nlinarith [hg, hu_div]
  -- The parabolic excess is at most a half channel width.
  have hT_le_sqrt : T ≤ Real.sqrt T := by
    have h_sq := Real.sq_sqrt hT.le
    have h_sqrt := Real.sqrt_nonneg T
    nlinarith
  have hwall : u * T - u ^ 2 ≤ T ^ 2 / 4 := by
    nlinarith [sq_nonneg (u - T / 2)]
  have hquarter : T ^ 2 / 4 ≤ T / 2 := by nlinarith
  have hsqrt_le : Real.sqrt T ≤ b * Real.sqrt T := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb) (Real.sqrt_nonneg T)]
  have hexcursion : u * T - u ^ 2 ≤ b * Real.sqrt T / 2 := by
    linarith
  -- The strict channel bound leaves the bottom path strictly above the wall.
  have hp_lower := (abs_lt.mp hp).1
  linarith

/-- The strict channels imply parabolic avoidance and exterior chord clearance
in Dauvergne–Virág Lemma 7.3, Step 3, equations (60)–(61), using
`dvBridgeChannels_subset` and `dv_parabolic_wall_below_channel`. -/
theorem dvBridgeChannels_subset_parabolic {n : ℕ} {T b δ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hb : 1 ≤ b)
    (x y : Fin (n + 1) → ℝ) (c v₀ v₁ : ℝ)
    (hgap₀ : ∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc)
    (hgap₁ : ∀ i : Fin n, b * Real.sqrt T ≤ y i.succ - y i.castSucc)
    (hl₀ : b * Real.sqrt T ≤ x 0 - c)
    (hl₁ : b * Real.sqrt T ≤ y 0 - (c - T ^ 2))
    (hv₀ : δ + b * Real.sqrt T / 2 ≤ v₀ - x (Fin.last n))
    (hv₁ : δ + b * Real.sqrt T / 2 ≤ v₁ - y (Fin.last n)) :
    dvBridgeChannels hT b x y ⊆
      dvParabolicAvoidance c ∩ dvBridgeClearance δ v₀ v₁ := by
  intro p hp
  -- The affine channel result supplies row order and exterior clearance.
  have ha := dvBridgeChannels_subset hT (by linarith : 0 < b) x y c (c - T ^ 2)
    v₀ v₁ hgap₀ hgap₁ hl₀ hl₁ hv₀ hv₁ hp
  refine ⟨⟨ha.1.1, ?_⟩, ha.2⟩
  -- The bottom channel also clears the excess of the parabola over its chord.
  intro u
  exact dv_parabolic_wall_below_channel hT hT₁ hb u.property.1 u.property.2 hl₀ hl₁
    (dv_norm_channel_implies_pointwise hT (x 0) (y 0) (p 0) (hp 0) u)

/-- The conditioned variance-two bridge product satisfies the clearance bound
in Dauvergne–Virág Lemma 7.3, equations (60)–(61), by
`dvBridgeChannels_mass` and `dv_conditioned_success_lower_bound`. -/
theorem dvParabolicBridge_conditioned_clearance {n : ℕ} {T b δ : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hb : 1 ≤ b)
    (x y : Fin (n + 1) → ℝ) (c v₀ v₁ : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (hgap₀ : ∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc)
    (hgap₁ : ∀ i : Fin n, b * Real.sqrt T ≤ y i.succ - y i.castSucc)
    (hl₀ : b * Real.sqrt T ≤ x 0 - c)
    (hl₁ : b * Real.sqrt T ≤ y 0 - (c - T ^ 2))
    (hv₀ : δ + b * Real.sqrt T / 2 ≤ v₀ - x (Fin.last n))
    (hv₁ : δ + b * Real.sqrt T / 2 ≤ v₁ - y (Fin.last n)) :
    1 - (n + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64)) ≤
      cond (dvBridgeProduct hT x y W) (dvParabolicAvoidance c)
        (dvBridgeClearance δ v₀ v₁) := by
  have : IsProbabilityMeasure (dvBridgeProduct hT x y W) := by
    unfold dvBridgeProduct
    infer_instance
  -- The Gaussian channel mass transfers through the avoiding conditioning.
  exact (dvBridgeChannels_mass hT (by linarith) x y W hW).trans
    (dv_conditioned_success_lower_bound _ _ _ _ measurableSet_dvParabolicAvoidance
      (dvBridgeChannels_subset_parabolic hT hT₁ hb x y c v₀ v₁
        hgap₀ hgap₁ hl₀ hl₁ hv₀ hv₁))

/-- A positive Gaussian channel lower bound gives nonzero parabolic avoidance
mass in Dauvergne–Virág Lemma 7.3, Step 3, by `dvBridgeChannels_mass` and
`dvBridgeChannels_subset_parabolic`. -/
theorem dvParabolicAvoidance_pos {n : ℕ} {T b : ℝ}
    (hT : 0 < T) (hT₁ : T ≤ 1) (hb : 1 ≤ b)
    (x y : Fin (n + 1) → ℝ) (c : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hW : IsBrownianReal (fun u w => w u) (W : Measure C(ℝ≥0, ℝ)))
    (hgap₀ : ∀ i : Fin n, b * Real.sqrt T ≤ x i.succ - x i.castSucc)
    (hgap₁ : ∀ i : Fin n, b * Real.sqrt T ≤ y i.succ - y i.castSucc)
    (hl₀ : b * Real.sqrt T ≤ x 0 - c)
    (hl₁ : b * Real.sqrt T ≤ y 0 - (c - T ^ 2))
    (hlarge : 0 < 1 - (n + 1 : ℕ) * ENNReal.ofReal (4 * Real.exp (-(b ^ 2) / 64))) :
    dvBridgeProduct hT x y W (dvParabolicAvoidance c) ≠ 0 := by
  -- An auxiliary exterior chord supplies the unused clearance requirement.
  have hv₀ : 0 + b * Real.sqrt T / 2 ≤
      (x (Fin.last n) + b * Real.sqrt T / 2) - x (Fin.last n) := by linarith
  have hv₁ : 0 + b * Real.sqrt T / 2 ≤
      (y (Fin.last n) + b * Real.sqrt T / 2) - y (Fin.last n) := by linarith
  have hsub := dvBridgeChannels_subset_parabolic (δ := 0) hT hT₁ hb x y c
    (x (Fin.last n) + b * Real.sqrt T / 2) (y (Fin.last n) + b * Real.sqrt T / 2)
    hgap₀ hgap₁ hl₀ hl₁ hv₀ hv₁
  -- Positive channel mass transfers to the containing avoidance event.
  have hm := dvBridgeChannels_mass hT (by linarith : 0 < b) x y W hW
  exact (lt_of_lt_of_le hlarge (hm.trans (measure_mono fun p hp => (hsub hp).1))).ne'

/-- The parabolic avoiding law is a probability measure when its avoidance
mass is nonzero, by `cond_isProbabilityMeasure` (DV Lemma 7.3, Step 3). -/
theorem dvParabolicBridge_conditioned_isProbabilityMeasure {n : ℕ} {T : ℝ}
    (hT : 0 < T) (x y : Fin (n + 1) → ℝ) (c : ℝ)
    (W : ProbabilityMeasure C(ℝ≥0, ℝ))
    (hpos : dvBridgeProduct hT x y W (dvParabolicAvoidance c) ≠ 0) :
    IsProbabilityMeasure (cond (dvBridgeProduct hT x y W) (dvParabolicAvoidance c)) := by
  -- Normalize the restricted product using its nonzero avoiding mass.
  have : IsProbabilityMeasure (dvBridgeProduct hT x y W) := by
    unfold dvBridgeProduct
    infer_instance
  exact cond_isProbabilityMeasure hpos

end PathLaws
