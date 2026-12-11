/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
public import LeanPool.FermiWindowDepletion.C181Broader.FixedBodyPlaneMonotone
public import LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellHardActionLimit
import all LeanPool.FermiWindowDepletion.C181Broader.FixedCellDirectionalRay
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Fixed Body Plane Grid Bounds -/

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Pointwise Topology

namespace C181Broader

private theorem fixedBody_action_value_eq {X Y : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℂ Y] [CompleteSpace Y]
    {G : X →L[ℂ] Y} {z a b : ℝ} (ha : IsEq10SpatialAction G z a)
    (hb : IsEq10SpatialAction G z b) : a = b := by
  classical
  obtain ⟨J, u, _⟩ := exists_hilbertBasis (𝕜:=ℂ) (E:=Y)
  exact tendsto_nhds_unique (ha u) (hb u)

private theorem fixedBody_printed_grid_mode_iff {d n : ℕ} (hn : 0 < n)
    (F : Set (PhysicalSpace d)) (k : LaurentModes d) :
    (2 * Real.pi) • forwardCycleMode (2 * Real.pi * (n : ℝ))⁻¹ k ∈ F ↔
      k ∈ fixedCellLaurentGrade ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' F) n := by
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  have ck : e ((2 * Real.pi) • forwardCycleMode (2 * Real.pi * (n : ℝ))⁻¹ k) =
      fixedCellRaySlope n k := by
    ext i
    change (2 * Real.pi) * ((k i : ℝ) * (2 * Real.pi * (n : ℝ))⁻¹) = (k i : ℝ) / (n : ℝ)
    field_simp [Real.pi_ne_zero, (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne']
  rw [← fixedCell_slope_mem_iff hn k, ← ck]
  exact (e.injective.mem_set_image (a := _) (s := F)).symm

private theorem fixedBody_plane_scaled_volume {d : ℕ} {R : ℝ} (hR : 0 ≤ R)
    (A : Set (PhysicalSpace d)) :
    volume.real (R • A) = R^d * volume.real A := by
  simp only [measureReal_def, Measure.addHaar_smul_of_nonneg volume hR,
    finrank_euclideanSpace_fin, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR _)]

private theorem fixedBody_printed_grid_errors {d : ℕ} {s : ℝ} (hs : 0 < s)
    (A F : Set (PhysicalSpace d)) (Fm : Set (Fin d → ℝ)) (hm : IsCompact Fm)
    (K : ℕ → Finset (LaurentModes d))
    (memK : ∀ n k, k ∈ K n ↔ k ∈ fixedCellLaurentGrade Fm n) :
    let e₁ := fun n : ℕ => ((8 : ℝ) / 7) * Real.log 8 *
      (volume.real ((s * (n : ℝ)) • A) * ((K n).card : ℝ) / (2 * Real.pi * (n : ℝ))^d) /
        (s * (n : ℝ))^(d + 1)
    let e₂ := fun n : ℕ => ((4 : ℝ) / 3) * Real.log 4 *
      (volume.real ((s * (n : ℝ)) • A) * volume.real F / (2 * Real.pi)^d) /
        (s * (n : ℝ))^(d + 1)
    Tendsto e₁ atTop (𝓝 0) ∧ Tendsto e₂ atTop (𝓝 0) := by
  dsimp only
  let g₁ := ((8 : ℝ) / 7) * Real.log 8 * (volume.real A / (2 * Real.pi)^d)
  let g₂ := ((4 : ℝ) / 3) * Real.log 4 * (volume.real A * volume.real F / (2 * Real.pi)^d)
  have hg₁ : 0 ≤ g₁ := by
    dsimp only [g₁]
    exact mul_nonneg (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
      (div_nonneg ENNReal.toReal_nonneg (by positivity))
  obtain ⟨M, hM⟩ := hm.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let D := (volume : Measure (Fin d → ℝ)).real (Metric.closedBall 0 (M + 1))
  have van (C : ℝ) : Tendsto (fun n : ℕ => C / (s * (n : ℝ))) atTop (𝓝 0) := by
    have t : Tendsto (fun n : ℕ => s * (n : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hs
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
      (tendsto_inv_atTop_zero.comp t).const_mul C
  have factor (n : ℕ) (hn : 0 < n) :
      ((8 : ℝ) / 7) * Real.log 8 *
        (volume.real ((s * (n : ℝ)) • A) * ((K n).card : ℝ) / (2 * Real.pi * (n : ℝ))^d) /
          (s * (n : ℝ))^(d + 1) = g₁ * (((K n).card : ℝ) / (n : ℝ)^d) / (s * (n : ℝ)) := by
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [fixedBody_plane_scaled_volume (mul_nonneg hs.le np.le) A]
    dsimp only [g₁]
    rw [pow_succ (s * (n : ℝ)), mul_pow (2 * Real.pi) (n : ℝ)]
    field_simp [hs.ne', np.ne', Real.pi_ne_zero]
  constructor
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (van (g₁ * D))
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [factor n hn]
      positivity
    · filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      rw [factor n hn]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (fixedCell_grade_volume_bound hn hM (K n) (fun k hk => (memK n k).mp hk)) hg₁)
        (mul_nonneg hs.le (Nat.cast_nonneg n))
  · apply (van g₂).congr'
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [fixedBody_plane_scaled_volume (mul_nonneg hs.le np.le) A]
    dsimp only [g₂]
    rw [pow_succ (s * (n : ℝ))]
    field_simp [hs.ne', np.ne', Real.pi_ne_zero]

private theorem fixedBody_grid_caps_at_real (a : ℝ → ℝ) (mono : MonotoneOn a (Ici 1))
    (p : ℕ) {s : ℝ} (hs : 0 < s) {low hi : ℕ → ℝ} {L U : ℝ}
    (loLim : Tendsto low atTop (𝓝 L)) (hiLim : Tendsto hi atTop (𝓝 U))
    (grid : ∀ᶠ n : ℕ in atTop, low n ≤ a (s * (n : ℝ)) / (s * (n : ℝ)) ^ p
      ∧ a (s * (n : ℝ)) / (s * (n : ℝ)) ^ p ≤ hi n) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, L-ε ≤ a R / R^p ∧ a R / R^p ≤ U + ε := by
  let lo : ℝ → ℕ := fun R => ⌊s⁻¹ * R⌋₊
  let up : ℝ → ℕ := fun R => ⌈s⁻¹ * R⌉₊
  have xTop : Tendsto (fun R : ℝ => s⁻¹ * R) atTop atTop :=
    tendsto_id.const_mul_atTop (inv_pos.mpr hs)
  have lTop : Tendsto lo atTop atTop := tendsto_nat_floor_atTop.comp xTop
  have uTop : Tendsto up atTop atTop := tendsto_nat_ceil_atTop.comp xTop
  have lOne : Tendsto (fun R : ℝ => s * (lo R : ℝ) / R) atTop (𝓝 1) := by
    simpa only [← mul_div_assoc, mul_inv_cancel₀ hs.ne'] using
      (tendsto_nat_floor_mul_div_atTop (a:=s⁻¹) (inv_nonneg.mpr hs.le)).const_mul s
  have uOne : Tendsto (fun R : ℝ => s * (up R : ℝ) / R) atTop (𝓝 1) := by
    simpa only [← mul_div_assoc, mul_inv_cancel₀ hs.ne'] using
      (tendsto_nat_ceil_mul_div_atTop (a:=s⁻¹) (inv_nonneg.mpr hs.le)).const_mul s
  have lLim : Tendsto (fun R : ℝ => low (lo R) * (s * (lo R : ℝ) / R)^p) atTop (𝓝 L) := by
    simpa only [one_pow, mul_one, Function.comp_apply] using (loLim.comp lTop).mul (lOne.pow p)
  have uLim : Tendsto (fun R : ℝ => hi (up R) * (s * (up R : ℝ) / R)^p) atTop (𝓝 U) := by
    simpa only [one_pow, mul_one, Function.comp_apply] using (hiLim.comp uTop).mul (uOne.pow p)
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ s * (n : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hs).eventually_ge_atTop 1
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℝ), lTop.eventually large, uTop.eventually large,
    lTop.eventually grid, uTop.eventually grid, (tendsto_order.1 lLim).1 (L-ε) (sub_lt_self L hε),
    (tendsto_order.1 uLim).2 (U + ε) (lt_add_of_pos_right U hε)] with R hR hl hu gl gu Lε Uε
  have Rpos : 0 < R := zero_lt_one.trans_le hR
  have lR : s * (lo R : ℝ) ≤ R := by
    have f := Nat.floor_le (mul_nonneg (inv_nonneg.mpr hs.le) Rpos.le)
    have z := mul_le_mul_of_nonneg_left f hs.le
    change s * (lo R : ℝ) ≤ s * (s⁻¹ * R) at z
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at z
  have Ru : R ≤ s * (up R : ℝ) := by
    have z := mul_le_mul_of_nonneg_left (Nat.le_ceil (s⁻¹ * R)) hs.le
    rwa [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul] at z
  have scale (m : ℕ) (hm : 1 ≤ s * (m : ℝ)) :
      a (s * (m : ℝ)) / (s * (m : ℝ))^p * (s * (m : ℝ) / R)^p = a (s * (m : ℝ)) / R^p := by
    rw [div_pow]
    field_simp [pow_ne_zero _ (zero_lt_one.trans_le hm).ne', pow_ne_zero _ Rpos.ne']
  have lb := mul_le_mul_of_nonneg_right gl.1
    (pow_nonneg (div_nonneg (zero_le_one.trans hl) Rpos.le) p)
  have ub := mul_le_mul_of_nonneg_right gu.2
    (pow_nonneg (div_nonneg (zero_le_one.trans hu) Rpos.le) p)
  rw [scale _ hl] at lb
  rw [scale _ hu] at ub
  have bot := div_le_div_of_nonneg_right (mono hl hR lR) (pow_nonneg Rpos.le p)
  have top := div_le_div_of_nonneg_right (mono hR hu Ru) (pow_nonneg Rpos.le p)
  exact ⟨Lε.le.trans (lb.trans bot), top.trans (ub.trans Uε.le)⟩

/-- At each admissible fixed cell and padding, the exact printed Eq. (10)
bounds, including both trace terms, pass to eventual upper and lower caps
at all real radii. The torus inputs are actual same-aperture actions for
the two displayed grades, not surrogate bounding sequences. -/
theorem fixedBody_printed_eq10_real_caps {d : ℕ} (hd : 0 < d)
    (A F : Set (PhysicalSpace d)) (hA : IsCompact A) (hF : IsCompact F)
    (cF : Convex ℝ F) {ρ : ℝ} (hρ : 0 < ρ)
    (insideF : Metric.closedBall (0 : PhysicalSpace d) ρ ⊆ F)
    (a : ℝ → ℝ) (ha : ∀ R : ℝ, 1 ≤ R → IsEq10SpatialAction (eq10PlaneInside F (R • A)) 0 (a R))
    (mono : MonotoneOn a (Ici 1)) :
    ∃ b > 0, ∃ s₀ > 0, ∀ s : ℝ, 0 < s → s < s₀ → ∀ α : ℝ, 0 < α →
      ∀ (Km Kp : ℕ → Finset (LaurentModes d)) (tm tp : ℕ → ℝ) {Tₘ Tₚ : ℝ},
      (∀ n k, k ∈ Km n ↔ k ∈ fixedCellLaurentGrade
        ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' ((1-b * s) • F)) n) →
      (∀ n k, k ∈ Kp n ↔ k ∈ fixedCellLaurentGrade
        ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)) '' ((1 + α) • F)) n) →
      (∀ n : ℕ, 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (iA : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
          IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (Km n) ((s * (n : ℝ)) • A) iA) 0
            (tm
            n)) →
      (∀ n : ℕ, 0 < n → ∃ (hL : 0 < 2 * Real.pi * (n : ℝ))
        (iA : (s * (n : ℝ)) • A ⊆ centralSpatialCell (inv_pos.mpr hL)),
          IsEq10SpatialAction (eq10TorusInside (inv_pos.mpr hL) (Kp n) ((s * (n : ℝ)) • A) iA) 0
            (tp
            n)) →
      Tendsto (fun n : ℕ => tm n / (s * (n : ℝ))^(d + 1)) atTop (𝓝 Tₘ) →
      Tendsto (fun n : ℕ => tp n / (s * (n : ℝ))^(d + 1)) atTop (𝓝 Tₚ) →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ R : ℝ in atTop, Tₘ-ε ≤ a R / R^(d + 1) ∧ a R / R^(d + 1) ≤ Tₚ + ε := by
  classical
  obtain ⟨b, hb, s₀, hs₀, finite⟩ := eq10_fixed_convex_body_printed_geometry hd A F hA hF cF hρ
    insideF
  refine ⟨b, hb, s₀, hs₀, fun s hs hsm α hα Km Kp tm tp Tₘ Tₚ km kp am ap lm lp => ?_⟩
  obtain ⟨N, atN⟩ := finite s hs hsm α hα
  let Fₘ := (1-b * s) • F
  let Fₚ := (1 + α) • F
  let e := WithLp.linearEquiv 2 ℝ (Fin d → ℝ)
  let e₁ := fun n : ℕ => ((8 : ℝ) / 7) * Real.log 8 *
    (volume.real ((s * (n : ℝ)) • A) * ((Km n).card : ℝ) / (2 * Real.pi * (n : ℝ))^d) /
      (s * (n : ℝ))^(d + 1)
  let e₂ := fun n : ℕ => ((4 : ℝ) / 3) * Real.log 4 *
    (volume.real ((s * (n : ℝ)) • A) * volume.real F / (2 * Real.pi)^d) /
      (s * (n : ℝ))^(d + 1)
  have hcm : IsCompact (e '' Fₘ) :=
    (hF.smul _).image (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).continuous
  obtain ⟨l₁, l₂⟩ := fixedBody_printed_grid_errors hs A F (e '' Fₘ) hcm Km km
  have lo : Tendsto (fun n : ℕ => tm n / (s * (n : ℝ))^(d + 1)-e₁ n) atTop (𝓝 Tₘ) := by
    simpa only [sub_zero] using lm.sub l₁
  have up : Tendsto (fun n : ℕ => tp n / (s * (n : ℝ))^(d + 1) + e₂ n) atTop (𝓝 Tₚ) := by
    simpa only [add_zero] using lp.add l₂
  apply fixedBody_grid_caps_at_real a mono (d + 1) hs lo up
  have large : ∀ᶠ n : ℕ in atTop, 1 ≤ s * (n : ℝ) :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop hs).eventually_ge_atTop 1
  filter_upwards [eventually_gt_atTop (0 : ℕ), eventually_ge_atTop N, large] with n hn hN hR
  obtain ⟨hL, iA, M, P, hm, hp, both⟩ := atN n hN
  have meq : M = Km n := Finset.ext (fun k =>
    (hm k).trans ((fixedBody_printed_grid_mode_iff hn Fₘ k).trans (km n k).symm))
  have peq : P = Kp n := Finset.ext (fun k =>
    (hp k).trans ((fixedBody_printed_grid_mode_iff hn Fₚ k).trans (kp n k).symm))
  subst M
  subst P
  obtain ⟨l, aR, r, al, ar, au, lR, Ru⟩ := both 0 le_rfl zero_le_one
  obtain ⟨_, _, tl⟩ := am n hn
  obtain ⟨_, _, tu⟩ := ap n hn
  rw [fixedBody_action_value_eq al tl, fixedBody_action_value_eq ar (ha _ hR)] at lR
  rw [fixedBody_action_value_eq au tu, fixedBody_action_value_eq ar (ha _ hR)] at Ru
  have den : 0 ≤ (s * (n : ℝ))^(d + 1) := pow_nonneg (zero_le_one.trans hR) _
  exact ⟨by simpa only [e₁, sub_div] using div_le_div_of_nonneg_right lR den,
    by simpa only [e₂, add_div] using div_le_div_of_nonneg_right Ru den⟩

end C181Broader
