/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle
-/

module

/-!
# Sector readout: declared channels and their basic geometry

Candidate model only. Claims only what is proved here.

Three readout channels are declared as exact rational functions of
one density ratio `x`: the heavy sector mass
`sectorA x = (511/1000) * x`, the light sector mass
`sectorB x = (1/10000000) * (1 + x/20)`, and the C19 stiffness
`stiffness x = 12 * x / 361`. The `0.511` calibration, both mass
forms, and the stiffness form are declared inputs. They are not
derived here from a C19 action, and no measured tie is claimed:
every theorem states what a value of one channel would force the
density and the other channels to be inside this declared model.

This project is the readout and identifiability layer. It does not
restate the DensityGradient mains (sector mass at lab density,
gradient term, stiffness gradient, compensation sign, stability
boundary, coupled decomposition): its headlines are overdetermined
triple-channel consistency, exact interval precision, chain readout
scaling, and coupled minimizers transported into readout
coordinates. Background only: Joe Bolle, Density-Gradient and
Bounce Gate Tests, Planet Y and AGC 322753 Stress Tests,
https://doi.org/10.5281/zenodo.25661461 (CC BY). This Lean
formalization is original work by Joe Bolle with Kai AI
assistance, released under Apache-2.0.
-/

namespace LeanPool.SectorReadout

public section

/-- Density field on lattice sites, for gradient readout. -/
abbrev Field := Nat → Rat

/-- Forward difference of a field. -/
@[expose] def D (f : Field) : Field := fun n => f (n + 1) - f n

/-- Constant field. -/
@[expose] def constField (c : Rat) : Field := fun _ => c

/-- Heavy sector mass at density ratio `x` (declared form,
`0.511` calibration declared, not derived). -/
@[expose] def sectorA (x : Rat) : Rat := (511 / 1000) * x

/-- Light sector mass at density ratio `x` (declared affine form). -/
@[expose] def sectorB (x : Rat) : Rat :=
  (1 / 10000000) * (1 + (1 / 20) * x)

/-- C19 stiffness at density `x` (declared form). -/
@[expose] def stiffness (x : Rat) : Rat := 12 * x / 361

/-- Compensating population `p = S0 - rho` at boundary `S0`. -/
@[expose] def compensation (S0 rho : Rat) : Rat := S0 - rho

/-- Density read back from a heavy sector mass. -/
@[expose] def invA (m : Rat) : Rat := (1000 / 511) * m

/-- Density read back from a light sector mass. -/
@[expose] def invB (m : Rat) : Rat := 20 * (10000000 * m - 1)

/-- Density read back from a stiffness value. -/
@[expose] def invK (k : Rat) : Rat := 361 * k / 12

/-- The full readout triple at density `x`. -/
@[expose] def readoutTriple (x : Rat) : Rat × Rat × Rat :=
  (sectorA x, sectorB x, stiffness x)

/-- Sum of the two sector masses. -/
@[expose] def sectorSum (x : Rat) : Rat := sectorA x + sectorB x

/-- Product of the two sector masses. -/
@[expose] def sectorProduct (x : Rat) : Rat := sectorA x * sectorB x

/-- Heavy-minus-light sector gap. -/
@[expose] def sectorGap (x : Rat) : Rat := sectorA x - sectorB x

/-- Absolute value on `Rat` (Lean core has no `|·|` for `Rat`). -/
@[expose] def absRat (x : Rat) : Rat := x.abs

/-! ## Absolute value toolkit -/

theorem absRat_of_nonneg {x : Rat} (h : 0 ≤ x) : absRat x = x :=
  Rat.abs_of_nonneg h

theorem absRat_of_neg {x : Rat} (h : ¬ 0 ≤ x) : absRat x = -x :=
  Rat.abs_of_nonpos (Rat.le_of_lt (Rat.not_le.mp h))

theorem absRat_nonneg (x : Rat) : 0 ≤ absRat x :=
  Rat.abs_nonneg

theorem absRat_neg (x : Rat) : absRat (-x) = absRat x :=
  Rat.abs_neg

theorem le_absRat (x : Rat) : x ≤ absRat x := by
  unfold absRat Rat.abs; split <;> grind

theorem neg_le_absRat (x : Rat) : -x ≤ absRat x := by
  unfold absRat Rat.abs; split <;> grind

theorem absRat_le_iff {x e : Rat} :
    absRat x ≤ e ↔ -e ≤ x ∧ x ≤ e := by
  unfold absRat Rat.abs; split <;> constructor <;> intro h <;> grind

theorem absRat_lt_iff {x e : Rat} :
    absRat x < e ↔ -e < x ∧ x < e := by
  unfold absRat Rat.abs; split <;> constructor <;> intro h <;> grind

theorem absRat_eq_zero_iff {x : Rat} : absRat x = 0 ↔ x = 0 :=
  Rat.abs_eq_zero_iff

theorem absRat_pos_iff {x : Rat} : 0 < absRat x ↔ x ≠ 0 :=
  Rat.abs_pos_iff

/-- Triangle inequality for `absRat`. -/
theorem absRat_add_le (x y : Rat) :
    absRat (x + y) ≤ absRat x + absRat y := by
  have h1 : x + y ≤ absRat x + absRat y := by
    have := le_absRat x; have := le_absRat y; grind
  have h2 : -(absRat x + absRat y) ≤ x + y := by
    have := neg_le_absRat x; have := neg_le_absRat y; grind
  exact absRat_le_iff.mpr ⟨h2, h1⟩

theorem absRat_sub_le (x y z : Rat) :
    absRat (x - z) ≤ absRat (x - y) + absRat (y - z) := by
  have h := absRat_add_le (x - y) (y - z)
  have he : x - y + (y - z) = x - z := by grind
  rw [he] at h; exact h

/-- Scaling an absolute value by a nonnegative factor. -/
theorem absRat_mul_of_nonneg {c : Rat} (hc : 0 ≤ c) (x : Rat) :
    absRat (c * x) = c * absRat x := by
  by_cases hx : 0 ≤ x
  · rw [absRat_of_nonneg hx,
      absRat_of_nonneg (Rat.mul_nonneg hc hx)]
  · by_cases hc0 : c = 0
    · subst hc0; simp [absRat, Rat.abs]
    · have hcx : ¬ 0 ≤ c * x := by
        intro h
        have hcpos : 0 < c := by grind
        have hxneg : x < 0 := by grind
        have hpos := Rat.mul_pos hcpos
          (show (0 : Rat) < -x by grind)
        have he : c * (-x) = -(c * x) := by grind
        rw [he] at hpos
        grind
      rw [absRat_of_neg hx, absRat_of_neg hcx]; grind

theorem sq_nonneg_rat (x : Rat) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -x := by grind
    have := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_rat {x : Rat} (hx : x ≠ 0) : 0 < x * x := by
  have hnn := sq_nonneg_rat x
  by_cases hz : x * x = 0
  · exfalso
    rcases Rat.mul_eq_zero.mp hz with h | h <;> exact hx h
  · grind

/-! ## Calibration points and channel values -/

/-- All three channel values at lab density `x = 1`, in one
statement. The heavy value `511/1000` is the declared calibration. -/
theorem readout_at_lab :
    readoutTriple 1 = (511 / 1000, 21 / 200000000, 12 / 361) := by
  simp [readoutTriple, sectorA, sectorB, stiffness] <;> grind

theorem readout_at_zero :
    readoutTriple 0 = (0, 1 / 10000000, 0) := by
  simp [readoutTriple, sectorA, sectorB, stiffness] <;> grind

/-- Density at which the heavy sector mass is exactly `1`. -/
theorem sectorA_unit : sectorA (1000 / 511) = 1 := by
  simp [sectorA] <;> grind

/-- Density at which stiffness is exactly `1`. -/
theorem stiffness_unit : stiffness (361 / 12) = 1 := by
  simp [stiffness] <;> grind

/-- The light sector vanishes exactly at density `-20`: the affine
offset is visible as a shifted zero, unlike the other channels. -/
theorem sectorB_zero_iff {x : Rat} : sectorB x = 0 ↔ x = -20 := by
  simp [sectorB]
  constructor <;> intro h <;> grind

theorem sectorA_zero_iff {x : Rat} : sectorA x = 0 ↔ x = 0 := by
  simp [sectorA]
  constructor <;> intro h <;> grind

theorem stiffness_zero_iff {x : Rat} : stiffness x = 0 ↔ x = 0 := by
  simp [stiffness]
  constructor <;> intro h <;> grind

/-! ## Signs: each channel reports the sign of its own zero -/

theorem sectorA_pos_iff {x : Rat} : 0 < sectorA x ↔ 0 < x := by
  simp [sectorA]
  constructor <;> intro h <;> grind

theorem stiffness_pos_iff {x : Rat} : 0 < stiffness x ↔ 0 < x := by
  simp [stiffness]
  constructor <;> intro h <;> grind

theorem sectorB_pos_iff {x : Rat} : 0 < sectorB x ↔ -20 < x := by
  simp [sectorB]
  constructor <;> intro h <;> grind

theorem sectorA_nonneg_iff {x : Rat} : 0 ≤ sectorA x ↔ 0 ≤ x := by
  simp [sectorA]
  constructor <;> intro h <;> grind

theorem stiffness_nonneg_iff {x : Rat} :
    0 ≤ stiffness x ↔ 0 ≤ x := by
  simp [stiffness]
  constructor <;> intro h <;> grind

theorem sectorB_nonneg_iff {x : Rat} : 0 ≤ sectorB x ↔ -20 ≤ x := by
  simp [sectorB]
  constructor <;> intro h <;> grind

/-! ## Order: every channel is strictly monotone with exact slope -/

theorem sectorA_lt_iff {x y : Rat} :
    sectorA x < sectorA y ↔ x < y := by
  simp [sectorA]
  constructor <;> intro h <;> grind

theorem sectorB_lt_iff {x y : Rat} :
    sectorB x < sectorB y ↔ x < y := by
  simp [sectorB]
  constructor <;> intro h <;> grind

theorem stiffness_lt_iff {x y : Rat} :
    stiffness x < stiffness y ↔ x < y := by
  simp [stiffness]
  constructor <;> intro h <;> grind

theorem sectorA_le_iff {x y : Rat} :
    sectorA x ≤ sectorA y ↔ x ≤ y := by
  simp [sectorA]
  constructor <;> intro h <;> grind

theorem sectorB_le_iff {x y : Rat} :
    sectorB x ≤ sectorB y ↔ x ≤ y := by
  simp [sectorB]
  constructor <;> intro h <;> grind

theorem stiffness_le_iff {x y : Rat} :
    stiffness x ≤ stiffness y ↔ x ≤ y := by
  simp [stiffness]
  constructor <;> intro h <;> grind

/-! ## Differences: exact channel slopes, no approximation -/

theorem sectorA_sub (x y : Rat) :
    sectorA x - sectorA y = (511 / 1000) * (x - y) := by
  simp [sectorA] <;> grind

theorem sectorB_sub (x y : Rat) :
    sectorB x - sectorB y = (1 / 200000000) * (x - y) := by
  simp [sectorB] <;> grind

theorem stiffness_sub (x y : Rat) :
    stiffness x - stiffness y = (12 / 361) * (x - y) := by
  simp [stiffness] <;> grind

private theorem channel_eq_iff_of_sub {f : Rat → Rat} {slope x y : Rat}
    (nonzero : slope ≠ 0) (difference : f x - f y = slope * (x - y)) :
    f x = f y ↔ x = y := by
  constructor
  · intro equal
    have zero : slope * (x - y) = 0 := by grind
    have := (Rat.mul_eq_zero.mp zero).resolve_left nonzero
    grind
  · rintro rfl
    rfl

theorem sectorA_eq_iff {x y : Rat} :
    sectorA x = sectorA y ↔ x = y :=
  channel_eq_iff_of_sub (by grind) (sectorA_sub x y)

theorem sectorB_eq_iff {x y : Rat} :
    sectorB x = sectorB y ↔ x = y :=
  channel_eq_iff_of_sub (by grind) (sectorB_sub x y)

theorem stiffness_eq_iff {x y : Rat} :
    stiffness x = stiffness y ↔ x = y :=
  channel_eq_iff_of_sub (by grind) (stiffness_sub x y)

/-- Sensitivity ratio: a heavy-mass difference is exactly
`102200000` times the light-mass difference at the same two
densities. The light channel is that much less sensitive. -/
theorem sectorA_sub_eq_scaled_sectorB_sub (x y : Rat) :
    sectorA x - sectorA y
      = 102200000 * (sectorB x - sectorB y) := by
  simp [sectorA, sectorB] <;> grind

theorem sectorA_sub_eq_scaled_stiffness_sub (x y : Rat) :
    sectorA x - sectorA y
      = (184471 / 12000) * (stiffness x - stiffness y) := by
  simp [sectorA, stiffness] <;> grind

theorem stiffness_sub_eq_scaled_sectorB_sub (x y : Rat) :
    stiffness x - stiffness y
      = (2400000000 / 361) * (sectorB x - sectorB y) := by
  simp [stiffness, sectorB] <;> grind

theorem abs_sectorA_sub (x y : Rat) :
    absRat (sectorA x - sectorA y)
      = (511 / 1000) * absRat (x - y) := by
  rw [sectorA_sub, absRat_mul_of_nonneg (by grind)]

theorem abs_sectorB_sub (x y : Rat) :
    absRat (sectorB x - sectorB y)
      = (1 / 200000000) * absRat (x - y) := by
  rw [sectorB_sub, absRat_mul_of_nonneg (by grind)]

theorem abs_stiffness_sub (x y : Rat) :
    absRat (stiffness x - stiffness y)
      = (12 / 361) * absRat (x - y) := by
  rw [stiffness_sub, absRat_mul_of_nonneg (by grind)]

/-! ## Affine structure of the channels -/

theorem sectorA_add (x y : Rat) :
    sectorA (x + y) = sectorA x + sectorA y := by
  simp [sectorA] <;> grind

theorem stiffness_add (x y : Rat) :
    stiffness (x + y) = stiffness x + stiffness y := by
  simp [stiffness] <;> grind

/-- The light channel is affine, not linear: shifting density by
`y` shifts the light mass by `y / 200000000` from any base. -/
theorem sectorB_add (x y : Rat) :
    sectorB (x + y) = sectorB x + y / 200000000 := by
  simp [sectorB] <;> grind

theorem sectorA_smul (c x : Rat) :
    sectorA (c * x) = c * sectorA x := by
  simp [sectorA] <;> grind

theorem stiffness_smul (c x : Rat) :
    stiffness (c * x) = c * stiffness x := by
  simp [stiffness] <;> grind

theorem sectorB_smul_sub (c x : Rat) :
    sectorB (c * x) - 1 / 10000000
      = c * (sectorB x - 1 / 10000000) := by
  simp [sectorB] <;> grind

/-- Midpoint preservation: every channel maps a density midpoint
to the midpoint of the channel values. Readout commutes with
averaging, exactly. -/
theorem sectorA_midpoint (x y : Rat) :
    sectorA ((x + y) / 2) = (sectorA x + sectorA y) / 2 := by
  simp [sectorA] <;> grind

theorem sectorB_midpoint (x y : Rat) :
    sectorB ((x + y) / 2) = (sectorB x + sectorB y) / 2 := by
  simp [sectorB] <;> grind

theorem stiffness_midpoint (x y : Rat) :
    stiffness ((x + y) / 2)
      = (stiffness x + stiffness y) / 2 := by
  simp [stiffness] <;> grind

/-! ## Sum, product, and gap closed forms -/

theorem sectorSum_formula (x : Rat) :
    sectorSum x
      = (102200001 / 200000000) * x + 1 / 10000000 := by
  simp [sectorSum, sectorA, sectorB] <;> grind

theorem sectorGap_formula (x : Rat) :
    sectorGap x
      = (102199999 / 200000000) * x - 1 / 10000000 := by
  simp [sectorGap, sectorA, sectorB] <;> grind

theorem sectorProduct_formula (x : Rat) :
    sectorProduct x
      = (511 / 200000000000) * (x * x)
        + (511 / 10000000000) * x := by
  simp [sectorProduct, sectorA, sectorB] <;> grind

theorem sectorSum_sub (x y : Rat) :
    sectorSum x - sectorSum y
      = (102200001 / 200000000) * (x - y) := by
  simp [sectorSum, sectorA, sectorB] <;> grind

theorem sectorGap_sub (x y : Rat) :
    sectorGap x - sectorGap y
      = (102199999 / 200000000) * (x - y) := by
  simp [sectorGap, sectorA, sectorB] <;> grind

/-! ## Compensation boundary read through every channel -/

/-- Distance to the compensation boundary, read in heavy mass:
`sectorA S0 - sectorA rho` is `511/1000` of the compensation. -/
theorem sectorA_boundary_gap (S0 rho : Rat) :
    sectorA S0 - sectorA rho
      = (511 / 1000) * compensation S0 rho :=
  sectorA_sub S0 rho

theorem sectorB_boundary_gap (S0 rho : Rat) :
    sectorB S0 - sectorB rho
      = (1 / 200000000) * compensation S0 rho :=
  sectorB_sub S0 rho

theorem stiffness_boundary_gap (S0 rho : Rat) :
    stiffness S0 - stiffness rho
      = (12 / 361) * compensation S0 rho :=
  stiffness_sub S0 rho

/-- Below the boundary, all three channels sit strictly below
their boundary values; above it, strictly above. The boundary is
visible in every channel with the same sign. -/
theorem below_boundary_all_channels {S0 rho : Rat}
    (h : rho < S0) :
    sectorA rho < sectorA S0 ∧ sectorB rho < sectorB S0
      ∧ stiffness rho < stiffness S0
      ∧ 0 < compensation S0 rho := by
  refine ⟨sectorA_lt_iff.mpr h, sectorB_lt_iff.mpr h,
    stiffness_lt_iff.mpr h, ?_⟩
  simp [compensation] <;> grind

theorem above_boundary_all_channels {S0 rho : Rat}
    (h : S0 < rho) :
    sectorA S0 < sectorA rho ∧ sectorB S0 < sectorB rho
      ∧ stiffness S0 < stiffness rho
      ∧ compensation S0 rho < 0 := by
  refine ⟨sectorA_lt_iff.mpr h, sectorB_lt_iff.mpr h,
    stiffness_lt_iff.mpr h, ?_⟩
  simp [compensation] <;> grind

theorem at_boundary_all_channels (S0 : Rat) :
    compensation S0 S0 = 0 ∧ sectorA S0 = (511 / 1000) * S0
      ∧ stiffness S0 = 12 * S0 / 361 := by
  refine ⟨?_, rfl, rfl⟩
  show S0 - S0 = 0
  grind

/-- Bounded density gives bounded channels, with exact endpoints:
for `0 ≤ x ≤ 1` every channel lies between its lab endpoints. -/
theorem channels_bounded_lab {x : Rat}
    (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ sectorA x ∧ sectorA x ≤ 511 / 1000
      ∧ 1 / 10000000 ≤ sectorB x ∧ sectorB x ≤ 21 / 200000000
      ∧ 0 ≤ stiffness x ∧ stiffness x ≤ 12 / 361 := by
  simp [sectorA, sectorB, stiffness]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind

end

end LeanPool.SectorReadout
