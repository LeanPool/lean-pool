/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.MeasuredColdFront

/-!
# Boundary width / scatter attenuation of the bounce

Candidate only. Bounce predicted, not measured. No fitting:
no parameter here is chosen to match a measured reflection,
because no measured reflection exists yet.

Declared rational attenuation model: dimensionless boundary
load `t >= 0` (width and scatter combined, e.g. `(k*w)^2`
plus a scatter term, declared not derived), attenuation
`A(t) = 1 / (1 + t)`, effective coherent bounce
`R_eff = R_sharp * A(t)`. The gate (gate.py) checks the
qualitative law in an exact 1D transfer-matrix model:
width attenuates monotonically, roughness attenuates the
coherent part and feeds a diffuse part, and attenuation
never raises `|R|` above the sharp value. This file proves
the rational-model consequences exactly.

Headline prediction (A3667): sharp box top is below
`57/100`, so every attenuated value is below `57/100`.
Reaching `57/100` needs impedance ratio exactly `157/43`,
above the stated box top `3619/1000`. A future measured
coherent `R >= 57/100` therefore falsifies the stated box
or the impedance law; boundary scatter cannot explain it,
because scatter only pulls the coherent bounce down.
-/

namespace LeanPool.BounceInterface

public section

/-- Sharp-interface bounce from impedance ratio; same formula
as `rFromZRatio`, kept local so attenuation statements read
against the sharp value. -/
@[expose] def rSharp (z : Rat) : Rat := (z - 1) / (z + 1)

/-- Declared attenuation factor for boundary load `t`. -/
@[expose] def atten (t : Rat) : Rat := 1 / (1 + t)

/-- Effective coherent bounce under width/scatter load. -/
@[expose] def rEff (z t : Rat) : Rat := rSharp z * atten t

/-- Diffuse (incoherent) reflected energy in this model:
sharp reflected energy minus coherent reflected energy. -/
@[expose] def diffuse (z t : Rat) : Rat :=
  rSharp z * rSharp z - rEff z t * rEff z t

theorem atten_zero : atten 0 = 1 := by unfold atten; grind

theorem rEff_zero_load (z : Rat) : rEff z 0 = rSharp z := by
  unfold rEff; rw [atten_zero]; grind

theorem atten_pos {t : Rat} (ht : 0 ≤ t) : 0 < atten t := by
  unfold atten
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 + t)]; grind

theorem atten_le_one {t : Rat} (ht : 0 ≤ t) : atten t ≤ 1 := by
  by_cases h : t = 0
  · rw [h, atten_zero]; grind
  · have hpos : 0 < t := by grind
    unfold atten
    have hlt : (1 : Rat) / (1 + t) < 1 := by
      rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + t)]; grind
    grind

theorem atten_lt_one {t : Rat} (ht : 0 < t) : atten t < 1 := by
  unfold atten
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + t)]; grind

/-- More boundary load, strictly less attenuation factor. -/
theorem atten_anti {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    atten b < atten a := by
  have hdiff : atten a - atten b
      = (b - a) / ((1 + a) * (1 + b)) := by
    unfold atten; grind
  have hden : (0 : Rat) < (1 + a) * (1 + b) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : (0 : Rat) < atten a - atten b := by
    rw [hdiff, Rat.lt_div_iff hden]; grind
  grind

theorem rSharp_nonneg {z : Rat} (hz : 1 ≤ z) : 0 ≤ rSharp z := by
  by_cases h : z = 1
  · rw [h]; unfold rSharp; grind
  · have hpos : 0 < rSharp z := by
      unfold rSharp
      rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]; grind
    grind

theorem rEff_nonneg {z t : Rat} (hz : 1 ≤ z) (ht : 0 ≤ t) :
    0 ≤ rEff z t := by
  unfold rEff
  exact Rat.mul_nonneg (rSharp_nonneg hz) (by
    have := atten_pos ht; grind)

/-- Attenuation never raises a nonnegative sharp bounce. -/
theorem rEff_le_sharp {z t : Rat} (hz : 1 ≤ z) (ht : 0 ≤ t) :
    rEff z t ≤ rSharp z := by
  have hr : 0 ≤ rSharp z := rSharp_nonneg hz
  unfold rEff
  have h := atten_le_one ht
  have hp := atten_pos ht
  grind [Rat.mul_le_mul_of_nonneg_left h hr]

/-- Positive load strictly attenuates a positive bounce. -/
theorem rEff_lt_sharp {z t : Rat} (hz : 1 < z) (ht : 0 < t) :
    rEff z t < rSharp z := by
  have hr : 0 < rSharp z := by
    unfold rSharp
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]; grind
  unfold rEff
  have h := atten_lt_one ht
  grind [Rat.mul_lt_mul_of_pos_left h hr]

/-- More load, strictly smaller effective bounce. -/
theorem rEff_anti {z a b : Rat} (hz : 1 < z) (ha : 0 ≤ a)
    (hab : a < b) : rEff z b < rEff z a := by
  have hr : 0 < rSharp z := by
    unfold rSharp
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]; grind
  unfold rEff
  have h := atten_anti ha hab
  grind [Rat.mul_lt_mul_of_pos_left h hr]

/-- Sign is preserved: attenuation cannot flip the bounce. -/
theorem rEff_pos {z t : Rat} (hz : 1 < z) (ht : 0 ≤ t) :
    0 < rEff z t := by
  have hr : 0 < rSharp z := by
    unfold rSharp
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]; grind
  unfold rEff
  exact Rat.mul_pos hr (atten_pos ht)

/-- Diffuse energy is nonnegative and coherent plus diffuse
equals sharp reflected energy, by construction. -/
theorem diffuse_nonneg {z t : Rat} (hz : 1 ≤ z) (ht : 0 ≤ t) :
    0 ≤ diffuse z t := by
  have h1 := rEff_le_sharp hz ht
  have h2 := rEff_nonneg hz ht
  have hr := rSharp_nonneg hz
  have h3 : rEff z t * rEff z t ≤ rSharp z * rEff z t :=
    Rat.mul_le_mul_of_nonneg_right h1 h2
  have h4 : rSharp z * rEff z t ≤ rSharp z * rSharp z :=
    Rat.mul_le_mul_of_nonneg_left h1 hr
  unfold diffuse
  grind

theorem coherent_add_diffuse (z t : Rat) :
    rEff z t * rEff z t + diffuse z t = rSharp z * rSharp z := by
  unfold diffuse; grind

theorem diffuse_zero_load (z : Rat) : diffuse z 0 = 0 := by
  unfold diffuse; rw [rEff_zero_load]; grind

/-! ## The 0.57 target, exactly -/

/-- Impedance ratio needed for sharp bounce `57/100`. -/
theorem rSharp_157_43 : rSharp (157 / 43) = 57 / 100 := by
  unfold rSharp; grind

/-- Sharp bounce is strictly monotone in impedance ratio. -/
theorem rSharp_mono {a b : Rat} (ha : 0 < a) (hab : a < b) :
    rSharp a < rSharp b := by
  have hdiff : rSharp b - rSharp a
      = 2 * (b - a) / ((a + 1) * (b + 1)) := by
    unfold rSharp; grind
  have hden : (0 : Rat) < (a + 1) * (b + 1) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : (0 : Rat) < rSharp b - rSharp a := by
    rw [hdiff, Rat.lt_div_iff hden]; grind
  grind

/-- A3667 box top `3619/1000` is below the ratio `157/43`
that `57/100` requires. -/
theorem box_top_below_needed : (3605 : Rat) / 1000 < 157 / 43 := by
  grind

/-- Prediction: every impedance ratio in the A3667 box,
under every nonnegative boundary load, gives coherent
bounce strictly below `57/100`. Scatter cannot reach it. -/
theorem a3667_rEff_lt_57 {z t : Rat} (hz1 : 1 ≤ z)
    (hz2 : z ≤ 3619 / 1000) (ht : 0 ≤ t) :
    rEff z t < 57 / 100 := by
  have hle := rEff_le_sharp hz1 ht
  have hlt : rSharp z < 57 / 100 := by
    have hmono := rSharp_mono (a := z) (b := 157 / 43)
      (by grind) (by grind [box_top_below_needed])
    rw [rSharp_157_43] at hmono
    exact hmono
  grind

/-- Contrapositive readout: a measured coherent bounce at
or above `57/100` forces impedance ratio above the box top
or failure of the declared model. Stated as: if the model
holds and `57/100 ≤ rEff z t` with `1 ≤ z`, `0 ≤ t`, then
`3619/1000 < z`. -/
theorem measured_57_forces_above_box {z t : Rat} (hz1 : 1 ≤ z)
    (ht : 0 ≤ t) (h : 57 / 100 ≤ rEff z t) :
    3619 / 1000 < z := by
  by_cases hcon : z ≤ 3619 / 1000
  · have := a3667_rEff_lt_57 hz1 hcon ht
    grind
  · grind

/-- Centre value stays well below target even sharp:
`z = 2722/1000` gives bounce below `47/100`. -/
theorem centre_sharp_lt_47 : rSharp (2722 / 1000) < 47 / 100 := by
  unfold rSharp; grind

/-- Width load `t = 1` at most halves the bounce. -/
theorem rEff_load_one {z : Rat} (hz : 1 ≤ z) :
    rEff z 1 ≤ rSharp z / 2 := by
  have hr : 0 ≤ rSharp z := rSharp_nonneg hz
  unfold rEff atten
  grind

end

end LeanPool.BounceInterface
