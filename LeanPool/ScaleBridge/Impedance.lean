/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.ScaleBridge.Dimensionless

/-!
# Scale bridge — impedance ratio, `k*w`, and boundary attenuation

Candidate only. Bounce is predicted, not measured. Claims only
what is proved below. Lean core only (`Rat`), no Mathlib.

Declared model: sharp-interface bounce `R(z) = (z - 1) / (z + 1)`
from impedance ratio `z`; dimensionless boundary load `t >= 0`
with attenuation `A(t) = 1 / (1 + t)`; effective coherent
bounce `R_eff = R(z) * A(t)`. The load is tied to boundary
width through `k*w`, written here as `c * w / lambda` with the
constant `c` (physically `2 * pi`) kept abstract, and the
declared width load is `(k*w) ^ 2`. That load law is declared,
not derived from wave dynamics; the gate record checks its
qualitative behaviour in a transfer-matrix model, and this
module proves the rational consequences exactly.

Scale content: `R` sees only the impedance ratio, never the
absolute impedances; `k*w` sees only width over carrier
wavelength, never the absolute width. Self-similar rescaling
— width and wavelength together — leaves `k*w`, the load, and
the bounce unchanged. Rescaling width at fixed carrier moves
`k*w` by the same factor and attenuates strictly more. Size
alone does not move `R`; `k*w` does, and the carrier scale is
exactly what the bridge still owes.

Signed bounce: `rSharp z = (z - 1) / (z + 1)` is signed,
not an absolute value or reflected energy. For `z > 0` it
is positive exactly when `z > 1`, negative exactly when
`z < 1`, and zero exactly when `z = 1`. In particular the
signed value `rSharp z = 3/100` holds exactly when
`z = 103/97`; three percent is a condition on the outside
medium matching the inside impedance to about six percent
and does not follow from carbon composition alone.

Cold-front declared inputs: the A3667 impedance box
`z` in `[2139/1000, 3605/1000]` and the RXCJ0352.9+1941 box
`z` in `[896/1000, 1227/1000]` are declared inputs. They are
not derived or proved in Lean from the cited papers; the
link from published density and temperature jumps to these
hard boxes is an input to this module, with differing
confidence levels in the sources and no posterior claimed.
The RXCJ upper endpoint is rounded outward: the published
upper ratio `1.42 * sqrt(2.20 / 2.95) = 1.226277...` exceeds
`1226/1000`, so `1226/1000` would truncate below it and
`1227/1000` is used instead. Coverage of that stated ratio
by the outward endpoint is proved below in
`rxcj_published_ratio_covered` (squared form, exact over
`Rat`); identifying the impedance ratio with that published
expression remains a declared input.
Citations: A3667, Vikhlinin, Markevitch and Murray, "A
Moving Cold Front in the Intergalactic Medium of A3667",
ApJ 551, 160 (2001), doi:10.1086/320078; RXCJ0352.9+1941,
Sonkamble et al., "Cool-core, X-ray cavities and cold front
revealed in RXCJ0352.9+1941 cluster by Chandra and GMRT
observations", arXiv:2404.19549 (2024). Conditional on the
declared boxes, every attenuated A3667 signed bounce is
positive and below `57/100`, while the RXCJ0352.9+1941
signed bounce lies in `(-7/100, 11/100)` and its sign is
not determined. No measured reflection is claimed.
-/

namespace LeanPool.ScaleBridge

public section

/-! ## Sharp bounce from impedance ratio -/

/-- Signed sharp-interface bounce from impedance ratio `z`:
positive for `z > 1`, negative for `0 < z < 1`. -/
@[expose] def rSharp (z : Rat) : Rat := (z - 1) / (z + 1)

/-- Impedance ratio read back from a bounce value. -/
@[expose] def zOfR (r : Rat) : Rat := (1 + r) / (1 - r)

/-- Bounce from an impedance pair, before forming the ratio. -/
@[expose] def bounceOfPair (zin zout : Rat) : Rat :=
  (zin - zout) / (zin + zout)

theorem rSharp_one : rSharp 1 = 0 := by
  unfold rSharp
  grind

/-- For positive impedance ratio the bounce lies strictly
between `-1` and `1`: reflected amplitude never reaches the
incident amplitude at finite positive ratio. -/
theorem rSharp_mem {z : Rat} (hz : 0 < z) :
    -1 < rSharp z ∧ rSharp z < 1 := by
  unfold rSharp
  constructor
  · rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
    grind
  · rw [Rat.div_lt_iff (by grind : (0 : Rat) < z + 1)]
    grind

/-- Sign of the bounce is sign of `z - 1`. -/
theorem rSharp_pos_iff {z : Rat} (hz : 0 < z) :
    0 < rSharp z ↔ 1 < z := by
  unfold rSharp
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
  constructor <;> intro h <;> grind

theorem rSharp_neg_iff {z : Rat} (hz : 0 < z) :
    rSharp z < 0 ↔ z < 1 := by
  unfold rSharp
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < z + 1)]
  constructor <;> intro h <;> grind

theorem rSharp_eq_zero_iff {z : Rat} (hz : 0 < z) :
    rSharp z = 0 ↔ z = 1 := by
  unfold rSharp
  constructor <;> intro h <;> grind

/-- The bounce is strictly monotone in the impedance ratio,
so interval bounds on `z` transport to interval bounds on
`R` through the endpoints. -/
theorem rSharp_strict_mono {a b : Rat} (ha : 0 < a) (hab : a < b) :
    rSharp a < rSharp b := by
  have hdiff : rSharp b - rSharp a
      = 2 * (b - a) / ((a + 1) * (b + 1)) := by
    unfold rSharp
    grind
  have hden : (0 : Rat) < (a + 1) * (b + 1) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : 0 < rSharp b - rSharp a := by
    rw [hdiff, Rat.lt_div_iff hden]
    grind
  grind

/-- Inversion: a bounce value determines the impedance ratio
exactly. -/
theorem zOfR_rSharp {z : Rat} (hz : 0 < z) :
    zOfR (rSharp z) = z := by
  unfold zOfR rSharp
  grind

/-- And every value in `(-1, 1)` is the bounce of a positive
ratio, namely its inverse image. Together with monotonicity
this makes `R` a complete readout of `z` — and of nothing
beyond the ratio. -/
theorem rSharp_zOfR {r : Rat} (h1 : -1 < r) (h2 : r < 1) :
    rSharp (zOfR r) = r ∧ 0 < zOfR r := by
  constructor
  · unfold rSharp zOfR
    grind
  · unfold zOfR
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 - r)]
    grind

/-- Swapping inside and outside negates the bounce:
`R(1/z) = -R(z)`. -/
theorem rSharp_inv {z : Rat} (hz : z ≠ 0) :
    rSharp (1 / z) = -rSharp z := by
  unfold rSharp
  grind

/-- Composition of ratios is the tanh-addition law on
bounces: `R(z₁ * z₂) = (R₁ + R₂) / (1 + R₁ * R₂)`. Stacked
interfaces compose through ratios only. -/
theorem rSharp_mul {z₁ z₂ : Rat} (h1 : z₁ ≠ -1) (h2 : z₂ ≠ -1)
    (h12 : z₁ * z₂ ≠ -1) :
    rSharp (z₁ * z₂)
      = (rSharp z₁ + rSharp z₂) / (1 + rSharp z₁ * rSharp z₂) := by
  unfold rSharp
  grind

/-! ## The bounce sees the ratio, not the impedances -/

/-- Bounce of a pair is bounce of its ratio. -/
theorem bounceOfPair_eq_rSharp {zin zout : Rat} (h : zout ≠ 0) :
    bounceOfPair zin zout = rSharp (zin / zout) := by
  unfold bounceOfPair rSharp
  grind

/-- Rescaling both impedances leaves the bounce unchanged:
absolute impedance is invisible to `R`, exactly as absolute
length is invisible to a ratio. -/
theorem bounceOfPair_scale_invariant {s zin zout : Rat}
    (hs : s ≠ 0) (h : zin + zout ≠ 0) :
    bounceOfPair (s * zin) (s * zout) = bounceOfPair zin zout := by
  unfold bounceOfPair
  have e1 : s * zin - s * zout = s * (zin - zout) := by grind
  have e2 : s * zin + s * zout = s * (zin + zout) := by grind
  rw [e1, e2, ratio_scale_invariant hs h]

/-- Explicit witnesses: impedance pairs `(2, 1)` and `(4, 2)`
have the same bounce and different absolute impedances. -/
theorem same_bounce_different_impedance :
    bounceOfPair 2 1 = bounceOfPair 4 2 ∧ (2 : Rat) ≠ 4 := by
  constructor
  · unfold bounceOfPair
    grind
  · grind

/-! ## The three-percent condition -/

/-- Three percent reflection holds exactly at `z = 103/97`,
for positive ratio. This is a condition on the outside
medium, not a consequence of inside composition. -/
theorem three_percent_iff {z : Rat} (hz : 0 < z) :
    rSharp z = 3 / 100 ↔ z = 103 / 97 := by
  constructor
  · intro h
    unfold rSharp at h
    grind
  · intro h
    rw [h]
    unfold rSharp
    grind

/-- The three-percent ratio is within seven percent of unity,
and its square — the corresponding product ratio — is below
`113 / 100`. -/
theorem three_percent_near_one :
    1 < (103 : Rat) / 97 ∧ (103 : Rat) / 97 < 107 / 100
      ∧ ((103 : Rat) / 97) ^ 2 < 113 / 100 := by
  refine ⟨by grind, by grind, by grind⟩

/-! ## Attenuation load -/

/-- Declared attenuation factor for boundary load `t`. -/
@[expose] def atten (t : Rat) : Rat := 1 / (1 + t)

/-- Effective coherent bounce under load. -/
@[expose] def rEff (z t : Rat) : Rat := rSharp z * atten t

/-- Diffuse reflected energy: sharp reflected energy minus
coherent reflected energy. -/
@[expose] def diffuse (z t : Rat) : Rat :=
  rSharp z * rSharp z - rEff z t * rEff z t

/-- Load read back from an attenuation factor. -/
@[expose] def loadOfAtten (a : Rat) : Rat := (1 - a) / a

theorem atten_zero : atten 0 = 1 := by
  unfold atten
  grind

theorem atten_pos {t : Rat} (ht : 0 ≤ t) : 0 < atten t := by
  unfold atten
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 + t)]
  grind

theorem atten_le_one {t : Rat} (ht : 0 ≤ t) : atten t ≤ 1 := by
  by_cases h : t = 0
  · rw [h, atten_zero]
    grind
  · have hlt : atten t < 1 := by
      unfold atten
      rw [Rat.div_lt_iff (by grind : (0 : Rat) < 1 + t)]
      grind
    grind

/-- More load, strictly less attenuation factor. -/
theorem atten_strict_anti {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    atten b < atten a := by
  have hdiff : atten a - atten b
      = (b - a) / ((1 + a) * (1 + b)) := by
    unfold atten
    grind
  have hden : (0 : Rat) < (1 + a) * (1 + b) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : 0 < atten a - atten b := by
    rw [hdiff, Rat.lt_div_iff hden]
    grind
  grind

/-- Attenuation is injective on nonnegative loads, and the
load is recoverable from the factor. -/
theorem loadOfAtten_atten {t : Rat} (ht : 0 ≤ t) :
    loadOfAtten (atten t) = t := by
  unfold loadOfAtten atten
  grind

theorem atten_injective {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : atten a = atten b) : a = b := by
  have h1 := loadOfAtten_atten ha
  have h2 := loadOfAtten_atten hb
  rw [h] at h1
  grind

/-- Unit load halves the bounce; load at most one keeps at
least half. -/
theorem atten_one : atten 1 = 1 / 2 := by
  unfold atten
  grind

theorem atten_ge_half {t : Rat} (ht : 0 ≤ t) (h1 : t ≤ 1) :
    1 / 2 ≤ atten t := by
  by_cases h : t = 1
  · rw [h, atten_one]
    grind
  · have hlt := atten_strict_anti ht (by grind : t < 1)
    rw [atten_one] at hlt
    grind

theorem rEff_zero_load (z : Rat) : rEff z 0 = rSharp z := by
  unfold rEff
  rw [atten_zero]
  grind

/-- Attenuation never raises a nonnegative sharp bounce, and
positive load strictly lowers a positive one. Scatter and
width pull the coherent bounce down, never up. -/
theorem rEff_le_sharp {z t : Rat} (hz : 1 ≤ z) (ht : 0 ≤ t) :
    rEff z t ≤ rSharp z := by
  have hr : 0 ≤ rSharp z := by
    by_cases h : z = 1
    · rw [h, rSharp_one]
      grind
    · have := (rSharp_pos_iff (by grind : (0 : Rat) < z)).mpr (by grind)
      grind
  unfold rEff
  have h := Rat.mul_le_mul_of_nonneg_left (atten_le_one ht) hr
  grind

theorem rEff_lt_sharp {z t : Rat} (hz : 1 < z) (ht : 0 < t) :
    rEff z t < rSharp z := by
  have hr : 0 < rSharp z :=
    (rSharp_pos_iff (by grind : (0 : Rat) < z)).mpr hz
  unfold rEff
  have hlt : atten t < 1 := by
    have h := atten_strict_anti (by grind : (0 : Rat) ≤ 0) ht
    rw [atten_zero] at h
    exact h
  have h := Rat.mul_lt_mul_of_pos_left hlt hr
  grind

/-- Sign is preserved under load: attenuation cannot flip
the bounce. -/
theorem rEff_pos {z t : Rat} (hz : 1 < z) (ht : 0 ≤ t) :
    0 < rEff z t := by
  have hr : 0 < rSharp z :=
    (rSharp_pos_iff (by grind : (0 : Rat) < z)).mpr hz
  unfold rEff
  exact Rat.mul_pos hr (atten_pos ht)

/-- Coherent plus diffuse reflected energy is the sharp
reflected energy, and diffuse is nonnegative: load moves
energy from coherent to diffuse, it does not create it. -/
theorem coherent_add_diffuse (z t : Rat) :
    rEff z t * rEff z t + diffuse z t = rSharp z * rSharp z := by
  unfold diffuse
  grind

theorem diffuse_nonneg {z t : Rat} (hz : 1 ≤ z) (ht : 0 ≤ t) :
    0 ≤ diffuse z t := by
  have h1 := rEff_le_sharp hz ht
  have h2 : 0 ≤ rEff z t := by
    by_cases h : z = 1
    · rw [h]
      unfold rEff
      rw [rSharp_one]
      grind
    · have := rEff_pos (by grind : (1 : Rat) < z) ht
      grind
  have hr : 0 ≤ rSharp z := by grind
  have h3 : rEff z t * rEff z t ≤ rSharp z * rEff z t :=
    Rat.mul_le_mul_of_nonneg_right h1 h2
  have h4 : rSharp z * rEff z t ≤ rSharp z * rSharp z :=
    Rat.mul_le_mul_of_nonneg_left h1 hr
  unfold diffuse
  grind

/-- Load readout from bounces: if the effective bounce is
the sharp bounce attenuated by load `t`, then
`rSharp / rEff - 1` recovers `t` exactly, provided the
effective bounce is nonzero. This is the per-front observable
the three-front solve consumes. -/
theorem load_readout {z t : Rat} (ht : 0 ≤ t)
    (h : rEff z t ≠ 0) :
    rSharp z / rEff z t - 1 = t := by
  unfold rEff atten at h ⊢
  grind

/-! ## `k*w`: width over carrier wavelength -/

/-- Dimensionless width `c * w / lambda`, with `c` abstract
(physically `2 * pi`). Only the ratio `w / lambda` enters. -/
@[expose] def kwOf (c w lam : Rat) : Rat := c * w / lam

/-- Declared width load `(k*w) ^ 2`. -/
@[expose] def loadOfKw (kw : Rat) : Rat := kw ^ 2

/-- Attenuation as a function of dimensionless width. -/
@[expose] def attenKw (kw : Rat) : Rat := atten (loadOfKw kw)

/-- Self-similar rescaling — width and carrier wavelength by
the same factor — leaves `k*w` unchanged. A smaller planet
with a proportionally smaller carrier has the same boundary
regime; size alone moves nothing. -/
theorem kw_self_similar {c s w lam : Rat}
    (hs : s ≠ 0) (hlam : lam ≠ 0) :
    kwOf c (s * w) (s * lam) = kwOf c w lam := by
  unfold kwOf
  have e1 : c * (s * w) = s * (c * w) := by grind
  rw [e1, ratio_scale_invariant hs hlam]

/-- Hence self-similar rescaling leaves load, attenuation,
and effective bounce unchanged, for any load law of `k*w`
whatsoever — stated here for the declared law. -/
theorem attenKw_self_similar {c s w lam : Rat}
    (hs : s ≠ 0) (hlam : lam ≠ 0) :
    attenKw (kwOf c (s * w) (s * lam)) = attenKw (kwOf c w lam) := by
  rw [kw_self_similar hs hlam]

/-- At fixed carrier, rescaling width rescales `k*w` by the
same factor: this is the direction that does move the
bounce, and it is exactly the missing carrier scale. -/
theorem kw_fixed_carrier_scaling (c s w lam : Rat) :
    kwOf c (s * w) lam = s * kwOf c w lam := by
  unfold kwOf
  grind

/-- At fixed width, rescaling the carrier divides `k*w`. -/
theorem kw_fixed_width_scaling {c s w lam : Rat}
    (hs : s ≠ 0) (hlam : lam ≠ 0) :
    kwOf c w (s * lam) = (1 / s) * kwOf c w lam := by
  unfold kwOf
  grind

/-- `k*w` determines the ratio `w / lambda` and nothing
more: equal `k*w` at nonzero `c` is equal ratio. -/
theorem kw_determines_ratio {c w₁ lam₁ w₂ lam₂ : Rat}
    (hc : c ≠ 0) (_h1 : lam₁ ≠ 0) (_h2 : lam₂ ≠ 0)
    (h : kwOf c w₁ lam₁ = kwOf c w₂ lam₂) :
    w₁ / lam₁ = w₂ / lam₂ := by
  unfold kwOf at h
  grind

/-- Witnesses: `(w, lambda) = (1, 1)` and `(2, 2)` have the
same `k*w` at every `c` and different absolute widths.
Absolute width is not recoverable from `k*w`. -/
theorem same_kw_different_width (c : Rat) :
    kwOf c 1 1 = kwOf c 2 2 ∧ (1 : Rat) ≠ 2 := by
  constructor
  · unfold kwOf
    grind
  · grind

/-- Attenuation in `k*w`: even, one at zero width, one half
at unit dimensionless width, and strictly decreasing in
`k*w` on nonnegative widths. -/
theorem attenKw_zero : attenKw 0 = 1 := by
  unfold attenKw loadOfKw
  rw [show (0 : Rat) ^ 2 = 0 by grind, atten_zero]

theorem attenKw_one : attenKw 1 = 1 / 2 := by
  unfold attenKw loadOfKw
  rw [show (1 : Rat) ^ 2 = 1 by grind, atten_one]

theorem attenKw_even (kw : Rat) : attenKw (-kw) = attenKw kw := by
  unfold attenKw loadOfKw
  have e : (-kw) ^ 2 = kw ^ 2 := by grind
  rw [e]

theorem attenKw_strict_anti {a b : Rat} (ha : 0 ≤ a) (hab : a < b) :
    attenKw b < attenKw a := by
  unfold attenKw loadOfKw
  apply atten_strict_anti
  · have h := sq_nonneg a
    grind
  · have hfact : b ^ 2 - a ^ 2 = (b - a) * (b + a) := by grind
    have hpos : 0 < b ^ 2 - a ^ 2 := by
      rw [hfact]
      exact Rat.mul_pos (by grind) (by grind)
    grind

/-- Scaling `k*w` by `s` replaces the load by `s ^ 2` times
the load. At fixed carrier, doubling width quadruples load;
growing width (`s > 1`) strictly attenuates more, shrinking
it (`0 < s < 1`) strictly less, whenever `k*w` is nonzero. -/
theorem attenKw_scaling (s kw : Rat) :
    attenKw (s * kw) = atten (s ^ 2 * loadOfKw kw) := by
  unfold attenKw loadOfKw
  rw [mul_pow_rat]

theorem attenKw_grow {s kw : Rat} (hs : 1 < s) (hkw : kw ≠ 0) :
    attenKw (s * kw) < attenKw kw := by
  by_cases hpos : 0 < kw
  · exact attenKw_strict_anti (by grind) (by
      have := Rat.mul_lt_mul_of_pos_right hs hpos
      grind)
  · have hneg : kw < 0 := by grind
    have e1 : attenKw (s * kw) = attenKw (-(s * kw)) := by
      rw [attenKw_even]
    have e2 : attenKw kw = attenKw (-kw) := by
      rw [attenKw_even]
    rw [e1, e2]
    apply attenKw_strict_anti (by grind)
    have h1 : -(s * kw) = s * (-kw) := by grind
    rw [h1]
    have := Rat.mul_lt_mul_of_pos_right hs (by grind : (0 : Rat) < -kw)
    grind

theorem attenKw_shrink {s kw : Rat} (hs0 : 0 < s) (hs1 : s < 1)
    (hkw : 0 < kw) :
    attenKw kw < attenKw (s * kw) := by
  apply attenKw_strict_anti (by
    exact Rat.mul_nonneg (by grind) (by grind))
  have := Rat.mul_lt_mul_of_pos_right hs1 hkw
  grind

/-! ## Cold-front boxes (declared inputs, conditional claims) -/

/-- A3667 sharp bounce over its declared box stays in
`(36/100, 57/100)`: endpoints transport by monotonicity. -/
theorem a3667_sharp_band {z : Rat}
    (h1 : 2139 / 1000 ≤ z) (h2 : z ≤ 3605 / 1000) :
    36 / 100 < rSharp z ∧ rSharp z < 57 / 100 := by
  constructor
  · by_cases h : z = 2139 / 1000
    · rw [h]
      unfold rSharp
      grind
    · have hmono := rSharp_strict_mono
        (a := 2139 / 1000) (b := z) (by grind) (by grind)
      have hend : (36 : Rat) / 100 < rSharp (2139 / 1000) := by
        unfold rSharp
        grind
      grind
  · by_cases h : z = 3605 / 1000
    · rw [h]
      unfold rSharp
      grind
    · have hmono := rSharp_strict_mono
        (a := z) (b := 3605 / 1000) (by grind) (by grind)
      have hend : rSharp (3605 / 1000) < (57 : Rat) / 100 := by
        unfold rSharp
        grind
      grind

/-- Every attenuated A3667 signed bounce, conditional on the
declared impedance box cited in the module header (Vikhlinin,
Markevitch and Murray 2001), at every nonnegative load,
is positive and below `57 / 100`. Boundary width and scatter
cannot raise it to `57 / 100`; a measured coherent bounce at
or above `57 / 100` falsifies the declared box or the
impedance law, with no refit available through load. -/
theorem a3667_attenuated_below_57 {z t : Rat}
    (h1 : 2139 / 1000 ≤ z) (h2 : z ≤ 3605 / 1000) (ht : 0 ≤ t) :
    0 < rEff z t ∧ rEff z t < 57 / 100 := by
  have hband := a3667_sharp_band h1 h2
  refine ⟨rEff_pos (by grind) ht, ?_⟩
  have hle := rEff_le_sharp (z := z) (by grind) ht
  grind

theorem measured_57_forces_above_box {z t : Rat}
    (hz : 1 ≤ z) (ht : 0 ≤ t) (h : 57 / 100 ≤ rEff z t) :
    3605 / 1000 < z := by
  by_cases hcon : z ≤ 3605 / 1000
  · exfalso
    have hle := rEff_le_sharp hz ht
    have hsharp : rSharp z < 57 / 100 := by
      by_cases heq : z = 3605 / 1000
      · rw [heq]
        unfold rSharp
        grind
      · have hmono := rSharp_strict_mono
          (a := z) (b := 3605 / 1000) (by grind) (by grind)
        have hend : rSharp (3605 / 1000) < (57 : Rat) / 100 := by
          unfold rSharp
          grind
        grind
    grind
  · grind

/-- Outward coverage of the published RXCJ0352.9+1941 upper
ratio: any nonnegative `z` whose square is
`(142/100)^2 * ((220/100) / (295/100))` — that is,
`z = 1.42 * sqrt(2.20 / 2.95) = 1.226277...` — lies strictly
above `1226/1000` and strictly below `1227/1000`. So the
declared box upper endpoint `1227/1000` covers the published
ratio, while `1226/1000` would truncate below it. Stated in
squared form so the proof is exact over `Rat`; identifying
the impedance ratio with the published expression is the
declared input, not proved here. -/
theorem rxcj_published_ratio_covered {z : Rat} (hz : 0 ≤ z)
    (h : z ^ 2 = (142 / 100) ^ 2 * ((220 / 100) / (295 / 100))) :
    1226 / 1000 < z ∧ z < 1227 / 1000 := by
  have hpow : z ^ 2 = z * z := by grind
  have hnum : (142 / 100 : Rat) ^ 2 * ((220 / 100) / (295 / 100))
      = 55451 / 36875 := by grind
  have hzz : z * z = 55451 / 36875 := by grind
  constructor
  · by_cases hle : z ≤ 1226 / 1000
    · have hprod := Rat.mul_nonneg
        (show (0 : Rat) ≤ 1226 / 1000 - z by grind)
        (show (0 : Rat) ≤ 1226 / 1000 + z by grind)
      grind
    · grind
  · by_cases hle : 1227 / 1000 ≤ z
    · have hprod := Rat.mul_nonneg
        (show (0 : Rat) ≤ z - 1227 / 1000 by grind)
        (show (0 : Rat) ≤ z + 1227 / 1000 by grind)
      grind
    · grind

/-- RXCJ0352.9+1941 over its declared box, cited in the module
header (Sonkamble et al. 2024): signed bounce in
`(-7/100, 11/100)`, reflected energy below `121/10000`, and
sign not determined — the box endpoints themselves are
opposite-sign witnesses. An energy measurement decides
something here; a sign measurement is not predicted. -/
theorem rxcj_band {z : Rat}
    (h1 : 896 / 1000 ≤ z) (h2 : z ≤ 1227 / 1000) :
    -7 / 100 < rSharp z ∧ rSharp z < 11 / 100
      ∧ rSharp z * rSharp z < 121 / 10000 := by
  have hlo : -7 / 100 < rSharp z := by
    by_cases h : z = 896 / 1000
    · rw [h]
      unfold rSharp
      grind
    · have hmono := rSharp_strict_mono
        (a := 896 / 1000) (b := z) (by grind) (by grind)
      have hend : (-7 : Rat) / 100 < rSharp (896 / 1000) := by
        unfold rSharp
        grind
      grind
  have hhi : rSharp z < 11 / 100 := by
    by_cases h : z = 1227 / 1000
    · rw [h]
      unfold rSharp
      grind
    · have hmono := rSharp_strict_mono
        (a := z) (b := 1227 / 1000) (by grind) (by grind)
      have hend : rSharp (1227 / 1000) < (11 : Rat) / 100 := by
        unfold rSharp
        grind
      grind
  refine ⟨hlo, hhi, ?_⟩
  have hprod : 0 < (11 / 100 - rSharp z) * (11 / 100 + rSharp z) :=
    Rat.mul_pos (by grind) (by grind)
  grind

theorem rxcj_sign_undetermined :
    rSharp (896 / 1000) < 0 ∧ 0 < rSharp (1227 / 1000) := by
  constructor <;> unfold rSharp <;> grind

/-- Attenuating an A3667-band sharp bounce down to three
percent requires load between `11` and `18`: a large load,
stated exactly. Carbon composition does not supply it; the
outside medium or a large `k*w` must. -/
theorem load_to_three_percent {r t : Rat}
    (hr1 : 36 / 100 ≤ r) (hr2 : r ≤ 57 / 100) (_ht : 0 ≤ t)
    (h : r / (1 + t) = 3 / 100) :
    11 ≤ t ∧ t ≤ 18 := by
  have heq : r = 3 / 100 * (1 + t) := by grind
  constructor <;> grind

end

end LeanPool.ScaleBridge
