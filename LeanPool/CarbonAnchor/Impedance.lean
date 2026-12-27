/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.CarbonAnchor.Anchor

/-!
# Carbon anchor: impedance ratio, attenuation, and `k * w`

Candidate model only. Claims only what is proved here.

Reflection at a sharp boundary sees only the impedance ratio
`z` of outside to inside, through `rSharp z = (z - 1) / (z + 1)`.
The carbon anchor can declare the inside; it cannot declare the
outside medium, and this module proves exactly what that costs:
reflection of three percent holds exactly at `z = 103 / 97`,
an outside impedance matching the inside to about six percent.
That is a conditional, falsifiable statement about the unknown
outside medium, not a consequence of carbon composition, and
the three-percent figure itself was a gut estimate, not a
derivation; nothing here locks or derives it. A declared
carbon-solid-against-air proxy sits near ninety-five percent
reflection, nowhere near three percent, and attenuating a
declared cold-front bounce box down to three percent needs a
large load. Attenuation depends on the dimensionless width
`k * w`, not on planet size: self-similar rescaling leaves it
unchanged, shrinking at fixed carrier wavelength sharpens the
boundary, and the wavelength itself (the missing scale) is not
fixed by the anchor.

The C19 lattice context for the wider programme is Greg D.
Partin's work, with full credit to Greg D. Partin. No C19
result is used or restated here, and no impedance here is
derived from a C19 action.
-/

namespace LeanPool.CarbonAnchor

public section

/-- Sharp-boundary reflection at impedance ratio `z` (outside
over inside). Only the ratio enters; absolute impedance is
invisible to reflection. -/
@[expose] def rSharp (z : Rat) : Rat := (z - 1) / (z + 1)

/-- Inverse readout: impedance ratio from reflection. -/
@[expose] def zOfR (r : Rat) : Rat := (1 + r) / (1 - r)

/-- Reflected energy fraction proxy `r ^ 2`. -/
@[expose] def energyOf (r : Rat) : Rat := r * r

/-- Attenuated reflection at declared load `t ≥ 0`:
`r / (1 + t)`. Declared model law, not derived wave dynamics. -/
@[expose] def attenuated (r t : Rat) : Rat := r / (1 + t)

/-- Load needed to attenuate `r` to target reflection. -/
@[expose] def loadFor (r target : Rat) : Rat := r / target - 1

/-- Dimensionless boundary width `c * w / lam` with abstract
constant `c` (for `k * w`, `c = 2 * pi`), boundary width `w`,
carrier wavelength `lam`. The wavelength is the missing scale:
the anchor does not supply it. -/
@[expose] def kwOf (c w lam : Rat) : Rat := c * w / lam

/-- Width load `(k * w) ^ 2`. Declared model law. -/
@[expose] def loadKw (u : Rat) : Rat := u * u

/-- Attenuated reflection at dimensionless width `u`. -/
@[expose] def attenuatedKw (r u : Rat) : Rat :=
  attenuated r (loadKw u)

/-! ## Sharp reflection: range, sign, monotonicity -/

theorem rSharp_one : rSharp 1 = 0 := by
  unfold rSharp; grind

theorem rSharp_mem {z : Rat} (hz : 0 < z) :
    -1 < rSharp z ∧ rSharp z < 1 := by
  unfold rSharp
  constructor
  · rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
    grind
  · rw [Rat.div_lt_iff (by grind : (0 : Rat) < z + 1)]
    grind

theorem absRat_rSharp_lt_one {z : Rat} (hz : 0 < z) :
    absRat (rSharp z) < 1 := by
  rw [absRat_lt_iff]
  have h := rSharp_mem hz
  constructor <;> grind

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

theorem rSharp_sub (a b : Rat) (ha : a + 1 ≠ 0) (hb : b + 1 ≠ 0) :
    rSharp b - rSharp a = 2 * (b - a) / ((a + 1) * (b + 1)) := by
  unfold rSharp
  grind

theorem rSharp_strictMono {a b : Rat}
    (ha : 0 < a) (h : a < b) :
    rSharp a < rSharp b := by
  have hdiff := rSharp_sub a b (by grind) (by grind)
  have hpos : 0 < 2 * (b - a) / ((a + 1) * (b + 1)) :=
    div_pos_of (by grind)
      (Rat.mul_pos (by grind) (by grind))
  grind

theorem rSharp_mono {a b : Rat} (ha : 0 < a) (h : a ≤ b) :
    rSharp a ≤ rSharp b := by
  by_cases heq : a = b
  · subst heq
    grind
  · have hlt : rSharp a < rSharp b :=
      rSharp_strictMono ha (by grind)
    grind

theorem rSharp_injective {a b : Rat}
    (ha : 0 < a) (hb : 0 < b) (h : rSharp a = rSharp b) :
    a = b := by
  by_cases heq : a = b
  · exact heq
  · exfalso
    by_cases hlt : a < b
    · have hlt2 := rSharp_strictMono ha hlt
      grind
    · have hlt2 := rSharp_strictMono (a := b) (b := a) hb (by grind)
      grind

/-- Finite-difference sensitivity: reflection moves at most
twice the ratio move over the squared denominator floor. Near
`z = 1` the sensitivity is near one half, so a six-percent
impedance mismatch is a three-percent reflection; that
arithmetic is the whole content of the three-percent
condition. -/
theorem rSharp_sensitivity {z h d : Rat}
    (hz : 0 < z) (hd : 0 < d) (hdz : d ≤ z + 1)
    (hdh : d ≤ z + h + 1) :
    absRat (rSharp (z + h) - rSharp z)
      ≤ 2 * absRat h / (d * d) := by
  have hdiff : rSharp (z + h) - rSharp z
      = 2 * h / ((z + 1) * (z + h + 1)) := by
    have hsub := rSharp_sub z (z + h) (by grind) (by grind)
    grind
  have hne : (z + 1) * (z + h + 1) ≠ 0 := by
    have h1 : z + 1 ≠ 0 := by grind
    have h2 : z + h + 1 ≠ 0 := by grind
    grind
  rw [hdiff, absRat_div hne]
  have hnum : absRat (2 * h) = 2 * absRat h := by
    rw [absRat_mul]
    have : absRat (2 : Rat) = 2 := absRat_of_nonneg (by grind)
    rw [this]
  rw [hnum, absRat_mul]
  have h1 : absRat (z + 1) = z + 1 :=
    absRat_of_nonneg (by grind)
  have h2 : absRat (z + h + 1) = z + h + 1 :=
    absRat_of_nonneg (by grind)
  rw [h1, h2]
  apply div_le_div_of_cross
    (Rat.mul_pos (by grind) (by grind)) (Rat.mul_pos hd hd)
  have hdd : d * d ≤ (z + 1) * (z + h + 1) := by
    have h3 := Rat.mul_le_mul_of_nonneg_right hdz
      (by grind : (0 : Rat) ≤ d)
    have h4 := Rat.mul_le_mul_of_nonneg_left hdh
      (by grind : (0 : Rat) ≤ z + 1)
    grind
  have h5 := Rat.mul_le_mul_of_nonneg_left hdd
    (absRat_nonneg (2 * h) |> fun _ => by
      have : 0 ≤ 2 * absRat h := by
        have := absRat_nonneg h; grind
      exact this)
  grind

/-! ## Inversion and thresholds -/

theorem zOfR_rSharp {z : Rat} (hz : 0 < z) :
    zOfR (rSharp z) = z := by
  unfold zOfR rSharp
  grind

theorem rSharp_zOfR {r : Rat} (hr : r ≠ 1) :
    rSharp (zOfR r) = r := by
  unfold zOfR rSharp
  grind

theorem rSharp_eq_iff {z r : Rat} (hz : 0 < z) (hr : r < 1) :
    rSharp z = r ↔ z = zOfR r := by
  constructor
  · intro h
    have h2 := zOfR_rSharp hz
    rw [h] at h2
    grind
  · intro h
    rw [h]
    exact rSharp_zOfR (by grind)

theorem rSharp_le_iff {z r : Rat}
    (hz : 0 < z) (hr : r < 1) :
    rSharp z ≤ r ↔ z ≤ zOfR r := by
  constructor
  · intro h
    have hcross : (z - 1) * 1 ≤ r * (z + 1) :=
      cross_le_of_div_le (show (0 : Rat) < z + 1 by grind)
        (show (0 : Rat) < 1 by grind)
        (by
          have h2 : rSharp z ≤ r / 1 := by grind
          exact h2)
    unfold zOfR
    have hgoal : z / 1 ≤ (1 + r) / (1 - r) :=
      div_le_div_of_cross (show (0 : Rat) < 1 by grind)
        (show (0 : Rat) < 1 - r by grind) (by grind)
    grind
  · intro h
    have hcross : z * (1 - r) ≤ (1 + r) * 1 :=
      cross_le_of_div_le (show (0 : Rat) < 1 by grind)
        (show (0 : Rat) < 1 - r by grind)
        (by
          have h2 : z / 1 ≤ zOfR r := by grind
          unfold zOfR at h2
          exact h2)
    unfold rSharp
    have hgoal : (z - 1) / (z + 1) ≤ r / 1 :=
      div_le_div_of_cross (show (0 : Rat) < z + 1 by grind)
        (show (0 : Rat) < 1 by grind) (by grind)
    grind

theorem rSharp_lt_iff {z r : Rat}
    (hz : 0 < z) (hr : r < 1) :
    rSharp z < r ↔ z < zOfR r := by
  constructor
  · intro h
    have hle : z ≤ zOfR r :=
      (rSharp_le_iff hz hr).mp (by grind)
    by_cases heq : z = zOfR r
    · exfalso
      rw [heq, rSharp_zOfR (by grind)] at h
      grind
    · grind
  · intro h
    have hzpos : 0 < zOfR r := by grind
    have hlt := rSharp_strictMono hz h
    rw [rSharp_zOfR (by grind)] at hlt
    exact hlt

/-- Interval transport: ratio in an interval puts reflection in
the endpoint interval, by monotonicity. No distribution inside
the interval is claimed. -/
theorem rSharp_interval {lo hi z : Rat}
    (hlo : 0 < lo) (h : InInterval lo hi z) :
    InInterval (rSharp lo) (rSharp hi) (rSharp z) := by
  unfold InInterval at h ⊢
  exact ⟨rSharp_mono hlo h.1,
    rSharp_mono (by grind) h.2⟩

/-! ## The three-percent condition -/

theorem rSharp_103_97 : rSharp (103 / 97) = 3 / 100 := by
  unfold rSharp; grind

theorem zOfR_three_percent : zOfR (3 / 100) = 103 / 97 := by
  unfold zOfR; grind

/-- Headline main: three-percent reflection holds exactly at
impedance ratio `103 / 97`. The outside medium must match the
inside to about six percent. Conditional on the outside
medium, which the anchor does not declare; three percent is
not derived from carbon. -/
theorem three_percent_iff {z : Rat} (hz : 0 < z) :
    rSharp z = 3 / 100 ↔ z = 103 / 97 := by
  constructor
  · intro h
    have h2 := zOfR_rSharp hz
    rw [h, zOfR_three_percent] at h2
    grind
  · intro h
    rw [h]
    exact rSharp_103_97

theorem three_percent_ratio_near_one :
    (1 : Rat) < 103 / 97 ∧ (103 / 97 : Rat) < 107 / 100
      ∧ (103 / 97 : Rat) ^ 2 < 113 / 100
      ∧ 112 / 100 < (103 / 97 : Rat) ^ 2 := by
  refine ⟨by grind, by grind, by grind, by grind⟩

theorem three_percent_le_iff {z : Rat} (hz : 0 < z) :
    rSharp z ≤ 3 / 100 ↔ z ≤ 103 / 97 := by
  have h := rSharp_le_iff hz (show (3 : Rat) / 100 < 1 by grind)
  rw [zOfR_three_percent] at h
  exact h

theorem three_percent_band {z : Rat} (hz : 0 < z) :
    (2 / 100 ≤ rSharp z ∧ rSharp z ≤ 4 / 100)
      ↔ (51 / 49 ≤ z ∧ z ≤ 13 / 12) := by
  constructor
  · intro h
    constructor
    · by_cases hle : 51 / 49 ≤ z
      · exact hle
      · exfalso
        have hlt : rSharp z < rSharp (51 / 49) :=
          rSharp_strictMono hz (by grind)
        have hval : rSharp (51 / 49) = 2 / 100 := by
          unfold rSharp; grind
        grind
    · have hle := (rSharp_le_iff hz
        (show (4 : Rat) / 100 < 1 by grind)).mp h.2
      have hval : zOfR (4 / 100) = 13 / 12 := by
        unfold zOfR; grind
      rw [hval] at hle
      exact hle
  · intro h
    constructor
    · have hmono := rSharp_mono (by grind : (0 : Rat) < 51 / 49) h.1
      have hval : rSharp (51 / 49) = 2 / 100 := by
        unfold rSharp; grind
      grind
    · have hmono := rSharp_mono hz h.2
      have hval : rSharp (13 / 12) = 4 / 100 := by
        unfold rSharp; grind
      grind

theorem energy_three_percent :
    energyOf (3 / 100) = 9 / 10000
      ∧ energyOf (3 / 100) < 1 / 1000 := by
  unfold energyOf
  constructor <;> grind

/-! ## Declared proxy: carbon solid against air -/

/-- Declared proxy ratio interval: carbon solid against air
sits at impedance ratio between 43 and 44 in the gate proxy
(square root of the density ratio, recorded as an interval so
no irrational is evaluated). Reflection is then between
`21 / 22` and `43 / 45`, above ninety-five percent and nowhere
near three percent. The proxy is declared, not derived, and
the real outside medium is unknown. -/
theorem proxy_carbon_air_reflection {z : Rat}
    (hlo : 43 < z) (hhi : z < 44) :
    21 / 22 < rSharp z ∧ rSharp z < 43 / 45
      ∧ 95 / 100 < rSharp z
      ∧ 3 / 100 < rSharp z := by
  have hz : 0 < z := by grind
  have h1 : rSharp 43 < rSharp z :=
    rSharp_strictMono (by grind) hlo
  have h2 : rSharp z < rSharp 44 :=
    rSharp_strictMono hz hhi
  have hv1 : rSharp 43 = 21 / 22 := by unfold rSharp; grind
  have hv2 : rSharp 44 = 43 / 45 := by unfold rSharp; grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- Headline main: the declared carbon-against-air proxy
reflects above ninety-five percent, so three percent cannot
come from carbon against a thin outside; it needs the outside
impedance near the inside. Outside medium unknown. -/
theorem proxy_far_above_three_percent {z : Rat}
    (hlo : 43 < z) (hhi : z < 44) :
    95 / 100 < rSharp z
      ∧ rSharp z - 3 / 100 > 92 / 100
      ∧ z ≠ 103 / 97 := by
  have h := proxy_carbon_air_reflection hlo hhi
  refine ⟨h.2.2.1, by grind, by grind⟩

/-! ## Attenuation load -/

theorem attenuated_zero_load (r : Rat) :
    attenuated r 0 = r := by
  unfold attenuated; grind

theorem attenuated_mono_load {r t t' : Rat}
    (hr : 0 ≤ r) (ht : 0 ≤ t) (h : t ≤ t') :
    attenuated r t' ≤ attenuated r t := by
  unfold attenuated
  exact div_le_div_of_cross (by grind) (by grind) (by
    have h1 := Rat.mul_le_mul_of_nonneg_left h hr
    grind)

theorem attenuated_strictMono_load {r t t' : Rat}
    (hr : 0 < r) (ht : 0 ≤ t) (h : t < t') :
    attenuated r t' < attenuated r t := by
  unfold attenuated
  exact div_lt_div_of_cross_lt (by grind) (by grind) (by
    have h1 := Rat.mul_lt_mul_of_pos_left h hr
    grind)

theorem attenuated_mono_r {r r' t : Rat}
    (ht : 0 ≤ t) (h : r ≤ r') :
    attenuated r t ≤ attenuated r' t := by
  unfold attenuated
  exact div_le_div_of_cross (by grind) (by grind) (by
    have h1 := Rat.mul_le_mul_of_nonneg_right h
      (by grind : (0 : Rat) ≤ 1 + t)
    grind)

theorem attenuated_le_sharp {r t : Rat}
    (hr : 0 ≤ r) (ht : 0 ≤ t) :
    attenuated r t ≤ r := by
  have h := attenuated_mono_load hr (by grind : (0 : Rat) ≤ 0) ht
  rwa [attenuated_zero_load] at h

theorem attenuated_pos {r t : Rat}
    (hr : 0 < r) (ht : 0 ≤ t) :
    0 < attenuated r t := by
  unfold attenuated
  exact div_pos_of hr (by grind)

theorem attenuated_eq_iff_load {r target t : Rat}
    (htarget : target ≠ 0) (ht : t ≠ -1) :
    attenuated r t = target ↔ t = loadFor r target := by
  unfold attenuated loadFor
  constructor <;> intro h <;> grind

theorem attenuated_le_target_iff {r target t : Rat}
    (htarget : 0 < target) (ht : 0 ≤ t) :
    attenuated r t ≤ target ↔ loadFor r target ≤ t := by
  unfold attenuated loadFor
  constructor
  · intro h
    have hcross : r * 1 ≤ target * (1 + t) :=
      cross_le_of_div_le (show (0 : Rat) < 1 + t by grind)
        (show (0 : Rat) < 1 by grind)
        (by grind : r / (1 + t) ≤ target / 1)
    have hgoal : r / target ≤ (1 + t) / 1 :=
      div_le_div_of_cross htarget (show (0 : Rat) < 1 by grind)
        (by grind)
    grind
  · intro h
    have hcross : r * 1 ≤ (1 + t) * target :=
      cross_le_of_div_le htarget (show (0 : Rat) < 1 by grind)
        (by grind : r / target ≤ (1 + t) / 1)
    have hgoal : r / (1 + t) ≤ target / 1 :=
      div_le_div_of_cross (show (0 : Rat) < 1 + t by grind)
        (show (0 : Rat) < 1 by grind) (by grind)
    grind

/-- Declared cold-front bounce box `[36 / 100, 57 / 100]`
attenuated to three percent needs load between 11 and 18,
centre `433 / 30` at the declared centre `463 / 1000`. The box
is a declared input; the load is large, and no width or scale
value is derived from it. -/
theorem load_to_three_percent_box {r t : Rat}
    (hr1 : 36 / 100 ≤ r) (hr2 : r ≤ 57 / 100)
    (ht : 0 ≤ t) (h : attenuated r t = 3 / 100) :
    11 ≤ t ∧ t ≤ 18 ∧ t = loadFor r (3 / 100) := by
  have hload : t = loadFor r (3 / 100) :=
    (attenuated_eq_iff_load (by grind) (by grind)).mp h
  refine ⟨?_, ?_, hload⟩
  · unfold loadFor at hload
    grind
  · unfold loadFor at hload
    grind

theorem load_centre_value :
    loadFor (463 / 1000) (3 / 100) = 433 / 30
      ∧ 14 < loadFor (463 / 1000) (3 / 100)
      ∧ loadFor (463 / 1000) (3 / 100) < 15 := by
  unfold loadFor
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem load_endpoints :
    loadFor (36 / 100) (3 / 100) = 11
      ∧ loadFor (57 / 100) (3 / 100) = 18 := by
  unfold loadFor
  constructor <;> grind

/-- Headline main: attenuation to three percent from the
declared box needs load in `[11, 18]`, with exact endpoints
and centre. Large load, declared box, no scale derived. -/
theorem attenuation_load_to_three_percent {r t : Rat}
    (hr1 : 36 / 100 ≤ r) (hr2 : r ≤ 57 / 100)
    (ht : 0 ≤ t) (h : attenuated r t = 3 / 100) :
    11 ≤ t ∧ t ≤ 18
      ∧ loadFor (36 / 100) (3 / 100) = 11
      ∧ loadFor (463 / 1000) (3 / 100) = 433 / 30
      ∧ loadFor (57 / 100) (3 / 100) = 18 := by
  have hmain := load_to_three_percent_box hr1 hr2 ht h
  exact ⟨hmain.1, hmain.2.1, load_endpoints.1,
    load_centre_value.1, load_endpoints.2⟩

theorem attenuated_interval {rlo rhi r tlo thi t : Rat}
    (hrlo : 0 ≤ rlo) (htlo : 0 ≤ tlo)
    (hr : InInterval rlo rhi r)
    (ht : InInterval tlo thi t) :
    InInterval (attenuated rlo thi) (attenuated rhi tlo)
      (attenuated r t) := by
  unfold InInterval at hr ht ⊢
  constructor
  · have h1 := attenuated_mono_r (t := thi) (by grind) hr.1
    have h2 := attenuated_mono_load (r := r) (by grind)
      (by grind : (0 : Rat) ≤ t) ht.2
    grind
  · have h1 := attenuated_mono_load (r := r) (by grind) htlo ht.1
    have h2 := attenuated_mono_r (t := tlo) htlo hr.2
    grind

/-! ## Dimensionless width `k * w`: invariance and sharpening -/

theorem kwOf_scale {c w lam s : Rat}
    (hs : s ≠ 0) (hlam : lam ≠ 0) :
    kwOf c (s * w) (s * lam) = kwOf c w lam := by
  unfold kwOf
  grind

theorem kwOf_mono_width {c w w' lam : Rat}
    (hc : 0 ≤ c) (hlam : 0 < lam) (h : w ≤ w') :
    kwOf c w lam ≤ kwOf c w' lam := by
  unfold kwOf
  apply div_le_div_of_cross hlam hlam
  have h1 := Rat.mul_le_mul_of_nonneg_left h hc
  have h2 := Rat.mul_le_mul_of_nonneg_right h1
    (by grind : (0 : Rat) ≤ lam)
  grind

theorem kwOf_antitone_wavelength {c w lam lam' : Rat}
    (hcw : 0 ≤ c * w) (hlam : 0 < lam) (h : lam ≤ lam') :
    kwOf c w lam' ≤ kwOf c w lam := by
  unfold kwOf
  have hlam' : 0 < lam' := by grind
  exact div_le_div_of_cross hlam' hlam (by
    have h1 := Rat.mul_le_mul_of_nonneg_left h hcw
    grind)

theorem loadKw_mono {u u' : Rat}
    (hu : 0 ≤ u) (h : u ≤ u') :
    loadKw u ≤ loadKw u' := by
  unfold loadKw
  exact sq_mono hu h

theorem loadKw_strictMono {u u' : Rat}
    (hu : 0 ≤ u) (h : u < u') :
    loadKw u < loadKw u' := by
  unfold loadKw
  exact sq_strictMono hu h

theorem attenuatedKw_antitone {r u u' : Rat}
    (hr : 0 ≤ r) (hu : 0 ≤ u) (h : u ≤ u') :
    attenuatedKw r u' ≤ attenuatedKw r u := by
  unfold attenuatedKw
  exact attenuated_mono_load hr
    (by unfold loadKw; exact sq_nonneg u)
    (loadKw_mono hu h)

theorem attenuatedKw_strict_antitone {r u u' : Rat}
    (hr : 0 < r) (hu : 0 ≤ u) (h : u < u') :
    attenuatedKw r u' < attenuatedKw r u := by
  unfold attenuatedKw
  exact attenuated_strictMono_load hr
    (by unfold loadKw; exact sq_nonneg u)
    (loadKw_strictMono hu h)

/-- Headline main: self-similar rescaling of width and
wavelength leaves `k * w`, load, and attenuated reflection
unchanged at any size; shrinking width at fixed wavelength
strictly raises attenuated reflection toward the sharp value.
Size alone does not move reflection; `k * w` does, and the
wavelength is not supplied by the anchor. -/
theorem kw_self_similar_and_sharpening
    {c w lam s r : Rat}
    (hc : 0 < c) (hw : 0 < w) (hlam : 0 < lam)
    (hs : 0 < s) (hs1 : s < 1) (hr : 0 < r) :
    kwOf c (s * w) (s * lam) = kwOf c w lam
      ∧ attenuatedKw r (kwOf c (s * w) (s * lam))
          = attenuatedKw r (kwOf c w lam)
      ∧ kwOf c (s * w) lam < kwOf c w lam
      ∧ attenuatedKw r (kwOf c w lam)
          < attenuatedKw r (kwOf c (s * w) lam) := by
  have hkw : kwOf c (s * w) (s * lam) = kwOf c w lam :=
    kwOf_scale (by grind) (by grind)
  have hsmall : kwOf c (s * w) lam < kwOf c w lam := by
    unfold kwOf
    apply div_lt_div_of_cross_lt hlam hlam
    have h1 : c * (s * w) < c * w := by
      have h2 : s * w < w := by
        have h3 := Rat.mul_lt_mul_of_pos_right hs1 hw
        grind
      exact Rat.mul_lt_mul_of_pos_left h2 hc
    have h4 := Rat.mul_lt_mul_of_pos_right h1 hlam
    grind
  have hkwpos : 0 ≤ kwOf c (s * w) lam := by
    unfold kwOf
    exact div_nonneg_of (by
      have h1 : 0 ≤ s * w := Rat.mul_nonneg (by grind) (by grind)
      exact Rat.mul_nonneg (by grind) h1) hlam
  refine ⟨hkw, by rw [hkw], hsmall, ?_⟩
  exact attenuatedKw_strict_antitone hr hkwpos hsmall

/-- Same anchor reading, different wavelength, different
reflection: at fixed declared density, shape, and radius, two
wavelengths give two dimensionless widths and two attenuated
reflections. The anchor fixes the radius reading; the
wavelength, hence the reflection, remains free. -/
theorem wavelength_not_fixed_by_anchor
    {d k c r w lam lam' refl : Rat}
    (hc : 0 < c) (hw : 0 < w)
    (hlam : 0 < lam) (hlam' : 0 < lam')
    (hll : lam < lam') (hrefl : 0 < refl) :
    massOf d k r = massOf d k r
      ∧ kwOf c w lam' < kwOf c w lam
      ∧ attenuatedKw refl (kwOf c w lam)
          < attenuatedKw refl (kwOf c w lam') := by
  have hkw : kwOf c w lam' < kwOf c w lam := by
    unfold kwOf
    apply div_lt_div_of_cross_lt hlam' hlam
    have hcw : 0 < c * w := Rat.mul_pos hc hw
    have h1 := Rat.mul_lt_mul_of_pos_left hll hcw
    grind
  have hkwpos : 0 ≤ kwOf c w lam' := by
    unfold kwOf
    exact div_nonneg_of
      (Rat.mul_nonneg (by grind) (by grind)) hlam'
  exact ⟨rfl, hkw,
    attenuatedKw_strict_antitone hrefl hkwpos hkw⟩

/-- Headline main: the missing-scale fence for the anchor.
Identical mass, radius, and girth readings are compatible
with different wavelengths and different attenuated
reflections, while identical `k * w` at different sizes gives
identical reflection. Carbon fixes the ruler, not the scale. -/
theorem lambda_missing_obstruction
    {d k cshape c r w lam lam' refl s : Rat}
    (hc : 0 < c) (hw : 0 < w)
    (hlam : 0 < lam) (hlam' : 0 < lam')
    (hll : lam < lam') (hrefl : 0 < refl)
    (hs : s ≠ 0) :
    (massOf d k r = massOf d k r
      ∧ girthOf cshape r = girthOf cshape r
      ∧ attenuatedKw refl (kwOf c w lam)
          < attenuatedKw refl (kwOf c w lam'))
      ∧ attenuatedKw refl (kwOf c (s * w) (s * lam))
          = attenuatedKw refl (kwOf c w lam) := by
  have hmain := wavelength_not_fixed_by_anchor
    (d := d) (k := k) (c := c) (r := r) (w := w)
    (lam := lam) (lam' := lam') (refl := refl)
    hc hw hlam hlam' hll hrefl
  refine ⟨⟨hmain.1, rfl, hmain.2.2⟩, ?_⟩
  rw [kwOf_scale hs (by grind)]

end

end LeanPool.CarbonAnchor
