/-
Copyright (c) 2026 Joseph Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle, Kai
-/

module

/-!
# Measured cold fronts: basic bounce readout

Candidate model only. Bounce is predicted, not measured.
Nothing in this project claims a cold front has been
observed to reflect anything.

This project is the measurement theory of the bounce
readout: given published density and temperature errors
for two galaxy-cluster cold fronts, propagated as hard
boxes, what exactly would a bounce measurement decide,
what precision would it need, and what would falsify
the stated boxes or the impedance law? The interface
law itself (matching conditions, coherent stacks,
lattice flux) is the subject of the companion
BounceInterface project; here the law
`R = (z - 1) / (z + 1)` for impedance ratio `z = c * q`
is a declared input, and the content is interval
propagation, sign decisiveness, precision thresholds,
attenuation identifiability, and joint two-front
constraints. The C19 lattice foundation behind the
declared law is Greg D. Partin's C19Core construction
(MIT-licensed, credited as background only; no C19Core
code is imported or copied here); no derivation of the
law from C19 dynamics
is claimed here, and the prepared-background existence
question stays open there.

Observational inputs, credited where used:
A3667 (Vikhlinin, Markevitch & Murray 2001,
ApJ 551, 160; arXiv:astro-ph/0008496) and
RXCJ0352.9+1941 (Sonkamble et al. 2024,
arXiv:2404.19549).

Published-error model, explicit: the printed centres
and errors are treated as exact decimal rationals;
each `centre ± err` becomes the symmetric closed hard
interval `[centre - err, centre + err]`; inputs are
combined independently, with no covariance, posterior,
coverage conversion, or confidence-level conversion.
Confidence levels differ between the two papers (the
RXCJ0352 spectral errors are 90 percent confidence);
that is stated, not hidden. Conceptually
`q = sqrt(T_dense / T_light)` is real. The Lean model
uses outward-rounded rational `q` brackets. Each closed box
contains the rational points satisfying the observational
squared-ratio interval. Image and attainment results are
exact for the rounded boxes, and containment, sign and bound
results also apply to those rational observational points.
Every claim assumes the stated box and the declared law.

This module: the readout map, its sign, monotonicity,
exact difference and sensitivity formulas, inversion,
energy split, and square-root brackets for `q`.
All arithmetic is exact over `Rat`; no floating point
and no Mathlib.
-/

namespace LeanPool.ColdFrontMeasured

public section

/-- Bounce amplitude from impedance ratio `z` alone:
`R = (z - 1) / (z + 1)`. Declared law, not derived here. -/
@[expose] def bounceOf (z : Rat) : Rat := (z - 1) / (z + 1)

/-- Reflected energy fraction for amplitude `r`. -/
@[expose] def reflected (r : Rat) : Rat := r * r

/-- Transmitted energy fraction for amplitude `r`. -/
@[expose] def transmitted (r : Rat) : Rat := 1 - r * r

/-- Impedance ratio from density contrast `c` and
temperature factor `q`, where `q^2 = T_dense / T_light`
in the declared model: `z = c * q`. -/
@[expose] def zOf (c q : Rat) : Rat := c * q

/-- Impedance ratio read back from a measured bounce.
This is the readout a future measurement would use. -/
@[expose] def zFromR (r : Rat) : Rat := (1 + r) / (1 - r)

/-- Membership in a hard error box for contrast and
temperature factor. Boxes are the stated-input
propagation device of this project: a point in the box
is admissible, a point outside is excluded, and no
probability weight inside the box is claimed. -/
@[expose] def InBox (clo chi qlo qhi c q : Rat) : Prop :=
  clo ≤ c ∧ c ≤ chi ∧ qlo ≤ q ∧ q ≤ qhi


/-! ## Division order helpers

Core `Rat` supplies the strict division comparisons;
the non-strict forms used throughout are derived here
once, from the strict forms and trichotomy. -/

theorem div_le_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a / c ≤ b ↔ a ≤ b * c := by
  have h := Rat.lt_div_iff (a := b) (b := a) (c := c) hc
  constructor <;> intro h1 <;> grind

theorem le_div_iff_of_pos {a b c : Rat} (hc : 0 < c) :
    a ≤ b / c ↔ a * c ≤ b := by
  have h := Rat.div_lt_iff (a := b) (b := c) (c := a) hc
  constructor <;> intro h1 <;> grind

/-! ## Energy split -/

theorem energy_sum (r : Rat) :
    reflected r + transmitted r = 1 := by
  unfold reflected transmitted; grind

theorem reflected_nonneg (r : Rat) : 0 ≤ reflected r := by
  unfold reflected
  by_cases h : 0 ≤ r
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -r := by grind
    have := Rat.mul_nonneg h' h'
    grind

/-- Transmitted fraction in impedance form:
`1 - R^2 = 4z / (z + 1)^2`. -/
theorem transmitted_eq {z : Rat} (hz : z + 1 ≠ 0) :
    transmitted (bounceOf z) = 4 * z / (z + 1) ^ 2 := by
  unfold transmitted bounceOf; grind

theorem transmitted_pos {z : Rat} (hz : 0 < z) :
    0 < transmitted (bounceOf z) := by
  rw [transmitted_eq (by grind)]
  rw [Rat.lt_div_iff (by
    have h1 : (0 : Rat) < z + 1 := by grind
    have h2 := Rat.mul_pos h1 h1
    grind : (0 : Rat) < (z + 1) ^ 2)]
  grind

/-- No passive front transmits more than everything:
transmitted fraction is at most `1`, with the deficit
exactly the reflected fraction. -/
theorem transmitted_le_one (r : Rat) :
    transmitted r ≤ 1 := by
  have h := reflected_nonneg r
  have hsum := energy_sum r
  grind

theorem reflected_eq_one_sub_transmitted (r : Rat) :
    reflected r = 1 - transmitted r := by
  have hsum := energy_sum r
  grind

/-! ## Sign of the bounce is sign of `z - 1` -/

theorem bounce_pos_iff {z : Rat} (hz : 0 < z) :
    0 < bounceOf z ↔ 1 < z := by
  unfold bounceOf
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
  constructor <;> intro h <;> grind

theorem bounce_neg_iff {z : Rat} (hz : 0 < z) :
    bounceOf z < 0 ↔ z < 1 := by
  unfold bounceOf
  rw [Rat.div_lt_iff (by grind : (0 : Rat) < z + 1)]
  constructor <;> intro h <;> grind

theorem bounce_zero_iff {z : Rat} (hz : 0 < z) :
    bounceOf z = 0 ↔ z = 1 := by
  unfold bounceOf
  constructor
  · intro h
    have h1 : z - 1 = 0 := by grind
    grind
  · intro h; rw [h]; grind

theorem bounce_nonneg_iff {z : Rat} (hz : 0 < z) :
    0 ≤ bounceOf z ↔ 1 ≤ z := by
  by_cases h : z = 1
  · rw [h]
    have h0 : bounceOf (1 : Rat) = 0 := by
      unfold bounceOf; grind
    rw [h0]
    constructor <;> intro _ <;> grind
  · have hpos := bounce_pos_iff hz
    have hneg := bounce_neg_iff hz
    constructor <;> intro h1 <;> grind

theorem bounce_nonpos_iff {z : Rat} (hz : 0 < z) :
    bounceOf z ≤ 0 ↔ z ≤ 1 := by
  by_cases h : z = 1
  · rw [h]
    have h0 : bounceOf (1 : Rat) = 0 := by
      unfold bounceOf; grind
    rw [h0]
    constructor <;> intro _ <;> grind
  · have hpos := bounce_pos_iff hz
    have hneg := bounce_neg_iff hz
    constructor <;> intro h1 <;> grind

/-- Trichotomy: every positive impedance ratio bounces
positive, negative, or not at all, and the case is
decided by comparison of `z` with `1` alone. -/
theorem bounce_trichotomy {z : Rat} (hz : 0 < z) :
    (0 < bounceOf z ∧ 1 < z) ∨ (bounceOf z = 0 ∧ z = 1)
    ∨ (bounceOf z < 0 ∧ z < 1) := by
  by_cases h1 : 1 < z
  · exact Or.inl ⟨(bounce_pos_iff hz).mpr h1, h1⟩
  · by_cases h2 : z = 1
    · exact Or.inr (Or.inl ⟨(bounce_zero_iff hz).mpr h2, h2⟩)
    · have h3 : z < 1 := by grind
      exact Or.inr (Or.inr ⟨(bounce_neg_iff hz).mpr h3, h3⟩)

/-! ## Monotonicity, difference formula, sensitivity -/

/-- Exact difference formula. Every sensitivity,
width, and Lipschitz statement in this project is a
consequence of this identity; no derivative is needed
and none is claimed. -/
theorem bounce_sub {a b : Rat} (ha : a + 1 ≠ 0)
    (hb : b + 1 ≠ 0) :
    bounceOf b - bounceOf a
      = 2 * (b - a) / ((a + 1) * (b + 1)) := by
  unfold bounceOf; grind

theorem bounce_strictMono {a b : Rat} (ha : 0 < a)
    (hab : a < b) : bounceOf a < bounceOf b := by
  have hdiff := bounce_sub (a := a) (b := b)
    (by grind) (by grind)
  have hden : (0 : Rat) < (a + 1) * (b + 1) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : 0 < bounceOf b - bounceOf a := by
    rw [hdiff, Rat.lt_div_iff hden]; grind
  grind

theorem bounce_mono {a b : Rat} (ha : 0 < a)
    (hab : a ≤ b) : bounceOf a ≤ bounceOf b := by
  by_cases he : a = b
  · rw [he]; exact Rat.le_refl
  · have hlt : a < b := by grind
    have h := bounce_strictMono ha hlt
    grind

/-- Injectivity on positive ratios: distinct impedance
ratios bounce distinctly, so a measured bounce has at
most one readout. -/
theorem bounce_injective {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) (h : bounceOf a = bounceOf b) : a = b := by
  by_cases hlt : a < b
  · have := bounce_strictMono ha hlt; grind
  · by_cases hgt : b < a
    · have := bounce_strictMono hb hgt; grind
    · grind

/-- Secant slope bounds: for `0 < a < b` the slope
`(R(b) - R(a)) / (b - a)` lies strictly between
`2 / (b + 1)^2` and `2 / (a + 1)^2`. Sensitivity is
largest near impedance matching and falls off as the
ratio grows; this is the exact rational form. -/
theorem bounce_secant_bounds {a b : Rat} (ha : 0 < a)
    (hab : a < b) :
    2 / (b + 1) ^ 2
      < (bounceOf b - bounceOf a) / (b - a)
    ∧ (bounceOf b - bounceOf a) / (b - a)
      < 2 / (a + 1) ^ 2 := by
  have hdiff := bounce_sub (a := a) (b := b)
    (by grind) (by grind)
  have hslope : (bounceOf b - bounceOf a) / (b - a)
      = 2 / ((a + 1) * (b + 1)) := by
    rw [hdiff]; grind
  rw [hslope]
  have h1 : (0 : Rat) < a + 1 := by grind
  have h2 : (0 : Rat) < b + 1 := by grind
  have hlt : a + 1 < b + 1 := by grind
  constructor
  · rw [Rat.lt_div_iff (Rat.mul_pos h1 h2)]
    have m1 : (b + 1) * (b + 1) = (b + 1) ^ 2 := by grind
    have m2 : (a + 1) * (b + 1) < (b + 1) * (b + 1) :=
      Rat.mul_lt_mul_of_pos_right hlt h2
    have hpos : (0 : Rat) < 2 / (b + 1) ^ 2 := by
      rw [Rat.lt_div_iff (by
        have := Rat.mul_pos h2 h2; grind :
        (0 : Rat) < (b + 1) ^ 2)]
      grind
    grind [Rat.mul_lt_mul_of_pos_left m2 hpos]
  · rw [Rat.div_lt_iff (Rat.mul_pos h1 h2)]
    have m2 : (a + 1) * (a + 1) < (a + 1) * (b + 1) :=
      Rat.mul_lt_mul_of_pos_left hlt h1
    have hpos : (0 : Rat) < 2 / (a + 1) ^ 2 := by
      rw [Rat.lt_div_iff (by
        have := Rat.mul_pos h1 h1; grind :
        (0 : Rat) < (a + 1) ^ 2)]
      grind
    have hmul := Rat.mul_lt_mul_of_pos_left m2 hpos
    grind

/-- Lipschitz form: on ratios at least `m > 0`, bounce
differences are at most `2 / (m + 1)^2` times ratio
differences. This bounds how much box width in `z`
can widen the bounce interval. -/
theorem bounce_lipschitz {a b m : Rat} (hm : 0 < m)
    (ha : m ≤ a) (hab : a ≤ b) :
    bounceOf b - bounceOf a
      ≤ 2 * (b - a) / (m + 1) ^ 2 := by
  by_cases he : a = b
  · rw [he]
    have h1 : (0 : Rat) < (m + 1) ^ 2 := by
      have h2 : (0 : Rat) < m + 1 := by grind
      have h3 := Rat.mul_pos h2 h2
      grind
    rw [le_div_iff_of_pos h1]
    grind
  · have hlt : a < b := by grind
    have hsec := (bounce_secant_bounds
      (a := a) (b := b) (by grind) hlt).2
    have hdiffpos : (0 : Rat) < b - a := by grind
    have h1 : bounceOf b - bounceOf a
        < 2 / (a + 1) ^ 2 * (b - a) := by
      have := Rat.mul_lt_mul_of_pos_right hsec hdiffpos
      grind
    have h2 : 2 / (a + 1) ^ 2 ≤ 2 / (m + 1) ^ 2 := by
      have hm1 : (0 : Rat) < m + 1 := by grind
      have ha1 : (0 : Rat) < a + 1 := by grind
      have hle : m + 1 ≤ a + 1 := by grind
      have hsq : (m + 1) ^ 2 ≤ (a + 1) ^ 2 := by
        have s1 : (m + 1) * (m + 1) ≤ (a + 1) * (m + 1) :=
          Rat.mul_le_mul_of_nonneg_right hle (by grind)
        have s2 : (a + 1) * (m + 1) ≤ (a + 1) * (a + 1) :=
          Rat.mul_le_mul_of_nonneg_left hle (by grind)
        grind
      rw [div_le_iff_of_pos (by
        have := Rat.mul_pos ha1 ha1; grind :
        (0 : Rat) < (a + 1) ^ 2)]
      have hpos : (0 : Rat) < 2 / (m + 1) ^ 2 := by
        rw [Rat.lt_div_iff (by
          have := Rat.mul_pos hm1 hm1; grind :
          (0 : Rat) < (m + 1) ^ 2)]
        grind
      grind [Rat.mul_le_mul_of_nonneg_left hsq
        (by grind : (0 : Rat) ≤ 2 / (m + 1) ^ 2)]
    have h3 : 2 / (a + 1) ^ 2 * (b - a)
        ≤ 2 / (m + 1) ^ 2 * (b - a) :=
      Rat.mul_le_mul_of_nonneg_right h2 (by grind)
    grind

/-! ## Passive bounds and reciprocal symmetry -/

/-- Passive bound: a positive impedance ratio bounces
strictly inside `(-1, 1)`. A measured amplitude at or
beyond `1` in magnitude kills the passive-interface
model outright, before any box is consulted. -/
theorem bounce_mem {z : Rat} (hz : 0 < z) :
    -1 < bounceOf z ∧ bounceOf z < 1 := by
  constructor
  · unfold bounceOf
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < z + 1)]
    grind
  · unfold bounceOf
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < z + 1)]
    grind

theorem reflected_lt_one {z : Rat} (hz : 0 < z) :
    reflected (bounceOf z) < 1 := by
  have h := transmitted_pos hz
  have hsum := energy_sum (bounceOf z)
  grind

/-- Swapping the two regions reciprocates the ratio,
flips the bounce sign, and leaves reflected energy
unchanged: phase inverts, energy does not. -/
theorem bounce_reciprocal {z : Rat} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) :
    bounceOf (1 / z) = -bounceOf z := by
  unfold bounceOf; grind

theorem reflected_reciprocal {z : Rat} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) :
    reflected (bounceOf (1 / z))
      = reflected (bounceOf z) := by
  rw [bounce_reciprocal hz hz1]
  unfold reflected; grind

/-! ## Inversion: the measured-bounce readout -/

theorem zFromR_bounceOf {z : Rat} (hz : z + 1 ≠ 0) :
    zFromR (bounceOf z) = z := by
  unfold zFromR bounceOf; grind

theorem bounceOf_zFromR {r : Rat} (hr : r ≠ 1) :
    bounceOf (zFromR r) = r := by
  unfold bounceOf zFromR; grind

/-- Exact readout sensitivity: impedance readouts of
two measured bounces differ by
`2 * (b - a) / ((1 - a) * (1 - b))`. Near matching
the factor is about `2`; near total reflection it
blows up, which is why high-bounce fronts need finer
amplitude precision for the same ratio precision. -/
theorem zFromR_sub {a b : Rat} (ha : a ≠ 1)
    (hb : b ≠ 1) :
    zFromR b - zFromR a
      = 2 * (b - a) / ((1 - a) * (1 - b)) := by
  unfold zFromR; grind

/-- The impedance readout is strictly increasing below amplitude `1`. -/
theorem zFromR_strictMono {a b : Rat} (hb : b < 1) (hab : a < b) :
    zFromR a < zFromR b := by
  have hden : (0 : Rat) < (1 - a) * (1 - b) :=
    Rat.mul_pos (by grind) (by grind)
  have hpos : 0 < zFromR b - zFromR a := by
    rw [zFromR_sub (by grind) (by grind), Rat.lt_div_iff hden]
    grind
  grind

theorem zFromR_pos {r : Rat} (h1 : -1 < r) (h2 : r < 1) :
    0 < zFromR r := by
  unfold zFromR
  rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 - r)]
  grind

/-- Sign readout through inversion: a measured bounce
is positive exactly when its readout ratio exceeds `1`.
Sign measurement and ratio measurement are the same
test, stated both ways. -/
theorem zFromR_gt_one_iff {r : Rat} (h1 : -1 < r)
    (h2 : r < 1) : 1 < zFromR r ↔ 0 < r := by
  have hz : 0 < zFromR r := zFromR_pos h1 h2
  have h := bounce_pos_iff hz
  rw [bounceOf_zFromR (by grind)] at h
  exact h.symm

/-- An amplitude between given corner amplitudes reads out to an impedance in the same interval. -/
theorem zFromR_mem_of_bounce_mem {lo hi r : Rat}
    (hlo : 0 < lo) (hhi : 0 < hi)
    (hrlo : bounceOf lo ≤ r) (hrhi : r ≤ bounceOf hi) :
    lo ≤ zFromR r ∧ zFromR r ≤ hi ∧ bounceOf (zFromR r) = r := by
  have hrlt : r < 1 := by have := (bounce_mem hhi).2; grind
  have lowerInverse := zFromR_bounceOf (z := lo) (by grind)
  have upperInverse := zFromR_bounceOf (z := hi) (by grind)
  refine ⟨?_, ?_, bounceOf_zFromR (by grind)⟩
  · by_cases heq : bounceOf lo = r
    · grind
    · have h := zFromR_strictMono hrlt (show bounceOf lo < r by grind)
      grind
  · by_cases heq : r = bounceOf hi
    · grind
    · have h := zFromR_strictMono (bounce_mem hhi).2 (show r < bounceOf hi by grind)
      grind

/-! ## Square-root brackets for the temperature factor

`q` itself is generally irrational; the project never
assumes a rational `q` with exact square. Instead a
rational bracket `lo < q < hi` is proved from square
hypotheses `lo^2 < q^2 < hi^2`, which are satisfiable
over `Rat` and are where published temperature errors
enter. -/

/-- Square comparison on nonnegative rationals, adapted from the Lean archive
accompanying Joseph Bolle's Zenodo record 10.5281/zenodo.25661461. -/
theorem lt_of_sq_lt {a s : Rat} (ha : 0 ≤ a)
    (hs : 0 < s) (h : a ^ 2 < s ^ 2) : a < s := by
  by_cases hc : a < s
  · exact hc
  · have hle : s ≤ a := by grind
    have h1 : s * s ≤ a * s :=
      Rat.mul_le_mul_of_nonneg_right hle (by grind)
    have h2 : a * s ≤ a * a :=
      Rat.mul_le_mul_of_nonneg_left hle ha
    grind

/-- Bracket from a squared-ratio interval: if
`lo^2 ≤ q^2 ≤ hi^2` with the endpoint squares strictly
inside, then `lo < q < hi`. The strictness is checked
numerically at each front; this is the general step. -/
theorem q_bracket_of_sq {q lo hi sLo sHi : Rat}
    (hq : 0 < q) (hlo : 0 ≤ lo) (hhi : 0 < hi)
    (h1 : lo ^ 2 < sLo) (h2 : sLo ≤ q ^ 2)
    (h3 : q ^ 2 ≤ sHi) (h4 : sHi < hi ^ 2) :
    lo < q ∧ q < hi := by
  constructor
  · exact lt_of_sq_lt hlo hq (by grind)
  · exact lt_of_sq_lt (by grind) hhi (by grind)

/-- Temperature-ratio propagation: inside temperature
in `[a, b]`, outside in `[c, d]`, all positive, forces
the squared temperature factor `q^2 = T_in / T_out`
into `[a / d, b / c]`. This is where published
temperature errors become a `q` bracket; no covariance
is claimed, the box is the stated input. -/
theorem temp_ratio_box {tin tout a b c d : Rat}
    (ha : 0 < a) (hc : 0 < c)
    (h1 : a ≤ tin) (h2 : tin ≤ b)
    (h3 : c ≤ tout) (h4 : tout ≤ d) :
    a / d ≤ tin / tout ∧ tin / tout ≤ b / c := by
  have htin : 0 < tin := by grind
  have htout : 0 < tout := by grind
  have hd : 0 < d := by grind
  constructor
  · rw [div_le_iff_of_pos hd]
    have hnonneg : (0 : Rat) ≤ tin / tout := by
      rw [le_div_iff_of_pos htout]; grind
    have step1 : tin / tout * tout ≤ tin / tout * d :=
      Rat.mul_le_mul_of_nonneg_left h4 hnonneg
    have step2 : tin / tout * tout = tin := by grind
    grind
  · rw [div_le_iff_of_pos htout]
    have step1 : tin ≤ b := h2
    have step2 : b ≤ b / c * tout := by
      have e : b / c * c = b := by grind
      have hbc : 0 ≤ b / c := by
        rw [le_div_iff_of_pos hc]; grind
      have := Rat.mul_le_mul_of_nonneg_left h3 hbc
      grind
    grind

/-- Reciprocal propagation for a temperature drop
factor: if the drop factor `f = T_out / T_in` lies in
`[a, b]` with `0 < a`, then `q^2 = 1 / f` lies in
`[1 / b, 1 / a]`. This is the A3667 entry point, where
the published number is a drop factor, not two
temperatures. -/
theorem drop_factor_box {f a b : Rat} (ha : 0 < a)
    (h1 : a ≤ f) (h2 : f ≤ b) :
    1 / b ≤ 1 / f ∧ 1 / f ≤ 1 / a := by
  have hf : 0 < f := by grind
  have hb : 0 < b := by grind
  constructor
  · rw [div_le_iff_of_pos hb]
    have e : 1 / f * b = b / f := by grind
    rw [e, le_div_iff_of_pos hf]
    grind
  · rw [div_le_iff_of_pos hf]
    have e : 1 / a * f = f / a := by grind
    rw [e, le_div_iff_of_pos ha]
    grind

/-- Centre-and-error boxes: a published value
`centre ± err` is the box `[centre - err, centre + err]`,
and every point of the box is within `err` of centre.
Stated once so the front boxes below are read as
published errors, not chosen endpoints. -/
theorem centre_err_box {x centre err : Rat}
    (h1 : centre - err ≤ x) (h2 : x ≤ centre + err) :
    x - centre ≤ err ∧ centre - x ≤ err := by
  constructor <;> grind

theorem box_width_centre_err (centre err : Rat) :
    (centre + err) - (centre - err) = 2 * err := by
  grind

end

end LeanPool.ColdFrontMeasured
