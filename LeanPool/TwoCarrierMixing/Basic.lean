/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

/-! # Two coupled carriers: basic definitions

Candidate model only. Claims only what Lean proves.

This project formalizes a specified two-carrier model in the setting of Joseph
Bolle's superfluid-bubble background record, Zenodo DOI 10.5281/zenodo.24525538
(CC BY 4.0 background record, distinct from this Apache-2.0 Lean source by Joe
Bolle with Kai). Two carriers (oscillators, modes, levels) with bare levels `m +
d` and `m - d` — centre `m`, signed half-detuning `d` — are coupled by a signed
coupling `g`: the symmetric system with rows `(m + d, g)` and `(g, m - d)`
over the rationals. Nothing here derives that this system is the right model of
any physical carrier pair; the model is specified, and what is proved is its exact
spectral and mixing theory: eigenvalues through the discriminant `d * d + g * g`,
the avoided-crossing gap, eigenvector mixing ratios and weights, the energy
transfer oscillation amplitude, the resonance width, decoupling limits, what a gap
measurement can and cannot identify, and explicit falsification thresholds.

Squared quantities throughout. There is no square root and no floating point: the
root of the discriminant enters only as a declared rational `s` with hypotheses `0
≤ s` and `s * s = disc d g`, and every conclusion is stated so that it holds for
any such `s`. The gap is `gapSq d g = 4 * (d * d + g * g)`, the square of the
eigenvalue splitting; the transfer amplitude is the squared oscillation amplitude
`g * g / (d * d + g * g)`. Where a magnitude is needed, `absRat` is defined here
directly, since this project uses no Mathlib.

Overlap fence, stated plainly. SectorReadout proves readout theory for sector
quantities and DensityGradient proves density-gradient gate theory; neither is re-
proved or used here. This project's subject is different: the mixing gap and the
transfer amplitude of two coupled carriers, not a readout and not a gradient. The
C19 lattice foundation behind the background record is Greg D. Partin's
construction (c19-core), credited distinctly; Partin is not a coauthor here, and
no derivation of the coupling `g`, the detuning `d`, or the centre `m` from C19
dynamics is claimed. Those three parameters, and the root `s`, are declared
inputs. What would force their values from the background theory remains open and
is fenced as such throughout.

Signed amplitudes: `d`, `g`, and the mixing ratios are signed, and are labelled
signed where the sign carries the content. All arithmetic is exact over `Rat`.
-/

namespace LeanPool.TwoCarrierMixing

public section

/-! ## Rational helpers

Core `Rat` supplies multiplication and strict division comparisons; the square,
magnitude, and non-strict forms used throughout are derived here once.
-/

theorem sq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Rat.mul_nonneg h h
  · have h2 : 0 ≤ -a := by grind
    have h3 := Rat.mul_nonneg h2 h2
    grind

theorem sq_pos_of_ne {a : Rat} (ha : a ≠ 0) :
    0 < a * a := by
  have h := sq_nonneg a
  by_cases h0 : a * a = 0
  · exfalso; apply ha; grind
  · grind

theorem eq_zero_of_sq_eq_zero {a : Rat}
    (h : a * a = 0) : a = 0 := by grind

theorem eq_or_eq_neg_of_sq_eq {a b : Rat}
    (h : a * a = b * b) : a = b ∨ a = -b := by grind

theorem sq_le_sq_of_le {a b : Rat} (ha : 0 ≤ a)
    (h : a ≤ b) : a * a ≤ b * b := by
  have h1 := Rat.mul_le_mul_of_nonneg_right h ha
  have h2 := Rat.mul_le_mul_of_nonneg_left h
    (show (0 : Rat) ≤ b by grind)
  grind

theorem le_of_sq_le_sq {a b : Rat} (_ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a * a ≤ b * b) : a ≤ b := by
  by_cases hlt : b < a
  · have h1 := Rat.mul_lt_mul_of_pos_left hlt
      (show (0 : Rat) < a by grind)
    have h2 := Rat.mul_le_mul_of_nonneg_right
      (show b ≤ a by grind) hb
    grind
  · grind

theorem lt_of_sq_lt_sq {a b : Rat} (_ha : 0 ≤ a)
    (hb : 0 ≤ b) (h : a * a < b * b) : a < b := by
  by_cases hle : b ≤ a
  · have h2 := sq_le_sq_of_le hb hle
    grind
  · grind

theorem mul_nonneg' {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 ≤ b) : 0 ≤ a * b :=
  Rat.mul_nonneg ha hb

theorem mul_pos' {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) : 0 < a * b :=
  Rat.mul_pos ha hb

theorem div_pos' {a b : Rat} (ha : 0 < a)
    (hb : 0 < b) : 0 < a / b := by
  rw [Rat.lt_div_iff hb]; grind

theorem div_nonneg' {a b : Rat} (ha : 0 ≤ a)
    (hb : 0 < b) : 0 ≤ a / b := by
  by_cases h0 : a = 0
  · rw [h0]; grind
  · have h2 := div_pos' (show (0:Rat) < a by grind) hb
    grind

theorem div_le_of_le_mul {a b c : Rat} (hc : 0 < c)
    (h : a ≤ b * c) : a / c ≤ b := by
  by_cases hlt : b < a / c
  · rw [Rat.lt_div_iff hc] at hlt; grind
  · grind

theorem le_div_of_mul_le {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b) : a ≤ b / c := by
  by_cases hlt : b / c < a
  · rw [Rat.div_lt_iff hc] at hlt; grind
  · grind

theorem div_le_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    a / w ≤ c ↔ a ≤ c * w := by
  constructor
  · intro h
    by_cases hlt : c * w < a
    · have h2 : c < a / w := by
        rw [Rat.lt_div_iff hw]; grind
      grind
    · grind
  · intro h
    exact div_le_of_le_mul hw h

theorem le_div_iff_of_pos {a c w : Rat} (hw : 0 < w) :
    c ≤ a / w ↔ c * w ≤ a := by
  constructor
  · intro h
    by_cases hlt : a < c * w
    · have h2 : a / w < c := by
        rw [Rat.div_lt_iff hw]; grind
      grind
    · grind
  · intro h
    exact le_div_of_mul_le hw h

theorem div_le_div_cross {a b c d : Rat}
    (hb : 0 < b) (hd : 0 < d) :
    a / b ≤ c / d ↔ a * d ≤ c * b := by
  have heq : c / d * b = (c * b) / d := by grind
  rw [div_le_iff_of_pos hb, heq, le_div_iff_of_pos hd]

/-! ## Magnitude

`absRat` is the rational magnitude, defined directly. Every magnitude statement in
the project is about `absRat` or about squares; the two are tied by `absRat_sq`.
-/

/-- Rational magnitude: `a` if nonnegative, else `-a`. -/
@[expose] def absRat (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

theorem absRat_of_nonneg {a : Rat} (ha : 0 ≤ a) :
    absRat a = a := by
  unfold absRat
  split
  · rfl
  · grind

theorem absRat_of_neg {a : Rat} (ha : a < 0) :
    absRat a = -a := by
  unfold absRat
  split
  · grind
  · rfl

theorem absRat_nonneg (a : Rat) : 0 ≤ absRat a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]; exact h
  · rw [absRat_of_neg (by grind)]; grind

theorem le_absRat (a : Rat) : a ≤ absRat a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]; grind
  · rw [absRat_of_neg (by grind)]; grind

theorem neg_le_absRat (a : Rat) : -a ≤ absRat a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]; grind
  · rw [absRat_of_neg (by grind)]; grind

theorem absRat_sq (a : Rat) :
    absRat a * absRat a = a * a := by
  by_cases h : 0 ≤ a
  · rw [absRat_of_nonneg h]
  · rw [absRat_of_neg (by grind)]; grind

theorem absRat_neg (a : Rat) :
    absRat (-a) = absRat a := by
  by_cases h : 0 ≤ a
  · by_cases h0 : a = 0
    · rw [h0]
      rw [absRat_of_nonneg (by grind : (0:Rat) ≤ -0),
        absRat_of_nonneg (by grind : (0:Rat) ≤ 0)]
      grind
    · have h1 : absRat (-a) = -(-a) :=
        absRat_of_neg (by grind)
      rw [h1, absRat_of_nonneg h]; grind
  · have h1 : absRat a = -a :=
      absRat_of_neg (by grind)
    have h2 : absRat (-a) = -a :=
      absRat_of_nonneg (by grind)
    rw [h1, h2]

theorem absRat_eq_zero_iff {a : Rat} :
    absRat a = 0 ↔ a = 0 := by
  constructor
  · intro h
    have h2 := absRat_sq a
    rw [h] at h2
    exact eq_zero_of_sq_eq_zero (by grind)
  · intro h; rw [h]; exact absRat_of_nonneg (by grind)

theorem absRat_pos_of_ne {a : Rat} (ha : a ≠ 0) :
    0 < absRat a := by
  have h := absRat_nonneg a
  by_cases h0 : absRat a = 0
  · exfalso; exact ha (absRat_eq_zero_iff.mp h0)
  · grind

theorem absRat_le_of_sq_le {a s : Rat} (hs : 0 ≤ s)
    (h : a * a ≤ s * s) : absRat a ≤ s := by
  apply le_of_sq_le_sq (absRat_nonneg a) hs
  rw [absRat_sq]; exact h

theorem sq_le_of_absRat_le {a s : Rat} (_hs : 0 ≤ s)
    (h : absRat a ≤ s) : a * a ≤ s * s := by
  have h2 := sq_le_sq_of_le (absRat_nonneg a) h
  rwa [absRat_sq] at h2

/-! ## The specified system

Centre `m`, signed half-detuning `d`, signed coupling `g`. Bare levels `m + d` and
`m - d`; the full bare splitting is `2 * d`, signed.
-/

/-- Bare level of carrier one: centre plus signed half-detuning.
-/
@[expose] def level1 (m d : Rat) : Rat := m + d

/-- Bare level of carrier two: centre minus signed half-detuning.
-/
@[expose] def level2 (m d : Rat) : Rat := m - d

/-- Discriminant `d * d + g * g`: the square of half the eigenvalue splitting.
-/
@[expose] def disc (d g : Rat) : Rat := d * d + g * g

/-- Squared eigenvalue gap: `4 * disc d g`. The gap itself is never formed; every gap
statement is about this square or about a declared root `s`.
-/
@[expose] def gapSq (d g : Rat) : Rat :=
  4 * disc d g

/-- Characteristic polynomial of the system at `lam`: `(level1 - lam) * (level2 - lam)
- g * g`, the determinant of the shifted system.
-/
@[expose] def charPoly (m d g lam : Rat) : Rat :=
  (level1 m d - lam) * (level2 m d - lam) - g * g

/-- Upper eigenvalue candidate `m + s` for a declared root `s` of the discriminant.
-/
@[expose] def eigPlus (m s : Rat) : Rat := m + s

/-- Lower eigenvalue candidate `m - s`. -/
@[expose] def eigMinus (m s : Rat) : Rat := m - s

theorem level1_sub_level2 (m d : Rat) :
    level1 m d - level2 m d = 2 * d := by
  unfold level1 level2; grind

theorem level1_add_level2 (m d : Rat) :
    level1 m d + level2 m d = 2 * m := by
  unfold level1 level2; grind

theorem disc_nonneg (d g : Rat) : 0 ≤ disc d g := by
  unfold disc
  have h1 := sq_nonneg d
  have h2 := sq_nonneg g
  grind

theorem disc_eq_zero_iff {d g : Rat} :
    disc d g = 0 ↔ d = 0 ∧ g = 0 := by
  unfold disc
  constructor
  · intro h
    have h1 := sq_nonneg d
    have h2 := sq_nonneg g
    constructor
    · exact eq_zero_of_sq_eq_zero (by grind)
    · exact eq_zero_of_sq_eq_zero (by grind)
  · intro h; rw [h.1, h.2]; grind

theorem disc_pos_of_ne {d g : Rat}
    (h : d ≠ 0 ∨ g ≠ 0) : 0 < disc d g := by
  have h1 := disc_nonneg d g
  by_cases h0 : disc d g = 0
  · exfalso
    have h2 := disc_eq_zero_iff.mp h0
    cases h with
    | inl hd => exact hd h2.1
    | inr hg => exact hg h2.2
  · grind

theorem gapSq_nonneg (d g : Rat) : 0 ≤ gapSq d g := by
  unfold gapSq
  have h := disc_nonneg d g
  grind

theorem gapSq_eq (d g : Rat) :
    gapSq d g = 4 * (d * d + g * g) := rfl

theorem disc_sign_invariant (d g : Rat) :
    disc (-d) g = disc d g
      ∧ disc d (-g) = disc d g
      ∧ disc (-d) (-g) = disc d g := by
  unfold disc; refine ⟨?_, ?_, ?_⟩ <;> grind

theorem gapSq_sign_invariant (d g : Rat) :
    gapSq (-d) g = gapSq d g
      ∧ gapSq d (-g) = gapSq d g := by
  unfold gapSq
  have h := disc_sign_invariant d g
  refine ⟨?_, ?_⟩ <;> grind

theorem disc_swap (d g : Rat) :
    disc g d = disc d g := by
  unfold disc; grind

theorem gapSq_swap (d g : Rat) :
    gapSq g d = gapSq d g := by
  unfold gapSq; rw [disc_swap]

/-! ## Characteristic polynomial and eigenvalues -/

theorem charPoly_centred (m d g lam : Rat) :
    charPoly m d g lam
      = (lam - m) * (lam - m) - disc d g := by
  unfold charPoly level1 level2 disc; grind

/-- Main result: eigenvalues through the discriminant. For any declared root `s` with
`s * s = disc d g`, the characteristic polynomial factors as `(lam - (m + s)) *
(lam - (m - s))`, so its roots are exactly `m + s` and `m - s`, and no other value
is an eigenvalue. The centre `m` shifts both eigenvalues and nothing else.
-/
theorem eigenvalues_characterization
    {m d g s lam : Rat} (hs : s * s = disc d g) :
    charPoly m d g lam
        = (lam - eigPlus m s) * (lam - eigMinus m s)
      ∧ (charPoly m d g lam = 0
        ↔ lam = eigPlus m s ∨ lam = eigMinus m s) := by
  have hfact : charPoly m d g lam
      = (lam - eigPlus m s) * (lam - eigMinus m s) := by
    rw [charPoly_centred]
    unfold eigPlus eigMinus
    have h : disc d g = s * s := hs.symm
    grind
  refine ⟨hfact, ?_⟩
  rw [hfact]
  constructor
  · intro h
    have h2 : lam - eigPlus m s = 0
        ∨ lam - eigMinus m s = 0 := by grind
    cases h2 with
    | inl h3 => exact Or.inl (by grind)
    | inr h3 => exact Or.inr (by grind)
  · intro h
    cases h with
    | inl h3 => rw [h3]; grind
    | inr h3 => rw [h3]; grind

theorem eigPlus_is_root {m d g s : Rat}
    (hs : s * s = disc d g) :
    charPoly m d g (eigPlus m s) = 0 :=
  (eigenvalues_characterization hs).2.mpr (Or.inl rfl)

theorem eigMinus_is_root {m d g s : Rat}
    (hs : s * s = disc d g) :
    charPoly m d g (eigMinus m s) = 0 :=
  (eigenvalues_characterization hs).2.mpr (Or.inr rfl)

theorem eig_splitting (m s : Rat) :
    eigPlus m s - eigMinus m s = 2 * s := by
  unfold eigPlus eigMinus; grind

theorem eig_splitting_sq {m d g s : Rat}
    (hs : s * s = disc d g) :
    (eigPlus m s - eigMinus m s)
        * (eigPlus m s - eigMinus m s)
      = gapSq d g := by
  rw [eig_splitting]
  unfold gapSq
  have h : disc d g = s * s := hs.symm
  grind

/-- Main result: trace and product. The eigenvalues sum to twice the centre (the
trace, also the sum of bare levels) and multiply to `m * m - disc d g` (the
determinant). Coupling lowers the product by exactly `g * g` against the uncoupled
product of bare levels.
-/
theorem trace_and_product (m d s : Rat) :
    eigPlus m s + eigMinus m s = 2 * m
      ∧ eigPlus m s * eigMinus m s
        = m * m - s * s
      ∧ level1 m d * level2 m d = m * m - d * d := by
  unfold eigPlus eigMinus level1 level2
  refine ⟨?_, ?_, ?_⟩ <;> grind

theorem eig_product_disc {m d g s : Rat}
    (hs : s * s = disc d g) :
    eigPlus m s * eigMinus m s
      = m * m - disc d g := by
  have h := (trace_and_product m d s).2.1
  rw [hs] at h; exact h

theorem eig_midpoint (m s : Rat) :
    (eigPlus m s + eigMinus m s) / 2 = m := by
  unfold eigPlus eigMinus; grind

theorem centre_translation (m t d g s : Rat) :
    eigPlus (m + t) s = eigPlus m s + t
      ∧ eigMinus (m + t) s = eigMinus m s + t
      ∧ charPoly (m + t) d g (eigPlus m s + t)
        = charPoly m d g (eigPlus m s) := by
  unfold eigPlus eigMinus
  refine ⟨?_, ?_, ?_⟩
  · grind
  · grind
  · rw [charPoly_centred, charPoly_centred]; grind

theorem disc_scale (k d g : Rat) :
    disc (k * d) (k * g) = (k * k) * disc d g := by
  unfold disc; grind

theorem gapSq_scale (k d g : Rat) :
    gapSq (k * d) (k * g) = (k * k) * gapSq d g := by
  unfold gapSq; rw [disc_scale]; grind

theorem root_unique_up_to_sign {d g s t : Rat}
    (hs : s * s = disc d g) (ht : t * t = disc d g) :
    s = t ∨ s = -t :=
  eq_or_eq_neg_of_sq_eq (by rw [hs, ht])

theorem root_unique_nonneg {d g s t : Rat}
    (hs : s * s = disc d g) (ht : t * t = disc d g)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) : s = t := by
  cases root_unique_up_to_sign hs ht with
  | inl h => exact h
  | inr h => grind

end

end LeanPool.TwoCarrierMixing
