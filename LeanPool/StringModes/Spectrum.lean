/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.StringModes.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Spectrum laws: phononic, free-particle, Bogoliubov, string comparison

Declared model only, continuing `Basic`. Three declared spacing
laws are compared exactly:

* phononic (long wavelength): mass proportional to `n`, so
  mass-squared proportional to `n^2`, second difference constant
  and positive;
* free-particle (short wavelength): frequency proportional to
  `n^2`, mass proportional to `n^2`, mass-squared proportional
  to `n^4`;
* string comparison: mass-squared proportional to `N - 1`, first
  difference constant, second difference zero.

The headline is a three-point discrimination theorem: the phononic
mass-squared law and the string mass-squared law cannot agree at
three consecutive levels, for any choice of declared coefficients.
That is the exact content of the paper's "M proportional to n, not
M^2 proportional to N" claim, with both laws declared. It does not
show which law nature uses.

The Bogoliubov dispersion `omega^2 = c^2 k^2 + (d k^2)^2` is also
declared, with `d` the declared short-wavelength coefficient
(the paper's `hbar / (2m)`). The crossover where the two terms are
equal is characterized exactly: phononic term dominates iff
`d * k <= c` (for nonnegative quantities).
-/

namespace LeanPool.StringModes

public section

/-- Declared free-particle mode frequency: proportional to `n^2`,
`freeFreq a L n = a * n^2 / L^2` with declared coefficient `a`
(the paper's `hbar * (2 pi)^2 / (2m)` in scaled units). -/
@[expose] def freeFreq (a L n : Rat) : Rat := a * (n * n) / (L * L)

/-- Declared Bogoliubov frequency-squared at wavenumber `k`:
`c^2 k^2 + (d k^2)^2`, with declared speed `c` and declared
short-wavelength coefficient `d`. -/
@[expose] def bogoliubovSq (c d k : Rat) : Rat :=
  (c * k) * (c * k) + (d * (k * k)) * (d * (k * k))

/-- Phononic mass-squared second difference is the constant
`2 * (h w / (c L))^2`: the quadratic law curves upward by the
same amount at every level. -/
theorem phononic_massSq_second_diff {h w c L n : Rat}
    (hc : 0 < c) :
    (modeMass h w c L (n + 2) * modeMass h w c L (n + 2)
      - modeMass h w c L (n + 1) * modeMass h w c L (n + 1))
    - (modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
      - modeMass h w c L n * modeMass h w c L n)
    = 2 * ((h * w / (c * L)) * (h * w / (c * L))) := by
  rw [modeMass_linear hc, modeMass_linear hc,
    modeMass_linear hc]; ring

theorem phononic_massSq_second_diff_pos {h w c L n : Rat}
    (hh : 0 < h) (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) :
    0 < (modeMass h w c L (n + 2) * modeMass h w c L (n + 2)
      - modeMass h w c L (n + 1) * modeMass h w c L (n + 1))
    - (modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
      - modeMass h w c L n * modeMass h w c L n) := by
  rw [phononic_massSq_second_diff hc]
  have hne : h * w / (c * L) ≠ 0 :=
    div_ne_zero (mul_ne_zero (ne_of_gt hh) (ne_of_gt hw))
      (mul_ne_zero (ne_of_gt hc) (ne_of_gt hL))
  positivity

/-- String comparison mass-squared second difference is zero:
the linear law does not curve. -/
theorem string_massSq_second_diff (s N : Rat) :
    (stringMassSq s (N + 2) - stringMassSq s (N + 1))
    - (stringMassSq s (N + 1) - stringMassSq s N) = 0 := by
  unfold stringMassSq; ring

/-- Three-point discrimination: the declared phononic
mass-squared spectrum cannot coincide with the declared string
mass-squared spectrum at three consecutive levels, whatever
positive coefficients are declared. Two levels can always be
fitted; the third is the falsifier. -/
theorem three_point_discrimination {h w c L s n : Rat}
    (hh : 0 < h) (hw : 0 < w) (hc : 0 < c) (hL : 0 < L)
    (e₀ : modeMass h w c L n * modeMass h w c L n
      = stringMassSq s n)
    (e₁ : modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
      = stringMassSq s (n + 1))
    (e₂ : modeMass h w c L (n + 2) * modeMass h w c L (n + 2)
      = stringMassSq s (n + 2)) : False := by
  have hpos := phononic_massSq_second_diff_pos (n := n) hh hw hc hL
  rw [e₀, e₁, e₂, string_massSq_second_diff] at hpos
  exact lt_irrefl 0 hpos

/-- Contrapositive reading: if a measured mass-squared tower
matches the string law at three consecutive levels, it is not
the declared phononic tower; and conversely. -/
theorem not_phononic_of_string_three {h w c L s n : Rat}
    (hh : 0 < h) (hw : 0 < w) (hc : 0 < c) (hL : 0 < L)
    (e₁ : modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
      = stringMassSq s (n + 1))
    (e₂ : modeMass h w c L (n + 2) * modeMass h w c L (n + 2)
      = stringMassSq s (n + 2)) :
    modeMass h w c L n * modeMass h w c L n
      ≠ stringMassSq s n := by
  intro e₀
  exact three_point_discrimination hh hw hc hL e₀ e₁ e₂

theorem phononic_massSq_spacing_grows {h w c L n : Rat}
    (hh : 0 < h) (hw : 0 < w) (hc : 0 < c) (hL : 0 < L) :
    modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
      - modeMass h w c L n * modeMass h w c L n
    < modeMass h w c L (n + 2) * modeMass h w c L (n + 2)
      - modeMass h w c L (n + 1) * modeMass h w c L (n + 1) := by
  have hpos := phononic_massSq_second_diff_pos (n := n) hh hw hc hL
  linarith

theorem phononic_massSq_spacing_formula {h w c L n : Rat}
    (hc : 0 < c) :
    modeMass h w c L (n + 1) * modeMass h w c L (n + 1)
      - modeMass h w c L n * modeMass h w c L n
    = (h * w / (c * L)) * (h * w / (c * L)) * (2 * n + 1) := by
  rw [modeMass_linear hc, modeMass_linear hc]; ring

theorem freeFreq_ratio {a L n : Rat} (ha : 0 < a) (hL : 0 < L) :
    freeFreq a L n / freeFreq a L 1 = n * n := by
  unfold freeFreq
  field_simp

theorem freeFreq_two_ratio {a L : Rat} (ha : 0 < a) (hL : 0 < L) :
    freeFreq a L 2 / freeFreq a L 1 = 4 := by
  have h := freeFreq_ratio (n := 2) ha hL
  norm_num at h ⊢; exact h

theorem freeFreq_pos {a L n : Rat} (ha : 0 < a) (hL : 0 < L)
    (hn : 0 < n) : 0 < freeFreq a L n := by
  unfold freeFreq; positivity

theorem freeFreq_spacing (a L n : Rat) :
    freeFreq a L (n + 1) - freeFreq a L n
      = a * (2 * n + 1) / (L * L) := by
  unfold freeFreq; ring

theorem freeFreq_spacing_grows {a L n : Rat} (ha : 0 < a)
    (hL : 0 < L) :
    freeFreq a L (n + 1) - freeFreq a L n
      < freeFreq a L (n + 2) - freeFreq a L (n + 1) := by
  have hpos : (0 : Rat) < a * 2 / (L * L) := by positivity
  have hdiff : (freeFreq a L (n + 2) - freeFreq a L (n + 1))
      - (freeFreq a L (n + 1) - freeFreq a L n)
      = a * 2 / (L * L) := by
    unfold freeFreq; ring
  linarith

theorem freeFreq_length_scaling {a L n t : Rat} (ht : t ≠ 0) :
    freeFreq a (t * L) n = freeFreq a L n / (t * t) := by
  unfold freeFreq; field_simp

theorem bogoliubovSq_nonneg (c d k : Rat) :
    0 ≤ bogoliubovSq c d k := by
  unfold bogoliubovSq
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

theorem bogoliubovSq_pos {c d k : Rat} (hc : 0 < c)
    (hk : 0 < k) : 0 < bogoliubovSq c d k := by
  unfold bogoliubovSq
  have h1 : 0 < (c * k) * (c * k) :=
    mul_pos (mul_pos hc hk) (mul_pos hc hk)
  have h2 : 0 ≤ (d * (k * k)) * (d * (k * k)) :=
    mul_self_nonneg _
  linarith

theorem bogoliubovSq_zero_k (c d : Rat) :
    bogoliubovSq c d 0 = 0 := by
  unfold bogoliubovSq; ring

/-- Crossover characterization: the phononic term dominates the
declared Bogoliubov sum exactly when `d * k <= c` (nonnegative
quantities). The crossover wavenumber is `k = c / d`. -/
theorem phononic_dominates_iff {c d k : Rat} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hk : 0 ≤ k) :
    (d * (k * k)) * (d * (k * k)) ≤ (c * k) * (c * k)
      ↔ d * k ≤ c ∨ k = 0 := by
  constructor
  · intro h
    by_cases hk0 : k = 0
    · exact Or.inr hk0
    · left
      have hkpos : 0 < k := lt_of_le_of_ne hk (Ne.symm hk0)
      have hsq : (d * (k * k)) ^ 2 ≤ (c * k) ^ 2 := by
        rw [pow_two, pow_two]; exact h
      have habs : |d * (k * k)| ≤ c * k :=
        abs_le_of_sq_le_sq hsq (mul_nonneg hc hk)
      have hle : d * (k * k) ≤ c * k :=
        le_trans (le_abs_self _) habs
      have hle2 : (d * k) * k ≤ c * k := by
        have heq : (d * k) * k = d * (k * k) := by ring
        rw [heq]; exact hle
      exact le_of_mul_le_mul_right hle2 hkpos
  · intro h
    rcases h with h | h
    · have hdk : 0 ≤ d * k := mul_nonneg hd hk
      nlinarith [h, hdk, hc, hk, sq_nonneg k,
        mul_nonneg (sub_nonneg.mpr h) (add_nonneg hc hdk)]
    · rw [h]; ring_nf; positivity

theorem crossover_equality {c d : Rat} (hd : d ≠ 0) :
    (d * ((c / d) * (c / d))) * (d * ((c / d) * (c / d)))
      = (c * (c / d)) * (c * (c / d)) := by
  field_simp

theorem bogoliubovSq_at_crossover {c d : Rat} (hd : d ≠ 0) :
    bogoliubovSq c d (c / d)
      = 2 * ((c * (c / d)) * (c * (c / d))) := by
  unfold bogoliubovSq
  rw [crossover_equality hd]; ring

theorem bogoliubovSq_phononic_bound {c d k : Rat} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (h : d * k ≤ c) :
    bogoliubovSq c d k ≤ 2 * ((c * k) * (c * k)) := by
  unfold bogoliubovSq
  have hdom := (phononic_dominates_iff hc hd hk).mpr (Or.inl h)
  linarith

theorem bogoliubovSq_free_bound {c d k : Rat} (hc : 0 ≤ c)
    (hd : 0 ≤ d) (hk : 0 ≤ k) (h : c ≤ d * k) :
    bogoliubovSq c d k
      ≤ 2 * ((d * (k * k)) * (d * (k * k))) := by
  unfold bogoliubovSq
  have hdk : 0 ≤ d * k := mul_nonneg hd hk
  have hdom : (c * k) * (c * k)
      ≤ (d * (k * k)) * (d * (k * k)) := by
    nlinarith [h, hdk, hc, hk, sq_nonneg k,
      mul_nonneg (sub_nonneg.mpr h) (add_nonneg hdk hc)]
  linarith

theorem bogoliubovSq_lower_phononic (c d k : Rat) :
    (c * k) * (c * k) ≤ bogoliubovSq c d k := by
  unfold bogoliubovSq
  have : 0 ≤ (d * (k * k)) * (d * (k * k)) :=
    mul_self_nonneg _
  linarith

theorem bogoliubovSq_lower_free (c d k : Rat) :
    (d * (k * k)) * (d * (k * k)) ≤ bogoliubovSq c d k := by
  unfold bogoliubovSq
  have : 0 ≤ (c * k) * (c * k) := mul_self_nonneg _
  linarith

/-- Mode-number crossover: with declared wavenumber
`k_n = w * n / L`, the phononic regime condition `d * k_n <= c`
is exactly a bound on mode number, `n <= c * L / (d * w)`.
Above that mode number the declared spectrum bends toward the
free-particle law; below it, the linear law holds within the
factor-two Bogoliubov bound above. -/
theorem phononic_mode_bound {c d w L n : Rat} (hd : 0 < d)
    (hw : 0 < w) (hL : 0 < L) :
    d * (w * n / L) ≤ c ↔ n ≤ c * L / (d * w) := by
  constructor
  · intro h
    have h' : d * (w * n) ≤ c * L := by
      have heq : d * (w * n / L) = (d * (w * n)) / L := by ring
      rw [heq] at h
      exact (div_le_iff₀ hL).mp h
    rw [le_div_iff₀ (mul_pos hd hw)]
    have heq : n * (d * w) = d * (w * n) := by ring
    rw [heq]; exact h'
  · intro h
    have h' : n * (d * w) ≤ c * L :=
      (le_div_iff₀ (mul_pos hd hw)).mp h
    have heq : d * (w * n / L) = (d * (w * n)) / L := by ring
    rw [heq, div_le_iff₀ hL]
    have heq2 : d * (w * n) = n * (d * w) := by ring
    rw [heq2]; exact h'

end

end LeanPool.StringModes
