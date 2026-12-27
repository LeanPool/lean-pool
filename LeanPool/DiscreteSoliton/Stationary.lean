/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DiscreteSoliton.Basic

/-!
# Rational stationary dimer and trimer branches

The symmetric and antisymmetric dimer equations determine their squared
amplitude parameters. A positive parameter can be realized by a rational
amplitude exactly when it has the required rational square root.
The asymmetric branch requires square witnesses for both the sum and
difference of the two amplitudes. The inequality mu > 2*C is necessary
in the stated focusing regime. The trimer equations also constrain the
ratio of its centre and end amplitudes.
-/

namespace LeanPool.DiscreteSoliton

public section

/-! ## Symmetric and antisymmetric dimer branches -/

theorem sym_relation {C gamma mu A : Rat}
    (hA : A ≠ 0) (h : dimerEq C gamma mu A A) :
    gamma * sq A = mu + C := by
  obtain ⟨h1, -⟩ := h
  unfold cube at h1
  unfold sq
  have h : A * (gamma * (A * A) - (mu + C)) = 0 := by
    grind
  rw [Rat.mul_eq_zero] at h
  grind

theorem sym_of_relation {C gamma mu A : Rat}
    (h : gamma * sq A = mu + C) :
    dimerEq C gamma mu A A := by
  unfold sq at h
  unfold dimerEq cube
  constructor <;> grind

theorem anti_relation {C gamma mu A : Rat}
    (hA : A ≠ 0) (h : dimerEq C gamma mu A (-A)) :
    gamma * sq A = mu - C := by
  obtain ⟨h1, -⟩ := h
  unfold cube at h1
  unfold sq
  have h : A * (gamma * (A * A) - (mu - C)) = 0 := by
    grind
  rw [Rat.mul_eq_zero] at h
  grind

theorem anti_of_relation {C gamma mu A : Rat}
    (h : gamma * sq A = mu - C) :
    dimerEq C gamma mu A (-A) := by
  unfold sq at h
  unfold dimerEq cube
  constructor <;> grind

/-- Main: amplitude-width relation of the symmetric
dimer branch. Nonzero amplitude forces
`gamma * A^2 = mu + C`, hence the squared amplitude
is exactly `symSq C gamma mu = (mu + C) / gamma`
when `gamma` is nonzero, and conversely any
amplitude with that squared amplitude solves the
dimer equation. Width enters through `C`: at fixed
`mu` and `gamma`, stronger coupling is larger
squared amplitude on this branch, in the exact
proportion `gamma * (s2 - s1) = C2 - C1`. -/
theorem amplitude_width_sym {C gamma mu A : Rat}
    (hA : A ≠ 0) (hgamma : gamma ≠ 0)
    (h : dimerEq C gamma mu A A) :
    gamma * sq A = mu + C
      ∧ sq A = symSq C gamma mu
      ∧ (∀ C2 s2 : Rat, gamma * s2 = mu + C2 ->
          gamma * (s2 - sq A) = C2 - C) := by
  have hrel := sym_relation hA h
  refine ⟨hrel, ?_, ?_⟩
  · unfold symSq
    grind
  · intro C2 s2 hs2
    grind

theorem amplitude_width_sym_converse
    {C gamma mu A : Rat}
    (h : sq A = symSq C gamma mu)
    (hgamma : gamma ≠ 0) :
    dimerEq C gamma mu A A := by
  apply sym_of_relation
  unfold symSq at h
  grind

/-- A nonzero symmetric rational profile exists exactly when the branch
parameter has a nonzero rational square root. -/
theorem rational_symmetric_dimer_iff {C gamma mu : Rat} (hgamma : gamma ≠ 0) :
    (∃ A : Rat, A ≠ 0 ∧ dimerEq C gamma mu A A) ↔
      ∃ A : Rat, A ≠ 0 ∧ sq A = symSq C gamma mu := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, (amplitude_width_sym hA hgamma h).2.1⟩
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, amplitude_width_sym_converse h hgamma⟩

/-- Main: antisymmetric branch and branch splitting.
Nonzero antisymmetric amplitude forces
`gamma * A^2 = mu - C`; at the same amplitude the
antisymmetric frequency exceeds the symmetric
frequency by exactly `2 * C`, so for `C > 0` the
in-phase branch is the lower-frequency (wider,
bond-centred) one and the out-of-phase branch is
pushed up by twice the coupling. -/
theorem antisym_branch {C gamma mu A : Rat}
    (hA : A ≠ 0) (h : dimerEq C gamma mu A (-A)) :
    gamma * sq A = mu - C
      ∧ (∀ muS : Rat, gamma * sq A = muS + C ->
          mu - muS = 2 * C)
      ∧ (0 < C -> ∀ muS : Rat,
          gamma * sq A = muS + C -> muS < mu) := by
  have hrel := anti_relation hA h
  refine ⟨hrel, ?_, ?_⟩
  · intro muS hs; grind
  · intro hC muS hs; grind

theorem sym_anti_sq_gap {C gamma mu : Rat}
    (hgamma : gamma ≠ 0) :
    gamma * (symSq C gamma mu - antiSq C gamma mu)
      = 2 * C := by
  unfold symSq antiSq
  grind

theorem sym_sq_sub_site {C gamma mu : Rat}
    (hgamma : gamma ≠ 0) :
    gamma * (symSq C gamma mu - siteSq gamma mu)
      = C := by
  unfold symSq siteSq
  grind

/-! ## Existence regimes: focusing versus defocusing

The sign test characterizes existence of a positive
squared amplitude satisfying the branch relation.
That is a pure sign condition, proved as an iff, so
the obstructed regimes are obstructed for every
amplitude, not merely unfitted. -/

theorem pos_sq_amplitude_iff {gamma t : Rat}
    (hgamma : gamma ≠ 0) :
    (∃ s : Rat, 0 < s ∧ gamma * s = t)
      ↔ (0 < gamma ∧ 0 < t)
        ∨ (gamma < 0 ∧ t < 0) := by
  constructor
  · rintro ⟨s, hs, h⟩
    by_cases hg : 0 < gamma
    · left
      refine ⟨hg, ?_⟩
      have := Rat.mul_pos hg hs
      grind
    · right
      have hg2 : gamma < 0 := by grind
      refine ⟨hg2, ?_⟩
      have := mul_neg_of_neg_of_pos hg2 hs
      grind
  · rintro (⟨hg, ht⟩ | ⟨hg, ht⟩)
    · refine ⟨t / gamma, div_pos_of_pos_of_pos ht hg, ?_⟩
      have hne : gamma ≠ 0 := by grind
      grind
    · refine ⟨t / gamma, ?_, ?_⟩
      · have e : t / gamma = (-t) / (-gamma) := by grind
        rw [e]
        exact div_pos_of_pos_of_pos (by grind) (by grind)
      · have hne : gamma ≠ 0 := by grind
        grind

/-- The symmetric branch has a positive squared-amplitude parameter iff `gamma` and `mu + C` share a
strict sign. In particular focusing needs
`mu > -C`, and defocusing with `mu + C >= 0` is
obstructed for every amplitude: the defocusing
obstruction. The antisymmetric branch is the same
statement shifted by `2 * C`. -/
theorem focusing_existence_regime {C gamma mu : Rat}
    (hgamma : gamma ≠ 0) :
    (∃ s : Rat, 0 < s ∧ gamma * s = mu + C)
      ↔ (0 < gamma ∧ -C < mu)
        ∨ (gamma < 0 ∧ mu < -C) := by
  have h := pos_sq_amplitude_iff hgamma
    (t := mu + C)
  constructor
  · intro hs
    rw [h] at hs
    rcases hs with ⟨hg, ht⟩ | ⟨hg, ht⟩
    · left; constructor <;> grind
    · right; constructor <;> grind
  · intro hs
    rw [h]
    rcases hs with ⟨hg, ht⟩ | ⟨hg, ht⟩
    · left; constructor <;> grind
    · right; constructor <;> grind

theorem defocusing_obstruction {C gamma mu A : Rat}
    (hgamma : gamma < 0) (hmu : -C ≤ mu)
    (h : dimerEq C gamma mu A A) : A = 0 := by
  by_cases hA : A = 0
  · exact hA
  · exfalso
    have hrel := sym_relation hA h
    have hpos := sq_pos_of_ne hA
    have hneg := mul_neg_of_neg_of_pos hgamma hpos
    grind

theorem focusing_below_band_obstruction
    {C gamma mu A : Rat}
    (hgamma : 0 < gamma) (hmu : mu ≤ -C)
    (h : dimerEq C gamma mu A A) : A = 0 := by
  by_cases hA : A = 0
  · exact hA
  · exfalso
    have hrel := sym_relation hA h
    have hpos := sq_pos_of_ne hA
    have hpos2 := Rat.mul_pos hgamma hpos
    grind

theorem anti_existence_regime {C gamma mu : Rat}
    (hgamma : gamma ≠ 0) :
    (∃ s : Rat, 0 < s ∧ gamma * s = mu - C)
      ↔ (0 < gamma ∧ C < mu)
        ∨ (gamma < 0 ∧ mu < C) := by
  have h := pos_sq_amplitude_iff hgamma
    (t := mu - C)
  constructor
  · intro hs
    rw [h] at hs
    rcases hs with ⟨hg, ht⟩ | ⟨hg, ht⟩
    · left; constructor <;> grind
    · right; constructor <;> grind
  · intro hs
    rw [h]
    rcases hs with ⟨hg, ht⟩ | ⟨hg, ht⟩
    · left; constructor <;> grind
    · right; constructor <;> grind

/-- Linear limit: with `gamma = 0` a nonzero
symmetric dimer profile forces `mu = -C` exactly,
the band-edge frequency, and amplitude is then
free. Nonlinearity is what ties amplitude to
frequency; without it there is no amplitude-width
relation to fit. -/
theorem linear_dimer_amplitude_free
    {C mu A : Rat} (hA : A ≠ 0)
    (h : dimerEq C 0 mu A A) : mu = -C := by
  obtain ⟨h1, -⟩ := h
  unfold cube at h1
  have h : A * (mu + C) = 0 := by grind
  rw [Rat.mul_eq_zero] at h
  grind

theorem linear_dimer_of_band_edge {C A : Rat} :
    dimerEq C 0 (-C) A A := by
  unfold dimerEq cube
  constructor <;> grind

/-! ## Asymmetric dimer: complete characterization

Subtracting and adding the two dimer equations
factors exactly. An asymmetric solution with
`u + v ≠ 0` satisfies `gamma * u * v = -C` and
`gamma * (u^2 + v^2) = mu`: norm is fixed by `mu`
alone, product by `C` alone. The pitchfork
threshold `mu > 2 * C` in the focusing regime is
then the positivity of `(u + v)^2`. -/

/-- Main: asymmetric dimer characterization. If
`u ≠ v` and `u + v ≠ 0` solve the dimer equation,
then `gamma * (u * v) = -C`,
`gamma * (u^2 + v^2) = mu`,
`gamma * (u - v)^2 = mu + 2 * C`, and
`gamma * (u + v)^2 = mu - 2 * C`. In the focusing
regime with `C > 0` this forces `u * v < 0`,
`mu > 0`, and the pitchfork threshold `mu > 2 * C`:
no asymmetric dimer soliton exists at or below
twice the coupling. -/
theorem asymmetric_dimer_characterization
    {C gamma mu u v : Rat}
    (huv : u ≠ v) (hsum : u + v ≠ 0)
    (h : dimerEq C gamma mu u v) :
    gamma * (u * v) = -C
      ∧ gamma * (sq u + sq v) = mu
      ∧ gamma * sq (u - v) = mu + 2 * C
      ∧ gamma * sq (u + v) = mu - 2 * C
      ∧ (0 < C -> 0 < gamma ->
          u * v < 0 ∧ 0 < mu ∧ 2 * C < mu) := by
  obtain ⟨h1, h2⟩ := h
  unfold cube at h1 h2
  have hdiff : (u - v)
      * (mu - C - gamma * (u * u + u * v + v * v))
      = 0 := by grind
  rw [Rat.mul_eq_zero] at hdiff
  have hdiff2 : mu - C
      = gamma * (u * u + u * v + v * v) := by grind
  have hsum2 : (u + v)
      * (mu + C - gamma * (u * u - u * v + v * v))
      = 0 := by grind
  rw [Rat.mul_eq_zero] at hsum2
  have hsum3 : mu + C
      = gamma * (u * u - u * v + v * v) := by grind
  unfold sq
  refine ⟨by grind, by grind, by grind, by grind, ?_⟩
  intro hC hgamma
  have hprod : gamma * (u * v) = -C := by grind
  have hnorm : gamma * (u * u + v * v) = mu := by grind
  have hsq : gamma * ((u + v) * (u + v))
      = mu - 2 * C := by grind
  have hpos := sq_pos_of_ne hsum
  unfold sq at hpos
  have hpos2 := Rat.mul_pos hgamma hpos
  have hnormpos : 0 < u * u + v * v := by
    have h1 := sq_nonneg u
    have h2 := sq_nonneg v
    unfold sq at h1 h2
    by_cases hu : u = 0
    · subst hu
      have hv : v ≠ 0 := by grind
      have := sq_pos_of_ne hv
      unfold sq at this
      grind
    · have := sq_pos_of_ne hu
      unfold sq at this
      grind
  have hmupos := Rat.mul_pos hgamma hnormpos
  refine ⟨?_, by grind, by grind⟩
  by_cases hlt : u * v < 0
  · exact hlt
  · have hge : 0 ≤ u * v := by grind
    have := Rat.mul_nonneg (Rat.le_of_lt hgamma) hge
    grind

theorem asymmetric_norm_fixed {C gamma mu u v : Rat}
    (huv : u ≠ v) (hsum : u + v ≠ 0)
    (h : dimerEq C gamma mu u v) :
    normSq2 u v * gamma = mu := by
  have hchar := asymmetric_dimer_characterization
    huv hsum h
  unfold normSq2
  grind

/-- Product and norm identities yield the squares of the sum and difference. -/
theorem asymmetric_factored_relations
    {C gamma mu u v : Rat}
    (hprod : gamma * (u * v) = -C)
    (hnorm : gamma * (sq u + sq v) = mu) :
    gamma * sq (u - v) = mu + 2 * C
      ∧ gamma * sq (u + v) = mu - 2 * C := by
  unfold sq at hnorm ⊢
  constructor <;> grind

/-- Both rational square witnesses are needed to realize the asymmetric
branch. The sum and difference reconstruct the two site amplitudes. -/
theorem rational_asymmetric_dimer_iff {C gamma mu : Rat} :
    (∃ u v : Rat, u ≠ v ∧ u + v ≠ 0 ∧ dimerEq C gamma mu u v) ↔
      ∃ s d : Rat, s ≠ 0 ∧ d ≠ 0 ∧
        gamma * sq s = mu - 2 * C ∧ gamma * sq d = mu + 2 * C := by
  constructor
  · rintro ⟨u, v, huv, hsum, h⟩
    have relations := asymmetric_dimer_characterization huv hsum h
    exact ⟨u + v, u - v, hsum, by grind, relations.2.2.2.1, relations.2.2.1⟩
  · rintro ⟨s, d, hs, hd, hSquareSum, hSquareDifference⟩
    let u := (s + d) / 2
    let v := (s - d) / 2
    have hSum : u + v = s := by dsimp [u, v]; grind
    have hDifference : u - v = d := by dsimp [u, v]; grind
    have hSumSquare : gamma * sq (u + v) = mu - 2 * C := by
      rw [hSum]
      exact hSquareSum
    have hDifferenceSquare : gamma * sq (u - v) = mu + 2 * C := by
      rw [hDifference]
      exact hSquareDifference
    unfold sq at hSumSquare hDifferenceSquare
    have hProduct : gamma * (u * v) = -C := by grind
    have hNorm : gamma * (u * u + v * v) = mu := by grind
    refine ⟨u, v, by grind, by grind, ?_⟩
    unfold dimerEq cube
    rw [← hNorm, ← hProduct]
    constructor <;> grind

/-! ## Trimer width ratio

Symmetric trimer `(a, b, a)`, centre-to-end ratio
`k = b / a`. Eliminating `mu` gives
`C * (2 - k^2) = gamma * a^2 * k * (k^2 - 1)`:
the ratio is not free, and its regime relative to
`1` and to `sqrt 2` (carried as `k^2` versus `2`)
is fixed by the sign of `gamma`. A flat trimer
`k = 1` forces `C = 0`; a centre-peaked focusing
trimer has `1 < k^2 < 2` when `k > 0`. -/

theorem trimer_ratio_relation {C gamma mu a b k : Rat}
    (ha : a ≠ 0) (hk : b = k * a)
    (h : trimerEq C gamma mu a b) :
    C * (2 - sq k)
      = gamma * sq a * k * (sq k - 1) := by
  obtain ⟨h1, h2⟩ := h
  subst hk
  unfold cube at h1 h2
  unfold sq
  have h : a * (C * (2 - k * k)
      - gamma * (a * a) * k * (k * k - 1)) = 0 := by
    grind
  rw [Rat.mul_eq_zero] at h
  grind

theorem trimer_flat_forces_zero_coupling
    {C gamma mu a : Rat} (ha : a ≠ 0)
    (h : trimerEq C gamma mu a a) : C = 0 := by
  have hrel := trimer_ratio_relation ha
    (k := 1) (by grind) h
  unfold sq at hrel
  grind

theorem trimer_centre_peaked_regime
    {C gamma a k : Rat}
    (hC : 0 < C) (hgamma : 0 < gamma)
    (ha : a ≠ 0) (hk : 0 < k)
    (hrel : C * (2 - sq k)
      = gamma * sq a * k * (sq k - 1)) :
    (1 < sq k -> sq k < 2)
      ∧ (sq k < 1 -> 2 < sq k -> False)
      ∧ sq k ≠ 1 := by
  have hapos := sq_pos_of_ne ha
  have hrhs_sign : 0 < gamma * sq a * k
      ∨ gamma * sq a * k = 0 := by
    left
    exact Rat.mul_pos (Rat.mul_pos hgamma hapos) hk
  refine ⟨?_, ?_, ?_⟩
  · intro hk1
    by_cases hlt : sq k < 2
    · exact hlt
    · exfalso
      have hleft0 := mul_nonpos_of_nonpos_of_nonneg
        (show 2 - sq k ≤ 0 by grind) (Rat.le_of_lt hC)
      have hleft : C * (2 - sq k) ≤ 0 := by grind
      have hright : 0 < gamma * sq a * k * (sq k - 1) := by
        apply Rat.mul_pos _ (by grind)
        exact Rat.mul_pos (Rat.mul_pos hgamma hapos) hk
      grind
  · intro _ h2
    grind
  · intro hk1
    rw [hk1] at hrel
    unfold sq at hrel
    grind

theorem trimer_end_relation {C gamma mu a b : Rat}
    (ha : a ≠ 0) (h : trimerEq C gamma mu a b) :
    mu = -C * (b / a) + gamma * sq a := by
  obtain ⟨h1, -⟩ := h
  unfold cube at h1
  unfold sq
  grind

theorem trimer_centre_relation {C gamma mu a b : Rat}
    (hb : b ≠ 0) (h : trimerEq C gamma mu a b) :
    mu = -C * ((a + a) / b) + gamma * sq b := by
  obtain ⟨-, h2⟩ := h
  unfold cube at h2
  unfold sq
  grind

/-- Width reading of the trimer: centre amplitude
above end amplitude (`sq a < sq b`) with focusing
nonlinearity forces the centre frequency relation
to sit above the end relation by exactly
`gamma * (sq b - sq a)`, the amount the extra
neighbour hopping must supply. -/
theorem trimer_width_frequency_gap
    {C gamma mu a b : Rat}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : trimerEq C gamma mu a b) :
    gamma * (sq b - sq a)
      = C * ((a + a) / b - b / a) := by
  have h1 := trimer_end_relation ha h
  have h2 := trimer_centre_relation hb h
  grind

end

end LeanPool.DiscreteSoliton
