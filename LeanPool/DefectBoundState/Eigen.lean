/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.DefectBoundState.Basic

/-!
# Defect bound state: eigenvalue characterization

Candidate model only. Claims only what Lean proves.

The geometric ansatz `u n = A * r ^ n` reduces the bulk equation at
every site to one scalar equation, and the defect equation to another.
This module proves both reductions as if-and-only-if characterizations,
combines them into the bound mode characterization through the defect
relation `(t - s) * r^2 + d * r + t = 0`, and proves band exclusion: for
positive coupling `t`, a bound mode energy is never in the bulk band `[a
- 2t, a + 2t]`; a monotone decay `r > 0` puts it strictly below the band
and an alternating decay `r < 0` strictly above it. The band edges
themselves are exactly the non-decaying factors `r = 1` and `r = -1`.

Declared model inputs throughout: on-site term `a`, defect strength `d`,
boundary-row coefficient `s`, bulk coupling `t`. Nothing here derives them.
-/

namespace LeanPool.DefectBoundState

public section

theorem ansatz_zero (A r : Rat) :
    ansatz A r 0 = A := by
  unfold ansatz; grind

theorem ansatz_one (A r : Rat) :
    ansatz A r 1 = A * r := by
  unfold ansatz; grind

theorem ansatz_succ (A r : Rat) (n : Nat) :
    ansatz A r (n + 1) = r * ansatz A r n := by
  unfold ansatz
  rw [Rat.pow_succ]
  grind

/-- Constant ratio: each amplitude is exactly `r`
times the previous one. A measured profile whose
successive ratios differ is not this ansatz, at any
parameters; `Falsification` uses this as a kill
criterion. -/
theorem ansatz_ratio (A r : Rat) (n : Nat) :
    ansatz A r (n + 1) = r * ansatz A r n :=
  ansatz_succ A r n

theorem ansatz_ne_zero {A r : Rat}
    (hA : A ≠ 0) (hr : r ≠ 0) (n : Nat) :
    ansatz A r n ≠ 0 := by
  unfold ansatz
  have hpow : r ^ n ≠ 0 := by
    induction n with
    | zero => grind
    | succ k ih =>
      rw [Rat.pow_succ]
      intro h
      rcases (by grind : r ^ k = 0 ∨ r = 0) with h1 | h1
      · exact ih h1
      · exact hr h1
  intro h
  rcases (by grind : A = 0 ∨ r ^ n = 0) with h1 | h1
  · exact hA h1
  · exact hpow h1

/-- Squared amplitude factorizes: site `n` carries
`A^2 * (r^2)^n` of squared amplitude, a geometric
profile with ratio `q = r * r`. Every energy and
localization sum is a sum of these terms. -/
theorem ansatz_sq (A r : Rat) (n : Nat) :
    ansatz A r n * ansatz A r n
      = (A * A) * (r * r) ^ n := by
  unfold ansatz
  rw [mul_pow_rat]
  grind

theorem ansatz_sign_flip {A r : Rat} (n : Nat) :
    ansatz A r (n + 1) + (-r) * ansatz A r n = 0 := by
  rw [ansatz_succ]
  grind

/-- Alternating regime sign: if `r < 0` consecutive
amplitudes have opposite signs (or vanish), the
signature of a repulsive defect mode above the
band. -/
theorem ansatz_alternating {A r : Rat}
    (hr : r < 0) (n : Nat) :
    ansatz A r (n + 1) * ansatz A r n ≤ 0 := by
  rw [ansatz_succ]
  have h := mul_nonpos_of_nonpos_of_nonneg
    (show r ≤ 0 by grind)
    (sq_nonneg (ansatz A r n))
  grind

theorem ansatz_monotone_sign {A r : Rat}
    (hr : 0 < r) (n : Nat) :
    0 ≤ ansatz A r (n + 1) * ansatz A r n := by
  rw [ansatz_succ]
  have h := Rat.mul_nonneg (show (0 : Rat) ≤ r by grind)
    (sq_nonneg (ansatz A r n))
  grind

/-! ## Bulk equation characterization -/

/-- Main: for nonzero amplitude and decay factor,
the bulk equation at every bulk site holds iff the
energy is the bulk energy `a - t * (r^2 + 1) / r`.
One scalar equation carries all infinitely many
bulk sites, because the ansatz ratio is constant. -/
theorem bulk_ansatz_iff :
    ∀ a t E A r : Rat, A ≠ 0 → r ≠ 0 →
      (bulkHolds a t E A r
        ↔ E = bulkEnergy a t r) := by
  intro a t E A r hA hr
  constructor
  · intro hbulk
    have h0 := hbulk 0
    unfold ansatz bulkEnergy at *
    grind
  · intro hE n
    unfold ansatz bulkEnergy at *
    have hpow : r ^ (n + 2) = r ^ n * (r * r) := by
      grind
    have hpow1 : r ^ (n + 1) = r ^ n * r := by grind
    rw [hpow, hpow1, hE]
    grind

theorem bulkEnergy_one (a t : Rat) :
    bulkEnergy a t 1 = a - 2 * t := by
  unfold bulkEnergy; grind

theorem bulkEnergy_neg_one (a t : Rat) :
    bulkEnergy a t (-1) = a + 2 * t := by
  unfold bulkEnergy; grind

/-- The lower band edge is attained only at the
non-decaying factor `r = 1`: if the bulk energy
equals `a - 2t` with `t ≠ 0` and `r ≠ 0`, then
`r = 1`, which is not a bound mode. -/
theorem bulkEnergy_eq_lower_iff {a t r : Rat}
    (ht : t ≠ 0) (hr : r ≠ 0) :
    bulkEnergy a t r = a - 2 * t ↔ r = 1 := by
  constructor
  · intro h
    unfold bulkEnergy at h
    have hsq : (r - 1) * (r - 1) = 0 := by grind
    rcases (by grind : r - 1 = 0 ∨ r - 1 = 0) with h1 | h1
    · grind
    · grind
  · intro h
    subst h
    exact bulkEnergy_one a t

theorem bulkEnergy_eq_upper_iff {a t r : Rat}
    (ht : t ≠ 0) (hr : r ≠ 0) :
    bulkEnergy a t r = a + 2 * t ↔ r = -1 := by
  constructor
  · intro h
    unfold bulkEnergy at h
    have hsq : (r + 1) * (r + 1) = 0 := by grind
    rcases (by grind : r + 1 = 0 ∨ r + 1 = 0) with h1 | h1
    · grind
    · grind
  · intro h
    subst h
    exact bulkEnergy_neg_one a t

/-- Monotone decay puts the bulk energy strictly
below the band: for `0 < r < 1` and `t > 0`,
`(r^2 + 1) / r > 2`, so `E < a - 2t`. -/
theorem bulkEnergy_lt_lower {a t r : Rat}
    (ht : 0 < t) (hr0 : 0 < r) (hr1 : r < 1) :
    bulkEnergy a t r < a - 2 * t := by
  unfold bulkEnergy
  have hfrac : 2 < (r * r + 1) / r := by
    rw [Rat.lt_div_iff hr0]
    have hsq := sq_pos_of_ne
      (show r - 1 ≠ 0 by grind)
    grind
  have hmul := Rat.mul_lt_mul_of_pos_left hfrac ht
  grind

/-- Alternating decay puts the bulk energy strictly
above the band: for `-1 < r < 0` and `t > 0`,
`(r^2 + 1) / r < -2`, so `E > a + 2t`. -/
theorem bulkEnergy_gt_upper {a t r : Rat}
    (ht : 0 < t) (hr0 : -1 < r) (hr1 : r < 0) :
    a + 2 * t < bulkEnergy a t r := by
  unfold bulkEnergy
  have hfrac : (r * r + 1) / r < -2 := by
    have hpos : (0 : Rat) < -r := by grind
    have h2 : 2 < (r * r + 1) / (-r) := by
      rw [Rat.lt_div_iff hpos]
      have hsq := sq_pos_of_ne
        (show r + 1 ≠ 0 by grind)
      grind
    have heq : (r * r + 1) / r
        = -((r * r + 1) / (-r)) := by grind
    grind
  have hmul := Rat.mul_lt_mul_of_pos_left hfrac ht
  grind

/-! ## Defect equation characterization -/

/-- Main: for nonzero amplitude, the defect equation
holds iff the energy is the defect energy
`a + d - s * r`. -/
theorem defect_ansatz_iff :
    ∀ a d s E A r : Rat, A ≠ 0 →
      (defectHolds a d s E A r
        ↔ E = defectEnergy a d s r) := by
  intro a d s E A r hA
  unfold defectHolds defectEnergy ansatz
  constructor
  · intro h; grind
  · intro h; grind

/-- Bulk and defect energies agree iff the defect
relation holds, for `r ≠ 0`. This is the single
polynomial condition a decay factor must satisfy
to carry a bound mode at given defect parameters. -/
theorem energies_agree_iff {a d s t r : Rat}
    (hr : r ≠ 0) :
    bulkEnergy a t r = defectEnergy a d s r
      ↔ defectRelation d s t r := by
  unfold bulkEnergy defectEnergy defectRelation
  constructor
  · intro h; grind
  · intro h; grind

/-- A bound mode with nonzero coupling has nonzero
decay factor: at `r = 0` the bulk equation at site
`1` reads `-t * A = 0`, impossible for `t ≠ 0` and
`A ≠ 0`. The mode cannot sit on the defect site
alone; it always leaks to site `1`. -/
theorem r_ne_zero_of_bound {a d s t E A r : Rat}
    (ht : t ≠ 0) (h : IsBoundMode a d s t E A r) :
    r ≠ 0 := by
  intro hr0
  have hA : A ≠ 0 := h.1
  have h0 := h.2.2.2.1 0
  unfold ansatz at h0
  rw [hr0] at h0
  grind

theorem bound_mode_energy_eq {a d s t E A r : Rat}
    (ht : t ≠ 0) (h : IsBoundMode a d s t E A r) :
    E = bulkEnergy a t r
      ∧ E = defectEnergy a d s r
      ∧ defectRelation d s t r := by
  have hr : r ≠ 0 := r_ne_zero_of_bound ht h
  have hbulk : E = bulkEnergy a t r :=
    (bulk_ansatz_iff a t E A r h.1 hr).1 h.2.2.2.1
  have hdef : E = defectEnergy a d s r :=
    (defect_ansatz_iff a d s E A r h.1).1 h.2.2.2.2
  refine ⟨hbulk, hdef, ?_⟩
  exact (energies_agree_iff (a := a) hr).1
    (by rw [← hbulk, ← hdef])

/-- Main: bound mode characterization. For nonzero
coupling, the ansatz is a bound mode iff the
amplitude is nonzero, the decay factor lies in
`(-1, 1)` and is nonzero, the energy is the defect
energy `a + d - s * r`, and the defect relation
`(t - s) * r^2 + d * r + t = 0` holds. Existence
questions are thereby questions about one
polynomial and one interval. -/
theorem bound_mode_characterization :
    ∀ a d s t E A r : Rat, t ≠ 0 →
      (IsBoundMode a d s t E A r
        ↔ A ≠ 0 ∧ -1 < r ∧ r < 1 ∧ r ≠ 0
          ∧ E = defectEnergy a d s r
          ∧ defectRelation d s t r) := by
  intro a d s t E A r ht
  constructor
  · intro h
    have hr : r ≠ 0 := r_ne_zero_of_bound ht h
    have hE := bound_mode_energy_eq ht h
    exact ⟨h.1, h.2.1, h.2.2.1, hr, hE.2.1, hE.2.2⟩
  · intro h
    obtain ⟨hA, h1, h2, hr, hE, hrel⟩ := h
    refine ⟨hA, h1, h2, ?_, ?_⟩
    · rw [bulk_ansatz_iff a t E A r hA hr]
      have hagree : bulkEnergy a t r
          = defectEnergy a d s r :=
        (energies_agree_iff hr).2 hrel
      grind
    · rw [defect_ansatz_iff a d s E A r hA]
      exact hE

/-- Main: no bound state in the band. For positive
coupling, every bound mode energy lies strictly
outside the bulk band `[a - 2t, a + 2t]`, below it
for monotone decay `r > 0` and above it for
alternating decay `r < 0`. An in-band localized
mode of this ansatz form cannot exist at any
defect parameters; observing one kills the model. -/
theorem no_bound_in_band :
    ∀ a d s t E A r : Rat, 0 < t →
      IsBoundMode a d s t E A r →
      (E < a - 2 * t ∨ a + 2 * t < E)
        ∧ (0 < r → E < a - 2 * t)
        ∧ (r < 0 → a + 2 * t < E) := by
  intro a d s t E A r ht h
  have hr : r ≠ 0 := r_ne_zero_of_bound (by grind) h
  have hE : E = bulkEnergy a t r :=
    (bound_mode_energy_eq (by grind) h).1
  have hbelow : 0 < r → E < a - 2 * t := by
    intro hrpos
    rw [hE]
    exact bulkEnergy_lt_lower ht hrpos h.2.2.1
  have habove : r < 0 → a + 2 * t < E := by
    intro hrneg
    rw [hE]
    exact bulkEnergy_gt_upper ht h.2.1 hrneg
  refine ⟨?_, hbelow, habove⟩
  by_cases hrpos : 0 < r
  · exact Or.inl (hbelow hrpos)
  · exact Or.inr (habove (by grind))

theorem bound_energy_ne_band_edges {a d s t E A r : Rat}
    (ht : 0 < t) (h : IsBoundMode a d s t E A r) :
    E ≠ a - 2 * t ∧ E ≠ a + 2 * t := by
  have hband := (no_bound_in_band a d s t E A r ht h).1
  constructor <;> grind

end

end LeanPool.DefectBoundState
