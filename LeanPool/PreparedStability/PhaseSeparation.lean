/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Chain
public import LeanPool.PreparedStability.Potential

/-!
# C19 prepared-background stability — phase separation thresholds

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib. Builds on `Potential`:
`compF`, `compFpp`, `splitting_identity`, `splitting_stable`.

Declared two-site model: a uniform pair at mean density `y`
splits to `y + d`, `y - d` (mean preserved exactly). The
local (uncoupled) energy change is `splitDelta`; the bond
penalty `2 * kappa * d^2` is added for the coupled pair,
giving `coupledDelta`. This is the same normalization as
`Chain`/`Interface`: one bond costs
`(kappa / 2) * (b - a)^2`, and a split pair has
`b - a = 2 * d`, hence `(kappa / 2) * (2 * d)^2 =
2 * kappa * d^2`. The same squared-difference bond
in DensityGradient uses its parameter `coupling = kappa / 2`.
The bond form is a declared
reduced-model coupling, not derived from full C19; whether
the full interface bond has this form is an open question.

Headlines, all exact over `Rat`:
* At mean `361` the split gain is `d^2/2 - d^6/(2*19^8)`,
  positive iff `d ≠ 0` and `d^4 < 19^8` (i.e. `|d| < 361`
  suffices). Gains at `d = 100, 150, 184` exceed
  `4970`, `10914`, `15785` respectively; `d = 184` lands
  exactly on the integer convex bounds `177` and `545`.
* Coupled split beats uniform iff `kappa < kappaCrit y d`,
  with `kappaCrit 361 d = 1/4 - d^4/(4*19^8)`, e.g.
  `kappaCrit 361 184` lies between `23/100` and `47/200`.
* At the clock density `2289/10`, `compFpp` is exactly
  `-24831621806957/67934252164000`; a `d = 100` split gains
  between `2855` and `2856` locally and still beats uniform
  for any `kappa ≤ 1/8`.
* In the convex region (`compFpp y ≥ 0`, in particular
  `y ≤ 177` or `y ≥ 545`) no split beats uniform for any
  `kappa ≥ 0`: phase separation is impossible there in
  this model, for every bond strength.

Not proved: that the full C19 dynamics phase-separates,
any interface width or coarsening rate, or that a prepared
background exists. Those remain open.
-/

namespace LeanPool.PreparedStability

public section

private theorem lt_of_not_le_phase {a b : Rat}
    (h : ¬ a ≤ b) : b < a := by
  rcases (Rat.le_total (a := a) (b := b)) with h1 | h1
  · exact absurd h1 h
  · by_cases he : b = a
    · subst he
      exact absurd Rat.le_refl h
    · exact Rat.lt_of_le_of_ne h1 he

/-- Local two-site split energy change: split pair minus
uniform pair, compensated site energy `compF S0`. -/
@[expose] def splitDelta (S0 y d : Rat) : Rat :=
  compF S0 (y + d) + compF S0 (y - d) - 2 * compF S0 y

/-- Local split gain: positive means splitting lowers the
local energy. -/
@[expose] def splitGain (S0 y d : Rat) : Rat :=
  -splitDelta S0 y d

/-- Sixth-order remainder from `splitting_identity`. -/
@[expose] def splitRemainder (y d : Rat) : Rat := splitRem y d

/-- Coupled split energy change: local change plus the
declared bond penalty `2 * kappa * d^2`, i.e. the
`(kappa / 2) * ((y - d) - (y + d))^2` single-bond cost in
the `Chain`/`Interface` normalization. -/
@[expose] def coupledDelta (kappa S0 y d : Rat) : Rat :=
  splitDelta S0 y d + 2 * kappa * (d * d)

/-- Critical bond strength: coupled split beats uniform
exactly below this threshold (for `d ≠ 0`). Defined as a
polynomial in `d` so it is meaningful also at `d = 0`,
where it equals `-compFpp y / 2`. -/
@[expose] def kappaCrit (y d : Rat) : Rat :=
  (-compFpp y
    - (15 * (y - 361) ^ 2 * (d * d) + (d * d) ^ 2)
      / (2 * 19 ^ 8)) / 2

/-- The splitting identity restated for `splitDelta`. -/
theorem splitDelta_eq (S0 y d : Rat) :
    splitDelta S0 y d
      = compFpp y * (d * d) + splitRemainder y d := by
  unfold splitDelta splitRemainder
  exact splitting_identity S0 y d

/-- The two-site chain excess is the phase-separation excess at the same coupling. -/
theorem stabSplitPair_excess_eq_coupledDelta (S0 kappa y d : Rat) :
    stabChainEnergy S0 kappa [y + d, y - d] - stabChainEnergy S0 kappa [y, y] =
      coupledDelta kappa S0 y d := by
  rw [stabSplitPair_excess, coupledDelta, splitDelta_eq]
  rfl

/-- Split energy change does not depend on the compensation
level `S0`: compensation shifts both profiles equally. -/
theorem splitDelta_s0_indep (S0 T0 y d : Rat) :
    splitDelta S0 y d = splitDelta T0 y d := by
  rw [splitDelta_eq, splitDelta_eq]

theorem splitGain_s0_indep (S0 T0 y d : Rat) :
    splitGain S0 y d = splitGain T0 y d := by
  unfold splitGain
  rw [splitDelta_s0_indep]

/-- Splitting is symmetric in the sign of `d`: the two
phases just swap sites. -/
theorem splitDelta_neg_d (S0 y d : Rat) :
    splitDelta S0 y (-d) = splitDelta S0 y d := by
  rw [splitDelta_eq, splitDelta_eq]
  unfold splitRemainder splitRem LeanPool.DensityGradient.splittingRemainder
  grind

/-- Mean density is preserved by the split, exactly. -/
theorem split_mean_preserved (y d : Rat) :
    (y + d) + (y - d) = 2 * y := by grind

theorem splitDelta_zero_d (S0 y : Rat) :
    splitDelta S0 y 0 = 0 := by
  rw [splitDelta_eq]
  unfold splitRemainder splitRem LeanPool.DensityGradient.splittingRemainder
  grind

theorem coupledDelta_zero_d (kappa S0 y : Rat) :
    coupledDelta kappa S0 y 0 = 0 := by
  unfold coupledDelta
  rw [splitDelta_zero_d]
  grind

/-- Factorisation of the coupled change around the critical
bond strength. This one identity drives every threshold
theorem below. -/
theorem coupledDelta_eq_factor (kappa S0 y d : Rat) :
    coupledDelta kappa S0 y d
      = 2 * (kappa - kappaCrit y d) * (d * d) := by
  unfold coupledDelta kappaCrit
  rw [splitDelta_eq]
  unfold splitRemainder splitRem LeanPool.DensityGradient.splittingRemainder
  grind

/-- Critical threshold, exact iff: for a genuine split
(`d ≠ 0`) the coupled pair beats uniform iff the bond
strength is below `kappaCrit`. -/
theorem coupledDelta_neg_iff {kappa S0 y d : Rat}
    (hd : d ≠ 0) :
    coupledDelta kappa S0 y d < 0 ↔ kappa < kappaCrit y d := by
  rw [coupledDelta_eq_factor]
  have hpos := sq_pos' hd
  constructor
  · intro h
    by_cases hc : kappa < kappaCrit y d
    · exact hc
    · have hnn := Rat.mul_nonneg
        (by grind : (0 : Rat) ≤ kappa - kappaCrit y d)
        (by grind : (0 : Rat) ≤ d * d)
      grind
  · intro h
    have := Rat.mul_pos
      (by grind : (0 : Rat) < kappaCrit y d - kappa) hpos
    grind

/-- At exactly the critical bond strength the coupled
split is energy-neutral. -/
theorem coupledDelta_eq_zero_iff {kappa S0 y d : Rat}
    (hd : d ≠ 0) :
    coupledDelta kappa S0 y d = 0 ↔ kappa = kappaCrit y d := by
  rw [coupledDelta_eq_factor]
  have hpos := sq_pos' hd
  constructor
  · intro h
    by_cases hc : kappa = kappaCrit y d
    · exact hc
    · by_cases hlt : kappa < kappaCrit y d
      · have := Rat.mul_pos
          (by grind : (0 : Rat) < kappaCrit y d - kappa) hpos
        grind
      · have := Rat.mul_pos
          (by grind : (0 : Rat) < kappa - kappaCrit y d) hpos
        grind
  · intro h
    rw [h]
    grind

/-- Above the critical bond strength the coupled split
costs energy: the bond suppresses phase separation. -/
theorem coupledDelta_pos_iff {kappa S0 y d : Rat}
    (hd : d ≠ 0) :
    0 < coupledDelta kappa S0 y d ↔ kappaCrit y d < kappa := by
  rw [coupledDelta_eq_factor]
  have hpos := sq_pos' hd
  constructor
  · intro h
    by_cases hc : kappaCrit y d < kappa
    · exact hc
    · have hnn := Rat.mul_nonneg
        (by grind : (0 : Rat) ≤ kappaCrit y d - kappa)
        (by grind : (0 : Rat) ≤ d * d)
      grind
  · intro h
    have := Rat.mul_pos
      (by grind : (0 : Rat) < kappa - kappaCrit y d) hpos
    grind

/-- Nonpositive version of the threshold. -/
theorem coupledDelta_nonpos_iff {kappa S0 y d : Rat}
    (hd : d ≠ 0) :
    coupledDelta kappa S0 y d ≤ 0 ↔ kappa ≤ kappaCrit y d := by
  constructor
  · intro h
    by_cases hc : kappa ≤ kappaCrit y d
    · exact hc
    · have hpos : 0 < coupledDelta kappa S0 y d :=
        (coupledDelta_pos_iff hd).mpr (lt_of_not_le_phase hc)
      grind
  · intro h
    by_cases hc : kappa = kappaCrit y d
    · have hz : coupledDelta kappa S0 y d = 0 :=
        (coupledDelta_eq_zero_iff hd).mpr hc
      grind
    · have hn : coupledDelta kappa S0 y d < 0 :=
        (coupledDelta_neg_iff hd).mpr (Rat.lt_of_le_of_ne h hc)
      grind

/-- Stronger bond, higher coupled split cost, always. -/
theorem coupledDelta_mono_kappa {k1 k2 S0 y d : Rat}
    (h : k1 ≤ k2) :
    coupledDelta k1 S0 y d ≤ coupledDelta k2 S0 y d := by
  unfold coupledDelta
  have hnn := Rat.mul_nonneg (by grind : (0 : Rat) ≤ k2 - k1)
    (sq_nonneg' d)
  grind

/-! ## Explicit split at the reference mean `361` -/

/-- At mean `361`, `compFpp = -1/2` and the remainder is
pure sixth order: exact split energy change. -/
theorem splitDelta_361 (S0 d : Rat) :
    splitDelta S0 361 d
      = -(d * d) / 2 + (d * d) ^ 3 / (2 * 19 ^ 8) := by
  rw [splitDelta_eq, compFpp_361]
  unfold splitRemainder splitRem LeanPool.DensityGradient.splittingRemainder
  grind

theorem splitGain_361 (S0 d : Rat) :
    splitGain S0 361 d
      = (d * d) / 2 - (d * d) ^ 3 / (2 * 19 ^ 8) := by
  unfold splitGain
  rw [splitDelta_361]
  grind

/-- Critical bond strength at mean `361`, exact. -/
theorem kappaCrit_361 (d : Rat) :
    kappaCrit 361 d = 1 / 4 - (d * d) ^ 2 / (4 * 19 ^ 8) := by
  unfold kappaCrit
  rw [compFpp_361]
  grind

theorem kappaCrit_zero_d (y : Rat) :
    kappaCrit y 0 = -compFpp y / 2 := by
  unfold kappaCrit
  grind

/-- At mean `361` every genuine split with `d^4 < 19^8`
gains energy locally. -/
theorem splitGain_361_pos {S0 d : Rat} (hd : d ≠ 0)
    (h : (d * d) ^ 2 < 19 ^ 8) :
    0 < splitGain S0 361 d := by
  have hfact : splitGain S0 361 d
      = (d * d) * (19 ^ 8 - (d * d) ^ 2) / (2 * 19 ^ 8) := by
    rw [splitGain_361]
    grind
  rw [hfact]
  have hpos := Rat.mul_pos (sq_pos' hd)
    (by grind : (0 : Rat) < 19 ^ 8 - (d * d) ^ 2)
  grind

/-- `|d| < 361` is enough: `361^4 = 19^8` exactly, since
`361 = 19^2`. So every split of the reference density
into two nonnegative densities gains locally. -/
theorem splitGain_361_pos_of_lt {S0 d : Rat} (hd : d ≠ 0)
    (h1 : -361 < d) (h2 : d < 361) :
    0 < splitGain S0 361 d := by
  apply splitGain_361_pos hd
  have hsq : d * d < 361 * 361 := by
    have := Rat.mul_pos (by grind : (0 : Rat) < 361 - d)
      (by grind : (0 : Rat) < 361 + d)
    grind
  have hnn := sq_nonneg' d
  have hdiff : (361 * 361) * (361 * 361) - (d * d) * (d * d)
      = (361 * 361 - d * d) * (361 * 361 + d * d) := by grind
  have hpos := Rat.mul_pos
    (by grind : (0 : Rat) < 361 * 361 - d * d)
    (by grind : (0 : Rat) < 361 * 361 + d * d)
  grind

/-- Wider splits at mean `361` tolerate weaker bonds only:
`kappaCrit` decreases as `d^2` grows. -/
theorem kappaCrit_361_antitone {d1 d2 : Rat}
    (h : d1 * d1 ≤ d2 * d2) :
    kappaCrit 361 d2 ≤ kappaCrit 361 d1 := by
  rw [kappaCrit_361, kappaCrit_361]
  have hsq := sq_mono' (sq_nonneg' d1) h
  grind

/-- Exact gain at `d = 100`: phases `261` and `461`. -/
theorem splitGain_361_100 (S0 : Rat) :
    splitGain S0 361 100
      = 84417815205000 / 16983563041 := by
  rw [splitGain_361]
  grind

theorem splitGain_361_100_bounds (S0 : Rat) :
    4970 < splitGain S0 361 100
      ∧ splitGain S0 361 100 < 4971 := by
  rw [splitGain_361_100]
  constructor <;> grind

/-- Exact gain at `d = 150`: phases `211` and `511`. -/
theorem splitGain_361_150 (S0 : Rat) :
    splitGain S0 361 150
      = 185369771711250 / 16983563041 := by
  rw [splitGain_361]
  grind

theorem splitGain_361_150_bounds (S0 : Rat) :
    10914 < splitGain S0 361 150
      ∧ splitGain S0 361 150 < 10915 := by
  rw [splitGain_361_150]
  constructor <;> grind

/-- Exact gain at `d = 184`: phases `177` and `545`,
exactly the integer convex bounds of `Potential`. Even
splitting all the way to both convex shores gains. -/
theorem splitGain_361_184 (S0 : Rat) :
    splitGain S0 361 184
      = 268094395115040 / 16983563041 := by
  rw [splitGain_361]
  grind

theorem splitGain_361_184_bounds (S0 : Rat) :
    15785 < splitGain S0 361 184
      ∧ splitGain S0 361 184 < 15786 := by
  rw [splitGain_361_184]
  constructor <;> grind

theorem split_phases_184 :
    361 - 184 = 177 ∧ 361 + 184 = (545 : Rat) := by
  constructor <;> grind

/-- Gains grow across the three explicit splits. -/
theorem splitGain_361_ordering (S0 : Rat) :
    splitGain S0 361 100 < splitGain S0 361 150
      ∧ splitGain S0 361 150 < splitGain S0 361 184 := by
  have h1 := splitGain_361_100_bounds S0
  have h2 := splitGain_361_150_bounds S0
  have h3 := splitGain_361_184_bounds S0
  constructor <;> grind

/-- Critical bond strengths at the explicit splits,
exact rational brackets. All are close to `1/4`: the
sixth-order remainder only shaves a few percent. -/
theorem kappaCrit_361_100_bounds :
    49 / 200 < kappaCrit 361 100
      ∧ kappaCrit 361 100 < 1 / 4 := by
  rw [kappaCrit_361]
  constructor <;> grind

theorem kappaCrit_361_150_bounds :
    6 / 25 < kappaCrit 361 150
      ∧ kappaCrit 361 150 < 49 / 200 := by
  rw [kappaCrit_361]
  constructor <;> grind

theorem kappaCrit_361_184_bounds :
    23 / 100 < kappaCrit 361 184
      ∧ kappaCrit 361 184 < 47 / 200 := by
  rw [kappaCrit_361]
  constructor <;> grind

/-! ## Clock density `2289/10` -/

/-- Exact curvature at the clock density. -/
theorem compFpp_clock_exact :
    compFpp (2289 / 10)
      = -24831621806957 / 67934252164000 := by
  simp [compFpp, LeanPool.DensityGradient.compFpp] <;> grind

/-- Local gain of a `d = 100` split at the clock density
(phases `1289/10` and `3289/10`), exact bracket. -/
theorem splitGain_clock_100_bounds (S0 : Rat) :
    2855 < splitGain S0 (2289 / 10) 100
      ∧ splitGain S0 (2289 / 10) 100 < 2856 := by
  have hid := splitDelta_eq S0 (2289 / 10) 100
  unfold splitGain splitRemainder splitRem LeanPool.DensityGradient.splittingRemainder at *
  simp [compFpp, LeanPool.DensityGradient.compFpp] at hid
  constructor <;> grind

/-- Critical bond strength at the clock density for
`d = 100`, exact bracket around `0.1428`. -/
theorem kappaCrit_clock_100_bounds :
    7 / 50 < kappaCrit (2289 / 10) 100
      ∧ kappaCrit (2289 / 10) 100 < 29 / 200 := by
  unfold kappaCrit
  simp [compFpp, LeanPool.DensityGradient.compFpp]
  constructor <;> grind

/-- Critical bond strength at the clock density for
`d = 50`, exact bracket around `0.173`. -/
theorem kappaCrit_clock_50_bounds :
    17 / 100 < kappaCrit (2289 / 10) 50
      ∧ kappaCrit (2289 / 10) 50 < 7 / 40 := by
  unfold kappaCrit
  simp [compFpp, LeanPool.DensityGradient.compFpp]
  constructor <;> grind

/-- Clock-density split gain condition: any bond
`kappa ≤ 1/8` still lets the `d = 100` clock split beat
uniform. -/
theorem coupledDelta_clock_100_neg {kappa S0 : Rat}
    (hk : kappa ≤ 1 / 8) :
    coupledDelta kappa S0 (2289 / 10) 100 < 0 := by
  rw [coupledDelta_neg_iff (by grind : (100 : Rat) ≠ 0)]
  have hb := kappaCrit_clock_100_bounds
  grind

/-- Narrower clock split, weaker requirement on the bond:
`kappa ≤ 1/6` suffices at `d = 50`. -/
theorem coupledDelta_clock_50_neg {kappa S0 : Rat}
    (hk : kappa ≤ 1 / 6) :
    coupledDelta kappa S0 (2289 / 10) 50 < 0 := by
  rw [coupledDelta_neg_iff (by grind : (50 : Rat) ≠ 0)]
  have hb := kappaCrit_clock_50_bounds
  grind

/-! ## Two-phase profile versus uniform -/

/-- Two-phase profile at mean `361` beats the uniform
profile, bond included, exactly under the threshold. -/
theorem two_phase_beats_uniform {kappa S0 d : Rat}
    (hd : d ≠ 0) (hk : kappa < kappaCrit 361 d) :
    compF S0 (361 + d) + compF S0 (361 - d)
        + 2 * kappa * (d * d)
      < 2 * compF S0 361 := by
  have h : coupledDelta kappa S0 361 d < 0 :=
    (coupledDelta_neg_iff hd).mpr hk
  unfold coupledDelta splitDelta at h
  grind

/-- Explicit: the `211/511` two-phase profile beats
uniform for any bond `kappa ≤ 1/5`. -/
theorem two_phase_150_beats_uniform {kappa S0 : Rat}
    (hk : kappa ≤ 1 / 5) :
    compF S0 (361 + 150) + compF S0 (361 - 150)
        + 2 * kappa * (150 * 150)
      < 2 * compF S0 361 := by
  apply two_phase_beats_uniform (by grind)
  have hb := kappaCrit_361_150_bounds
  grind

/-- Explicit: even the shore-to-shore `177/545` profile
beats uniform for any bond `kappa ≤ 1/5`. -/
theorem two_phase_184_beats_uniform {kappa S0 : Rat}
    (hk : kappa ≤ 1 / 5) :
    compF S0 (361 + 184) + compF S0 (361 - 184)
        + 2 * kappa * (184 * 184)
      < 2 * compF S0 361 := by
  apply two_phase_beats_uniform (by grind)
  have hb := kappaCrit_361_184_bounds
  grind

/-- Explicit clock profile: phases `1289/10`, `3289/10`
beat uniform clock density for any bond `kappa ≤ 1/8`. -/
theorem clock_profile_beats_uniform {kappa S0 : Rat}
    (hk : kappa ≤ 1 / 8) :
    compF S0 (2289 / 10 + 100) + compF S0 (2289 / 10 - 100)
        + 2 * kappa * (100 * 100)
      < 2 * compF S0 (2289 / 10) := by
  have h : coupledDelta kappa S0 (2289 / 10) 100 < 0 :=
    coupledDelta_clock_100_neg hk
  unfold coupledDelta splitDelta at h
  grind

/-- Beating uniform and staying compensation-feasible
at once: if `S0` covers the upper phase, both phases
have nonnegative compensation and the profile still
wins under the bond threshold. -/
theorem two_phase_beats_and_feasible {kappa S0 d : Rat}
    (hd : d ≠ 0) (hd0 : 0 ≤ d)
    (hk : kappa < kappaCrit 361 d)
    (hS : 361 + d ≤ S0) :
    compF S0 (361 + d) + compF S0 (361 - d)
        + 2 * kappa * (d * d)
      < 2 * compF S0 361
    ∧ 0 ≤ compensation S0 (361 + d)
    ∧ 0 ≤ compensation S0 (361 - d) := by
  refine ⟨two_phase_beats_uniform hd hk, ?_, ?_⟩
  · rw [compensation_nonneg_iff]
    exact hS
  · rw [compensation_nonneg_iff]
    grind

/-! ## No phase separation in the convex region -/

/-- Convex region: no split beats uniform, for any bond
strength `kappa ≥ 0` and any split width `d`. The bond
only adds cost on top of a nonnegative local change. -/
theorem coupledDelta_nonneg_of_convex {kappa S0 y d : Rat}
    (hk : 0 ≤ kappa) (h : 0 ≤ compFpp y) :
    0 ≤ coupledDelta kappa S0 y d := by
  unfold coupledDelta splitDelta
  have hstab := splitting_stable (S0 := S0) (y := y) (d := d) h
  have hbond := Rat.mul_nonneg hk (sq_nonneg' d)
  grind

/-- Low-density convex region `y ≤ 177`: no phase
separation at any nonnegative bond strength. -/
theorem no_phase_separation_low {kappa S0 y d : Rat}
    (hk : 0 ≤ kappa) (hy : y ≤ 177) :
    0 ≤ coupledDelta kappa S0 y d :=
  coupledDelta_nonneg_of_convex hk
    (by have := compFpp_pos_low hy; grind)

/-- High-density convex region `y ≥ 545`: no phase
separation at any nonnegative bond strength. -/
theorem no_phase_separation_high {kappa S0 y d : Rat}
    (hk : 0 ≤ kappa) (hy : 545 ≤ y) :
    0 ≤ coupledDelta kappa S0 y d :=
  coupledDelta_nonneg_of_convex hk
    (by have := compFpp_pos_high hy; grind)

/-- Strict version: in the strictly convex region every
genuine split strictly costs energy, even at `kappa = 0`,
and a fortiori for any `kappa ≥ 0`. -/
theorem coupledDelta_pos_of_strict_convex
    {kappa S0 y d : Rat}
    (hk : 0 ≤ kappa) (h : 0 < compFpp y) (hd : d ≠ 0) :
    0 < coupledDelta kappa S0 y d := by
  unfold coupledDelta
  rw [splitDelta_eq]
  have hmain := Rat.mul_pos h (sq_pos' hd)
  have hrem := splitting_remainder_nonneg y d
  have hbond := Rat.mul_nonneg hk (sq_nonneg' d)
  unfold splitRemainder splitRem LeanPool.DensityGradient.splittingRemainder at *
  grind

theorem no_phase_separation_low_strict {kappa S0 y d : Rat}
    (hk : 0 ≤ kappa) (hy : y ≤ 177) (hd : d ≠ 0) :
    0 < coupledDelta kappa S0 y d :=
  coupledDelta_pos_of_strict_convex hk
    (compFpp_pos_low hy) hd

theorem no_phase_separation_high_strict {kappa S0 y d : Rat}
    (hk : 0 ≤ kappa) (hy : 545 ≤ y) (hd : d ≠ 0) :
    0 < coupledDelta kappa S0 y d :=
  coupledDelta_pos_of_strict_convex hk
    (compFpp_pos_high hy) hd

/-- Local gain is nonpositive throughout the convex
region: splitting there never gains, bond or no bond. -/
theorem splitGain_nonpos_of_convex {S0 y d : Rat}
    (h : 0 ≤ compFpp y) :
    splitGain S0 y d ≤ 0 := by
  unfold splitGain splitDelta
  have hstab := splitting_stable (S0 := S0) (y := y) (d := d) h
  grind

/-- The threshold itself is nonpositive in the convex
region, matching the no-separation statement: beating
uniform there would need a negative (attractive) bond. -/
theorem kappaCrit_nonpos_of_convex {y d : Rat}
    (h : 0 ≤ compFpp y) :
    kappaCrit y d ≤ 0 := by
  unfold kappaCrit
  have h1 : 0 ≤ 15 * (y - 361) ^ 2 * (d * d) + (d * d) ^ 2 := by
    have ha : 0 ≤ (y - 361) ^ 2 := by
      have := sq_nonneg' (y - 361); grind
    have hb := sq_nonneg' (d * d)
    have hc := Rat.mul_nonneg
      (Rat.mul_nonneg (by grind : (0 : Rat) ≤ 15) ha)
      (sq_nonneg' d)
    grind
  grind

theorem kappaCrit_neg_low {y d : Rat} (hy : y ≤ 177)
    (hd : d ≠ 0) :
    kappaCrit y d < 0 := by
  have h := kappaCrit_nonpos_of_convex
    (y := y) (d := d)
    (by have := compFpp_pos_low hy; grind)
  by_cases hc : kappaCrit y d = 0
  · exfalso
    have hpos := coupledDelta_pos_of_strict_convex
      (kappa := 0) (S0 := 0) (y := y) (d := d)
      (by grind) (compFpp_pos_low hy) hd
    have hzero := (coupledDelta_eq_zero_iff
      (kappa := 0) (S0 := 0) (y := y) (d := d) hd).mpr
      (by rw [hc])
    grind
  · exact Rat.lt_of_le_of_ne h hc

end

end LeanPool.PreparedStability
