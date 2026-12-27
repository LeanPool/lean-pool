/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedCoexistence.Line
public import LeanPool.PreparedStability.Chain

/-!
# Prepared coexistence: two-site threshold and capstone

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

On a two-site chain at the reference mean, a coexistence
pair competes with the uniform profile. The local energy
gain is exactly `(x - 361)^2 / 3` over the pair; the
coupling cost is exactly `2 * kappa * (x - 361)^2`. The
squared displacement cancels from the verdict: the pair
wins exactly when `kappa < 1 / 6`, ties at `kappa = 1 / 6`,
and loses above. That coupling threshold is a sharp,
falsifiable prediction of the candidate picture: measure
the effective coupling and the verdict is decided, with no
refit. The capstone collects the characterization, the
density windows, the forced slope, the near-sharp rational
supporting line, the mixture gain, and the coupling
threshold.

C19 input is Greg D. Partin's published action, credited
distinctly; he is not a coauthor and no C19Core theorem is
imported. The chain energy is imported from the merged
`PreparedStability` package. Preparation existence, full
C19 stability, and any measured bounce remain open.
-/

namespace LeanPool.PreparedCoexistence

public section

open LeanPool.PreparedStability

/-! ## Two-site coupling threshold -/

/-- Two-site energy difference, general reflected pair: the
pair `x, 722 - x` against the uniform reference pair, at
coupling `kappa`, differs by the tilted cubic profile plus
the coupling cost `2 * kappa * (x - 361)^2`. -/
theorem two_site_reflected_difference (S0 kappa x : Rat) :
    stabChainEnergy S0 kappa [x, 722 - x]
      - stabChainEnergy S0 kappa [361, 361]
    = 2 * ((x - 361) ^ 6 / (4 * 19 ^ 8) - (x - 361) ^ 2 / 4)
      + 2 * kappa * (x - 361) ^ 2 := by
  have hpair := stabChainEnergy_pair S0 kappa x (722 - x)
  have hunif := stabChainEnergy_pair S0 kappa 361 361
  have havg := reflected_average_exact S0 x
  grind

/-- Two-site coupling threshold at coexistence. The
coexistence pair beats the uniform reference pair exactly
when `kappa < 1 / 6`, ties exactly at `kappa = 1 / 6`, and
loses exactly above. The energy difference is
`(x - 361)^2 * (2 * kappa - 1 / 3)`: the squared
displacement, pinned near `75241`, scales the margin but
never decides its sign. -/
theorem two_site_coupling_threshold (S0 kappa x y : Rat)
    (h : CommonTangent S0 x y) :
    stabChainEnergy S0 kappa [x, y]
        - stabChainEnergy S0 kappa [361, 361]
      = (x - 361) ^ 2 * (2 * kappa - 1 / 3)
    ∧ (stabChainEnergy S0 kappa [x, y]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 1 / 6)
    ∧ (stabChainEnergy S0 kappa [x, y]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 1 / 6)
    ∧ (stabChainEnergy S0 kappa [361, 361]
        < stabChainEnergy S0 kappa [x, y]
        ↔ 1 / 6 < kappa) := by
  have hsum := (common_tangent_reflected S0 x y h).1
  have hth := (common_tangent_threshold S0 x y h).1
  have hsq := coexistence_square_bounds S0 x y h
  have hy : y = 722 - x := by grind
  have hdiff := two_site_reflected_difference S0 kappa x
  have hdiff_eq : stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = (x - 361) ^ 2 * (2 * kappa - 1 / 3) := by grind
  have htpos : 0 < (x - 361) ^ 2 := by grind
  have hsign := mul_sign_coex (t := (x - 361) ^ 2)
    (d := 2 * kappa - 1 / 3) htpos
  rw [hy]
  refine ⟨hdiff_eq, ?_, ?_, ?_⟩
  · constructor
    · intro hk
      have hneg : (x - 361) ^ 2 * (2 * kappa - 1 / 3) < 0 := by
        grind
      have := hsign.1.mp hneg
      grind
    · intro hk
      have hneg : (x - 361) ^ 2 * (2 * kappa - 1 / 3) < 0 :=
        hsign.1.mpr (by grind)
      grind
  · constructor
    · intro hk
      have hzero : (x - 361) ^ 2 * (2 * kappa - 1 / 3) = 0 := by
        grind
      have := hsign.2.1.mp hzero
      grind
    · intro hk
      have hzero : (x - 361) ^ 2 * (2 * kappa - 1 / 3) = 0 :=
        hsign.2.1.mpr (by grind)
      grind
  · constructor
    · intro hk
      have hpos : 0 < (x - 361) ^ 2 * (2 * kappa - 1 / 3) := by
        grind
      have := hsign.2.2.mp hpos
      grind
    · intro hk
      have hpos : 0 < (x - 361) ^ 2 * (2 * kappa - 1 / 3) :=
        hsign.2.2.mpr (by grind)
      grind

/-! ## Capstone -/

/-- Capstone: rational common tangents of the compensated
C19 site energy are characterized completely. A pair
coexists if and only if it reflects about `361` at the
threshold `3 * (x - 361)^4 = 19^8`; then the densities lie
in the windows `(86, 87)` and `(635, 636)`, the common
slope is `-361 / 2`, the rational supporting line of that
slope is within `1 / 4` at both densities, the equal
mixture beats uniformity by `(x - 361)^2 / 6`, and on a
two-site chain the pair wins exactly below coupling
`1 / 6`. Candidate only: preparation existence, full C19
stability, and measured bounce remain open. -/
theorem capstone_prepared_coexistence (S0 kappa x y : Rat)
    (h : CommonTangent S0 x y) :
    x + y = 722
    ∧ 3 * (x - 361) ^ 4 = 19 ^ 8
    ∧ ((86 < x ∧ x < 87) ∧ (635 < y ∧ y < 636)
        ∨ (635 < x ∧ x < 636) ∧ (86 < y ∧ y < 87))
    ∧ compFp x = -361 / 2 ∧ compFp y = -361 / 2
    ∧ secantSlope S0 x y = -361 / 2
    ∧ 0 < compF S0 x - coexistLine S0 x
    ∧ compF S0 x - coexistLine S0 x < 1 / 4
    ∧ (compF S0 x + compF S0 y) / 2
        = compF S0 361 - (x - 361) ^ 2 / 6
    ∧ (stabChainEnergy S0 kappa [x, y]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 1 / 6) := by
  have hreflected := common_tangent_reflected S0 x y h
  have hth := common_tangent_threshold S0 x y h
  have hwin := coexistence_density_windows S0 x y h
  have hslope := common_tangent_slope_value S0 x y h
  have hnear := slope_line_near_sharp_at_coexistence S0 x y h
  have hmix := mixture_beats_uniform_exact S0 x y h
  have htwo := two_site_coupling_threshold S0 kappa x y h
  exact ⟨hreflected.1, hth.1, hwin, hslope.1, hslope.2.1,
    hslope.2.2, hnear.1, hnear.2.1, hmix.1, htwo.2.1⟩

/-! ## General reflected pair threshold -/

/-- General reflected-pair coupling threshold. Away from
the reference density, the reflected pair beats the uniform
pair exactly when
`kappa < 1 / 4 - (x - 361)^4 / (4 * 19^8)`, ties at
equality, and loses above. At coexistence the right side
collapses to `1 / 6`; far out it turns negative, so at
nonnegative coupling uniformity wins there. The threshold
curve is exact, with no refit. -/
theorem two_site_reflected_threshold_general
    (S0 kappa x : Rat) (hx : x ≠ 361) :
    stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * (x - 361) ^ 2
        * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
    ∧ (stabChainEnergy S0 kappa [x, 722 - x]
        < stabChainEnergy S0 kappa [361, 361]
        ↔ kappa < 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8))
    ∧ (stabChainEnergy S0 kappa [x, 722 - x]
        = stabChainEnergy S0 kappa [361, 361]
        ↔ kappa = 1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)) := by
  have hdiff := two_site_reflected_difference S0 kappa x
  have htpos : 0 < (x - 361) ^ 2 :=
    sq_pos_of_ne_coex (by grind)
  have hsign := mul_sign_coex (t := 2 * (x - 361) ^ 2)
    (d := kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
    (by grind)
  have hdiff_eq : stabChainEnergy S0 kappa [x, 722 - x]
        - stabChainEnergy S0 kappa [361, 361]
      = 2 * (x - 361) ^ 2
        * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8))) := by
    grind
  refine ⟨hdiff_eq, ?_, ?_⟩
  · constructor
    · intro hk
      have hneg : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          < 0 := by grind
      have := hsign.1.mp hneg
      grind
    · intro hk
      have hneg : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          < 0 := hsign.1.mpr (by grind)
      grind
  · constructor
    · intro hk
      have hzero : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          = 0 := by grind
      have := hsign.2.1.mp hzero
      grind
    · intro hk
      have hzero : 2 * (x - 361) ^ 2
          * (kappa - (1 / 4 - (x - 361) ^ 4 / (4 * 19 ^ 8)))
          = 0 := hsign.2.1.mpr (by grind)
      grind

/-- Far reflected pairs lose at nonnegative coupling: once
`(x - 361)^4 ≥ 19^8`, the general threshold is at or below
zero, so the uniform pair is no worse than the reflected
pair for every `kappa ≥ 0`. Coexistence winning is a
bounded-window phenomenon, not a tail effect. -/
theorem uniform_wins_far_reflected (S0 kappa x : Rat)
    (hx : x ≠ 361) (hfar : 19 ^ 8 ≤ (x - 361) ^ 4)
    (hkappa : 0 ≤ kappa) :
    stabChainEnergy S0 kappa [361, 361]
      ≤ stabChainEnergy S0 kappa [x, 722 - x] := by
  have hgen := two_site_reflected_threshold_general
    S0 kappa x hx
  by_cases heq : stabChainEnergy S0 kappa [x, 722 - x]
      < stabChainEnergy S0 kappa [361, 361]
  · exfalso
    have hk := hgen.2.1.mp heq
    grind
  · grind
