/-
Copyright (c) 2026 Joseph Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.ColdFront
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Tactic.NormNum

/-!
# Cold-front bounce under published measurement errors

The declared model predicts reflection from hard intervals built from published measurement errors.

- A3667 (Vikhlinin, Markevitch & Murray 2001, ApJ 551, 160):
  density jump 3.9 ± 0.8, temperature drop factor 1.9 ± 0.2.
  Contrast box [31/10, 47/10]; q^2 in [10/21, 10/17], so the
  rational bracket q in [69/100, 77/100] is proved below from
  square hypotheses. Bounce in (36/100, 57/100), sign decisive
  positive, reflected energy in (12/100, 33/100).
- RXCJ0352.9+1941 (Sonkamble et al. 2024, arXiv:2404.19549):
  density jump 1.37 ± 0.05, temperatures 2.01 ± 0.19 keV
  inside and 3.45 ± 0.50 keV outside (spectral errors at
  90 percent confidence). Contrast box [132/100, 142/100];
  q^2 in [182/395, 44/59], bracket q in [67/100, 87/100].
  Bounce in (-7/100, 11/100), sign not determined, reflected
  energy below 121/10000.

The bounds are conditional on the stated intervals and impedance law.
-/

namespace LeanPool.BounceInterface

public section

theorem a3667_q_bounds {q : Rat} (hq : 0 < q)
    (h1 : 10 / 21 ≤ q ^ 2) (h2 : q ^ 2 ≤ 10 / 17) :
    69 / 100 < q ∧ q < 77 / 100 := by
  constructor
  · exact lt_of_sq_lt _ _ (by grind) hq (by grind)
  · exact lt_of_sq_lt _ _ hq.le (by norm_num) (h2.trans_lt (by norm_num))

theorem rxcj_q_bounds {q : Rat} (hq : 0 < q)
    (h1 : 182 / 395 ≤ q ^ 2) (h2 : q ^ 2 ≤ 44 / 59) :
    67 / 100 < q ∧ q < 87 / 100 := by
  constructor
  · exact lt_of_sq_lt _ _ (by grind) hq (by grind)
  · exact lt_of_sq_lt _ _ hq.le (by norm_num) (h2.trans_lt (by norm_num))

/-- A3667 with real errors: bounce in `(36/100, 57/100)`,
sign stable positive, reflected energy in `(12/100, 33/100)`.
Gate values: R in approx (0.363, 0.566). -/
theorem a3667_measured_box {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq1 : 69 / 100 ≤ q) (hq2 : q ≤ 77 / 100) :
    36 / 100 < rFromZRatio (zRatioTemp c q)
    ∧ rFromZRatio (zRatioTemp c q) < 57 / 100
    ∧ 12 / 100 < reflected (rFromZRatio (zRatioTemp c q))
    ∧ reflected (rFromZRatio (zRatioTemp c q)) < 33 / 100 := by
  have hiv := coldfront_interval (c := c) (q := q)
    (clo := 31 / 10) (chi := 47 / 10)
    (qlo := 69 / 100) (qhi := 77 / 100)
    (by grind) (by grind) hc1 hc2 hq1 hq2
  have hlo : (36 : Rat) / 100 < rFromZRatio (31 / 10 * (69 / 100)) := by
    unfold rFromZRatio; grind
  have hhi : rFromZRatio (47 / 10 * (77 / 100)) < 57 / 100 := by
    unfold rFromZRatio; grind
  have hr1 : 36 / 100 < rFromZRatio (zRatioTemp c q) := by grind
  have hr2 : rFromZRatio (zRatioTemp c q) < 57 / 100 := by grind
  have he := energy_interval_of_r_interval (lo := 36 / 100)
    (hi := 57 / 100) (by grind) hr1 hr2
  refine ⟨hr1, hr2, ?_, ?_⟩ <;> grind

/-- A3667 sign test is decisive under real published errors:
every point of the box bounces positive. -/
theorem a3667_measured_sign_decisive {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq1 : 69 / 100 ≤ q) (hq2 : q ≤ 77 / 100) :
    0 < rFromZRatio (zRatioTemp c q) := by
  have h := (a3667_measured_box hc1 hc2 hq1 hq2).1
  grind

/-- The rounded RXCJ0352 parameter box bounds the bounce by `(-7/100, 11/100)`
and the reflected energy by `121/10000`. -/
theorem rxcj_measured_box {c q : Rat}
    (hc1 : 132 / 100 ≤ c) (hc2 : c ≤ 142 / 100)
    (hq1 : 67 / 100 ≤ q) (hq2 : q ≤ 87 / 100) :
    -7 / 100 < rFromZRatio (zRatioTemp c q)
    ∧ rFromZRatio (zRatioTemp c q) < 11 / 100
    ∧ reflected (rFromZRatio (zRatioTemp c q)) < 121 / 10000 := by
  have hiv := coldfront_interval (c := c) (q := q)
    (clo := 132 / 100) (chi := 142 / 100)
    (qlo := 67 / 100) (qhi := 87 / 100)
    (by grind) (by grind) hc1 hc2 hq1 hq2
  have hlo : (-7 : Rat) / 100
      < rFromZRatio (132 / 100 * (67 / 100)) := by
    unfold rFromZRatio; grind
  have hhi : rFromZRatio (142 / 100 * (87 / 100)) < 11 / 100 := by
    unfold rFromZRatio; grind
  have hr1 : -7 / 100 < rFromZRatio (zRatioTemp c q) := by grind
  have hr2 : rFromZRatio (zRatioTemp c q) < 11 / 100 := by grind
  have key : ∀ r : Rat, -7 / 100 < r → r < 11 / 100 →
      reflected r < 121 / 10000 := by
    intro r hr1' hr2'
    by_cases hsign : 0 ≤ r
    · by_cases hz : r = 0
      · norm_num [reflected, hz]
      · have he := energy_interval_of_r_interval (r := r) (lo := 0)
          (hi := 11 / 100) (by grind) (by grind) hr2'
        have h2 := he.2.1
        grind
    · have hneg : 0 < -r := by grind
      have hlt : -r < 11 / 100 := by grind
      have m1 := Rat.mul_lt_mul_of_pos_right hlt hneg
      have m2 := Rat.mul_lt_mul_of_pos_left hlt
        (by grind : (0 : Rat) < 11 / 100)
      have hsq : r * r = (-r) * (-r) := by grind
      unfold reflected; grind
  exact ⟨hr1, hr2, key _ hr1 hr2⟩

/-- Two points in the RXCJ0352 contrast and squared-temperature intervals have opposite
reflection signs in the declared model. -/
theorem rxcj_measured_sign_not_determined :
    (∃ c q : Rat, c ∈ Set.Icc (132 / 100) (142 / 100) ∧ 0 < q ∧
      q ^ 2 ∈ Set.Icc (182 / 395) (44 / 59) ∧ rFromZRatio (zRatioTemp c q) < 0) ∧
    (∃ c q : Rat, c ∈ Set.Icc (132 / 100) (142 / 100) ∧ 0 < q ∧
      q ^ 2 ∈ Set.Icc (182 / 395) (44 / 59) ∧ 0 < rFromZRatio (zRatioTemp c q)) := by
  constructor
  · refine ⟨132 / 100, 70 / 100, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num [zRatioTemp, rFromZRatio]
  · refine ⟨142 / 100, 80 / 100, ⟨?_, ?_⟩, ?_, ⟨?_, ?_⟩, ?_⟩ <;> norm_num [zRatioTemp, rFromZRatio]

/-- The A3667 parameter box and impedance law exclude reflection at or below `36/100`. -/
theorem a3667_measured_falsifies_low {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq1 : 69 / 100 ≤ q) (hq2 : q ≤ 77 / 100)
    (hobs : rFromZRatio (zRatioTemp c q) ≤ 36 / 100) : False := by
  have h := (a3667_measured_box hc1 hc2 hq1 hq2).1
  grind

theorem a3667_measured_falsifies_high {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq1 : 69 / 100 ≤ q) (hq2 : q ≤ 77 / 100)
    (hobs : 57 / 100 ≤ rFromZRatio (zRatioTemp c q)) : False := by
  have h := (a3667_measured_box hc1 hc2 hq1 hq2).2.1
  grind

/-- The RXCJ0352 parameter box and impedance law exclude reflected energy at or above
`121/10000`. -/
theorem rxcj_measured_energy_falsifies {c q : Rat}
    (hc1 : 132 / 100 ≤ c) (hc2 : c ≤ 142 / 100)
    (hq1 : 67 / 100 ≤ q) (hq2 : q ≤ 87 / 100)
    (hobs : 121 / 10000 ≤ reflected (rFromZRatio (zRatioTemp c q))) :
    False := by
  have h := (rxcj_measured_box hc1 hc2 hq1 hq2).2.2
  grind

/-- Width control: the A3667 real-error R interval is narrower
than 21/100, RXCJ narrower than 18/100. Precision statement
a future measurement must beat to discriminate inside the box. -/
theorem measured_interval_widths :
    (57 / 100 : Rat) - 36 / 100 ≤ 21 / 100
    ∧ (11 / 100 : Rat) - (-7 / 100) ≤ 18 / 100 := by
  constructor <;> grind

end

end LeanPool.BounceInterface
