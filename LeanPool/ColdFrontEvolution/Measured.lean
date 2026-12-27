/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Attainment

import Mathlib.Tactic.NormNum

/-!
# Cold-front measured windows, reusing BounceInterface intervals

Candidate model only. Bounce is predicted, not measured.

The interval bounds are the landed `BounceInterface`
cold-front intervals, not re-derived here: A3667
(Vikhlinin, Markevitch and Murray 2001, ApJ 551, 160;
arXiv:astro-ph/0008496, density jump `3.9 ± 0.8`,
temperature drop `1.9 ± 0.2`) and RXCJ0352.9+1941
(Sonkamble et al. 2024, arXiv:2404.19549, density jump
`1.37 ± 0.05`, temperatures `2.01 ± 0.19` inside and
`3.45 ± 0.50` keV outside, spectral errors at
90 percent confidence). Published centres and errors
are exact decimal rationals in independent symmetric
closed hard intervals; no covariance, posterior, or
confidence conversion is claimed, and the differing
confidence levels are stated, not hidden.

The `q` brackets below are the BounceInterface rational
brackets. Where a claim is about the input measurement
intervals themselves, this module also gives explicit
permissible temperature pairs with the stated squared
ratios `q ^ 2 = T_dense / T_light`, so the RXCJ0352
sign witnesses are not only rounded-box points.
-/

namespace LeanPool.ColdFrontEvolution

public section

/-- A3667 contrast and outward-rounded temperature-factor bracket. -/
@[expose] def A3667Box (c q : Rat) : Prop :=
  31 / 10 ≤ c ∧ c ≤ 47 / 10
    ∧ 69 / 100 ≤ q ∧ q ≤ 767 / 1000

/-- RXCJ0352 contrast and outward-rounded temperature-factor bracket. -/
@[expose] def RXCJBox (c q : Rat) : Prop :=
  132 / 100 ≤ c ∧ c ≤ 142 / 100
    ∧ 678 / 1000 ≤ q ∧ q ≤ 864 / 1000

/-- RXCJ0352 input temperature intervals themselves:
dense (inside) `2.01 ± 0.19` keV, light (outside)
`3.45 ± 0.50` keV. -/
@[expose] def RXCJTempBox (tDense tLight : Rat) : Prop :=
  182 / 100 < tDense ∧ tDense < 220 / 100
    ∧ 295 / 100 < tLight ∧ tLight < 395 / 100

/-- A temperature ratio in the A3667 squared range puts
a positive rational `q` in the A3667 bracket, by comparing squares. -/
theorem a3667Box_of_temperature_ratio {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq : 0 < q) (h1 : 10 / 21 ≤ q ^ 2)
    (h2 : q ^ 2 ≤ 10 / 17) : A3667Box c q := by
  exact ⟨hc1, hc2, (LeanPool.BounceInterface.a3667_q_bounds hq h1 h2).1.le,
    (LeanPool.BounceInterface.lt_of_sq_lt _ _ hq.le (by norm_num)
      (h2.trans_lt (by norm_num))).le⟩

/-- A temperature ratio in the RXCJ0352 squared range
puts a positive rational `q` in the RXCJ0352 bracket by comparing squares. -/
theorem rxcjBox_of_temperature_ratio {c q : Rat}
    (hc1 : 132 / 100 ≤ c) (hc2 : c ≤ 142 / 100)
    (hq : 0 < q) (h1 : 182 / 395 ≤ q ^ 2)
    (h2 : q ^ 2 ≤ 44 / 59) : RXCJBox c q := by
  exact ⟨hc1, hc2,
    (LeanPool.BounceInterface.lt_of_sq_lt _ _ (by norm_num) hq
      ((by norm_num : (678 / 1000 : Rat) ^ 2 < 182 / 395).trans_le h1)).le,
    (LeanPool.BounceInterface.lt_of_sq_lt _ _ hq.le (by norm_num)
      (h2.trans_lt (by norm_num))).le⟩

/-- **Main: A3667 evolved window**, from the landed
BounceInterface interval; sign decisive positive. -/
theorem a3667_evolved_window :
    ∀ {c q : Rat}, A3667Box c q →
      362 / 1000 < evolvedRatio c q
        ∧ evolvedRatio c q < 566 / 1000
        ∧ 0 < evolvedRatio c q
        ∧ 131 / 1000 < evolvedRatio c q * evolvedRatio c q
        ∧ evolvedRatio c q * evolvedRatio c q < 321 / 1000 := by
  intro c q h
  obtain ⟨hc1, hc2, hq1, hq2⟩ := h
  have bounds := LeanPool.BounceInterface.coldfront_interval
    (by norm_num : (0 : Rat) < 31 / 10) (by norm_num : (0 : Rat) < 69 / 100)
    hc1 hc2 hq1 hq2
  rw [evolvedRatio_eq]
  have lower : (362 / 1000 : Rat) < LeanPool.BounceInterface.rFromZRatio (c * q) :=
    (by norm_num [LeanPool.BounceInterface.rFromZRatio] :
      (362 / 1000 : Rat) < LeanPool.BounceInterface.rFromZRatio
        (31 / 10 * (69 / 100))).trans_le bounds.2.2.1
  have upper : LeanPool.BounceInterface.rFromZRatio (c * q) < 566 / 1000 :=
    bounds.2.2.2.trans_lt (by norm_num [LeanPool.BounceInterface.rFromZRatio])
  have energy := LeanPool.BounceInterface.energy_interval_of_r_interval
    (by norm_num) lower upper
  unfold LeanPool.BounceInterface.reflected at energy
  exact ⟨lower, upper, by grind, by grind, by grind⟩

/-- **Main: RXCJ0352 evolved window**, from the landed
BounceInterface interval. -/
theorem rxcj_evolved_window :
    ∀ {c q : Rat}, RXCJBox c q →
      -56 / 1000 < evolvedRatio c q
        ∧ evolvedRatio c q < 102 / 1000
        ∧ evolvedRatio c q * evolvedRatio c q
            < 2601 / 250000 := by
  intro c q h
  obtain ⟨hc1, hc2, hq1, hq2⟩ := h
  have bounds := LeanPool.BounceInterface.coldfront_interval
    (by norm_num : (0 : Rat) < 132 / 100) (by norm_num : (0 : Rat) < 678 / 1000)
    hc1 hc2 hq1 hq2
  rw [evolvedRatio_eq]
  have lower : (-56 / 1000 : Rat) < LeanPool.BounceInterface.rFromZRatio (c * q) :=
    (by norm_num [LeanPool.BounceInterface.rFromZRatio] :
      (-56 / 1000 : Rat) < LeanPool.BounceInterface.rFromZRatio
        (132 / 100 * (678 / 1000))).trans_le bounds.2.2.1
  have upper : LeanPool.BounceInterface.rFromZRatio (c * q) < 102 / 1000 :=
    bounds.2.2.2.trans_lt (by norm_num [LeanPool.BounceInterface.rFromZRatio])
  refine ⟨lower, upper, ?_⟩
  generalize LeanPool.BounceInterface.rFromZRatio (c * q) = r at lower upper ⊢
  by_cases sign : 0 ≤ r
  · have energy := Rat.mul_lt_mul_of_pos_left upper (by norm_num : (0 : Rat) < 102 / 1000)
    have h := Rat.mul_le_mul_of_nonneg_right upper.le sign
    grind
  · have bound : -r < (102 / 1000 : Rat) := by grind
    have energy := Rat.mul_lt_mul_of_pos_left bound (by norm_num : (0 : Rat) < 102 / 1000)
    have h := Rat.mul_le_mul_of_nonneg_right bound.le (by grind : 0 ≤ -r)
    grind

/-- **Main: RXCJ0352 sign witnesses in the input
intervals.** At centre contrast `137 / 100`, explicit
permissible pairs strictly inside
`[182 / 100, 220 / 100] × [295 / 100, 395 / 100]` keV
have squared ratios `(70 / 100) ^ 2`, `(100 / 137) ^ 2`,
and `(80 / 100) ^ 2`, and evolve to negative, zero, and
positive reflected packets. Sign is not determined by
the input measurement intervals themselves. -/
theorem rxcj_temperature_witnesses :
    132 / 100 ≤ 137 / 100 ∧ 137 / 100 ≤ 142 / 100
        ∧ RXCJTempBox (1911 / 1000) (39 / 10)
        ∧ (70 / 100 : Rat) * (70 / 100)
            = (1911 / 1000) / (39 / 10)
        ∧ RXCJBox (137 / 100) (70 / 100)
        ∧ evolvedRatio (137 / 100) (70 / 100) < 0
        ∧ RXCJTempBox (2) (18769 / 5000)
        ∧ (100 / 137 : Rat) * (100 / 137)
            = (2) / (18769 / 5000)
        ∧ RXCJBox (137 / 100) (100 / 137)
        ∧ evolvedRatio (137 / 100) (100 / 137) = 0
        ∧ RXCJTempBox (256 / 125) (16 / 5)
        ∧ (80 / 100 : Rat) * (80 / 100)
            = (256 / 125) / (16 / 5)
        ∧ RXCJBox (137 / 100) (80 / 100)
        ∧ 0 < evolvedRatio (137 / 100) (80 / 100) := by
  norm_num [RXCJTempBox, RXCJBox, evolvedRatio_eq, LeanPool.BounceInterface.rFromZRatio]

/-- **Main: ordering.** Every A3667 box point evolves
above every RXCJ0352 box point, even though the
RXCJ0352 sign is open. -/
theorem evolved_front_ordering :
    ∀ {cA qA cX qX : Rat},
      A3667Box cA qA → RXCJBox cX qX →
      evolvedRatio cX qX < evolvedRatio cA qA
        ∧ 260 / 1000 < evolvedRatio cA qA - evolvedRatio cX qX
        ∧ evolvedRatio cA qA - evolvedRatio cX qX
            < 622 / 1000 := by
  intro cA qA cX qX hA hX
  have h1 := a3667_evolved_window hA
  have h2 := rxcj_evolved_window hX
  constructor <;> grind

/-- **Main: sharp falsification thresholds** for the
evolved ratio, wrong-sign impossibility, and reflected
energy fraction below `1`. -/
theorem falsification_thresholds_sharp :
    ∀ {c q eps : Rat}, 0 < c * q →
      -1 < eps → eps < 1 →
      (evolvedRatio c q ≤ eps
          ↔ c * q ≤ (1 + eps) / (1 - eps))
        ∧ (eps ≤ evolvedRatio c q
            ↔ (1 + eps) / (1 - eps) ≤ c * q)
        ∧ ¬ (1 < c * q ∧ evolvedRatio c q ≤ 0)
        ∧ ¬ (c * q < 1 ∧ 0 ≤ evolvedRatio c q)
        ∧ evolvedRatio c q * evolvedRatio c q < 1 := by
  intro c q eps hz h1 h2
  have denominator : (0 : Rat) < c * q + 1 := by grind
  have threshold : (0 : Rat) < 1 - eps := by grind
  have signs := reflection_sign_attainment hz
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evolvedRatio_eq, LeanPool.BounceInterface.rFromZRatio,
      div_le_iff₀ denominator, le_div_iff₀ threshold]
    grind
  · rw [evolvedRatio_eq, LeanPool.BounceInterface.rFromZRatio,
      le_div_iff₀ denominator, div_le_iff₀ threshold]
    grind
  · exact fun ⟨hz1, hle⟩ => (not_lt_of_ge hle) (signs.1.mpr hz1)
  · exact fun ⟨hz1, hge⟩ => (not_lt_of_ge hge) (signs.2.1.mpr hz1)
  · rw [evolvedRatio_eq_refl]
    simpa only [LeanPool.CoupledWaveReflection.reflFrac,
      LeanPool.BounceInterface.reflectedEnergy, LeanPool.CoupledWaveReflection.reflCoeff, pow_two]
      using LeanPool.CoupledWaveReflection.reflFrac_lt_one (zL := 1) (by norm_num) hz

/-- **Main: capstone.** Target attainment, A3667
sign-decisive window, RXCJ0352 sign witnesses, front
ordering, and the evolved-ratio identification.
Candidate model only; bounce predicted, not measured. -/
theorem capstone_cold_front_evolution :
    (∀ {c q : Rat}, 0 < c * q → ∀ (A Y : Rat),
        ∃ D : Rat, frontOutLight c q A D = Y)
        ∧ (∀ {c q : Rat}, A3667Box c q →
            362 / 1000 < evolvedRatio c q
              ∧ evolvedRatio c q < 566 / 1000
              ∧ 0 < evolvedRatio c q)
        ∧ (evolvedRatio (137 / 100) (70 / 100) < 0
            ∧ evolvedRatio (137 / 100) (100 / 137) = 0
            ∧ 0 < evolvedRatio (137 / 100) (80 / 100))
        ∧ (∀ {cA qA cX qX : Rat},
            A3667Box cA qA → RXCJBox cX qX →
            evolvedRatio cX qX < evolvedRatio cA qA)
        ∧ (∀ {c q : Rat}, 0 < c * q →
            evolvedRatio c q
              = LeanPool.BounceInterface.rFromZRatio
                  (c * q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c q hz A Y
    obtain ⟨D, -, hY, -, -⟩ :=
      target_reflection_attainment hz A Y
    exact ⟨D, hY⟩
  · intro c q h
    have hw := a3667_evolved_window h
    exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
  · have h := rxcj_temperature_witnesses
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro cA qA cX qX hA hX
    exact (evolved_front_ordering hA hX).1
  · intro c q _
    exact evolvedRatio_eq c q

end

end LeanPool.ColdFrontEvolution
