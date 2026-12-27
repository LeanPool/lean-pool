/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Attainment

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

/-- A3667 box: contrast and temperature-factor bracket
as landed in BounceInterface. -/
@[expose] def A3667Box (c q : Rat) : Prop :=
  31 / 10 ≤ c ∧ c ≤ 47 / 10
    ∧ 69 / 100 ≤ q ∧ q ≤ 77 / 100

/-- RXCJ0352 box: contrast and temperature-factor
bracket as landed in BounceInterface. -/
@[expose] def RXCJBox (c q : Rat) : Prop :=
  132 / 100 ≤ c ∧ c ≤ 142 / 100
    ∧ 67 / 100 ≤ q ∧ q ≤ 87 / 100

/-- RXCJ0352 input temperature intervals themselves:
dense (inside) `2.01 ± 0.19` keV, light (outside)
`3.45 ± 0.50` keV. -/
@[expose] def RXCJTempBox (tDense tLight : Rat) : Prop :=
  182 / 100 ≤ tDense ∧ tDense ≤ 220 / 100
    ∧ 295 / 100 ≤ tLight ∧ tLight ≤ 395 / 100

/-- A temperature ratio in the A3667 squared range puts
a positive rational `q` in the A3667 bracket, by the
landed BounceInterface bound. -/
theorem a3667Box_of_temperature_ratio {c q : Rat}
    (hc1 : 31 / 10 ≤ c) (hc2 : c ≤ 47 / 10)
    (hq : 0 < q) (h1 : 10 / 21 ≤ q ^ 2)
    (h2 : q ^ 2 ≤ 10 / 17) : A3667Box c q := by
  have hb := LeanPool.BounceInterface.a3667_q_bounds hq h1 h2
  exact ⟨hc1, hc2, by grind, by grind⟩

/-- A temperature ratio in the RXCJ0352 squared range
puts a positive rational `q` in the RXCJ0352 bracket,
by the landed BounceInterface bound. -/
theorem rxcjBox_of_temperature_ratio {c q : Rat}
    (hc1 : 132 / 100 ≤ c) (hc2 : c ≤ 142 / 100)
    (hq : 0 < q) (h1 : 182 / 395 ≤ q ^ 2)
    (h2 : q ^ 2 ≤ 44 / 59) : RXCJBox c q := by
  have hb := LeanPool.BounceInterface.rxcj_q_bounds hq h1 h2
  exact ⟨hc1, hc2, by grind, by grind⟩

/-- **Main: A3667 evolved window**, from the landed
BounceInterface interval; sign decisive positive. -/
theorem a3667_evolved_window :
    ∀ {c q : Rat}, A3667Box c q →
      36 / 100 < evolvedRatio c q
        ∧ evolvedRatio c q < 57 / 100
        ∧ 0 < evolvedRatio c q
        ∧ 12 / 100 < evolvedRatio c q * evolvedRatio c q
        ∧ evolvedRatio c q * evolvedRatio c q < 33 / 100 := by
  intro c q h
  obtain ⟨hc1, hc2, hq1, hq2⟩ := h
  have hb := LeanPool.BounceInterface.a3667_measured_box
    hc1 hc2 hq1 hq2
  rw [evolvedRatio_eq]
  unfold LeanPool.BounceInterface.zRatioTemp
    LeanPool.BounceInterface.reflected at hb
  exact ⟨hb.1, hb.2.1, by grind, hb.2.2.1, hb.2.2.2⟩

/-- **Main: RXCJ0352 evolved window**, from the landed
BounceInterface interval. -/
theorem rxcj_evolved_window :
    ∀ {c q : Rat}, RXCJBox c q →
      -7 / 100 < evolvedRatio c q
        ∧ evolvedRatio c q < 11 / 100
        ∧ evolvedRatio c q * evolvedRatio c q
            < 121 / 10000 := by
  intro c q h
  obtain ⟨hc1, hc2, hq1, hq2⟩ := h
  have hb := LeanPool.BounceInterface.rxcj_measured_box
    hc1 hc2 hq1 hq2
  rw [evolvedRatio_eq]
  unfold LeanPool.BounceInterface.zRatioTemp
    LeanPool.BounceInterface.reflected at hb
  exact hb

/-- **Main: RXCJ0352 sign witnesses in the input
intervals.** At centre contrast `137 / 100`, explicit
permissible temperature pairs in
`[182 / 100, 220 / 100] × [295 / 100, 395 / 100]` keV
have squared ratios `(70 / 100) ^ 2`, `(100 / 137) ^ 2`,
and `(80 / 100) ^ 2`, and evolve to negative, zero, and
positive reflected packets. Sign is not determined by
the input measurement intervals themselves. -/
theorem rxcj_temperature_witnesses :
    132 / 100 ≤ 137 / 100 ∧ 137 / 100 ≤ 142 / 100
        ∧ RXCJTempBox (3871 / 2000) (395 / 100)
        ∧ (70 / 100 : Rat) * (70 / 100)
            = (3871 / 2000) / (395 / 100)
        ∧ RXCJBox (137 / 100) (70 / 100)
        ∧ evolvedRatio (137 / 100) (70 / 100) < 0
        ∧ RXCJTempBox (34500 / 18769) (345 / 100)
        ∧ (100 / 137 : Rat) * (100 / 137)
            = (34500 / 18769) / (345 / 100)
        ∧ RXCJBox (137 / 100) (100 / 137)
        ∧ evolvedRatio (137 / 100) (100 / 137) = 0
        ∧ RXCJTempBox (236 / 125) (295 / 100)
        ∧ (80 / 100 : Rat) * (80 / 100)
            = (236 / 125) / (295 / 100)
        ∧ RXCJBox (137 / 100) (80 / 100)
        ∧ 0 < evolvedRatio (137 / 100) (80 / 100) := by
  unfold RXCJTempBox RXCJBox
  simp only [evolvedRatio_eq]
  unfold LeanPool.BounceInterface.rFromZRatio
  refine ⟨by grind, by grind, ⟨by grind, by grind, by grind,
    by grind⟩, by grind, ⟨by grind, by grind, by grind,
    by grind⟩, by grind, ⟨by grind, by grind, by grind,
    by grind⟩, by grind, ⟨by grind, by grind, by grind,
    by grind⟩, by grind, ⟨by grind, by grind, by grind,
    by grind⟩, by grind, ⟨by grind, by grind, by grind,
    by grind⟩, by grind⟩

/-- **Main: ordering.** Every A3667 box point evolves
above every RXCJ0352 box point, even though the
RXCJ0352 sign is open. -/
theorem evolved_front_ordering :
    ∀ {cA qA cX qX : Rat},
      A3667Box cA qA → RXCJBox cX qX →
      evolvedRatio cX qX < evolvedRatio cA qA
        ∧ 25 / 100 < evolvedRatio cA qA - evolvedRatio cX qX
        ∧ evolvedRatio cA qA - evolvedRatio cX qX
            < 64 / 100 := by
  intro cA qA cX qX hA hX
  have h1 := a3667_evolved_window hA
  have h2 := rxcj_evolved_window hX
  constructor <;> grind

/-- **Main: sharp falsification thresholds** for the
evolved ratio, wrong-sign impossibility, and reflected
energy fraction below `1`. -/
theorem falsification_thresholds_sharp :
    ∀ {c q eps : Rat}, 0 < c → 0 < q →
      -1 < eps → eps < 1 →
      (evolvedRatio c q ≤ eps
          ↔ c * q ≤ (1 + eps) / (1 - eps))
        ∧ (eps ≤ evolvedRatio c q
            ↔ (1 + eps) / (1 - eps) ≤ c * q)
        ∧ ¬ (1 < c * q ∧ evolvedRatio c q ≤ 0)
        ∧ ¬ (c * q < 1 ∧ 0 ≤ evolvedRatio c q)
        ∧ evolvedRatio c q * evolvedRatio c q < 1 := by
  intro c q eps hc hq h1 h2
  have hz : (0 : Rat) < c * q := Rat.mul_pos hc hq
  have hwpos : (0 : Rat) < (1 + eps) / (1 - eps) := by
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < 1 - eps)]
    grind
  have hweq : LeanPool.BounceInterface.rFromZRatio
      ((1 + eps) / (1 - eps)) = eps := by
    unfold LeanPool.BounceInterface.rFromZRatio
    grind
  have hmono : ∀ w : Rat, 0 < w →
      (LeanPool.BounceInterface.rFromZRatio (c * q)
          ≤ LeanPool.BounceInterface.rFromZRatio w
        ↔ c * q ≤ w)
      ∧ (LeanPool.BounceInterface.rFromZRatio w
          ≤ LeanPool.BounceInterface.rFromZRatio (c * q)
        ↔ w ≤ c * q) := by
    intro w hw
    constructor
    · constructor
      · intro hle
        by_cases hzw : c * q ≤ w
        · exact hzw
        · have hlt :=
            LeanPool.BounceInterface.rFromZRatio_mono
              w (c * q) hw (by grind)
          grind
      · intro hzw
        by_cases heq : c * q = w
        · rw [heq]
          grind
        · have hlt :=
            LeanPool.BounceInterface.rFromZRatio_mono
              (c * q) w hz (by grind)
          grind
    · constructor
      · intro hle
        by_cases hwz : w ≤ c * q
        · exact hwz
        · have hlt :=
            LeanPool.BounceInterface.rFromZRatio_mono
              (c * q) w hz (by grind)
          grind
      · intro hwz
        by_cases heq : w = c * q
        · rw [heq]
          grind
        · have hlt :=
            LeanPool.BounceInterface.rFromZRatio_mono
              w (c * q) hw (by grind)
          grind
  have hm := hmono _ hwpos
  rw [hweq] at hm
  have hsign := reflection_sign_attainment hc hq
  have hlt1 : evolvedRatio c q < 1 := by
    rw [evolvedRatio_eq]
    unfold LeanPool.BounceInterface.rFromZRatio
    rw [Rat.div_lt_iff (by grind : (0 : Rat) < c * q + 1)]
    grind
  have hgt : -1 < evolvedRatio c q := by
    rw [evolvedRatio_eq]
    unfold LeanPool.BounceInterface.rFromZRatio
    rw [Rat.lt_div_iff (by grind : (0 : Rat) < c * q + 1)]
    grind
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [evolvedRatio_eq]; exact hm.1
  · rw [evolvedRatio_eq]; exact hm.2
  · rintro ⟨hz1, hle⟩
    have hpos := hsign.1.mpr hz1
    grind
  · rintro ⟨hz1, hge⟩
    have hneg := hsign.2.1.mpr hz1
    grind
  · by_cases hsign' : 0 ≤ evolvedRatio c q
    · by_cases hzero : evolvedRatio c q = 0
      · rw [hzero]; grind
      · have h := Rat.mul_lt_mul_of_pos_right hlt1
          (show (0 : Rat) < evolvedRatio c q by grind)
        grind
    · have h := Rat.mul_lt_mul_of_pos_right
        (show -(evolvedRatio c q) < 1 by grind)
        (show (0 : Rat) < -(evolvedRatio c q) by grind)
      have hsq : evolvedRatio c q * evolvedRatio c q
          = -(evolvedRatio c q) * -(evolvedRatio c q) := by
        grind
      grind

/-- **Main: capstone.** Target attainment, A3667
sign-decisive window, RXCJ0352 sign witnesses, front
ordering, and the evolved-ratio identification.
Candidate model only; bounce predicted, not measured. -/
theorem capstone_cold_front_evolution :
    (∀ {c q : Rat}, 0 < c → 0 < q → ∀ (A Y : Rat),
        ∃ D : Rat, frontOutLight c q A D = Y)
        ∧ (∀ {c q : Rat}, A3667Box c q →
            36 / 100 < evolvedRatio c q
              ∧ evolvedRatio c q < 57 / 100
              ∧ 0 < evolvedRatio c q)
        ∧ (evolvedRatio (137 / 100) (70 / 100) < 0
            ∧ evolvedRatio (137 / 100) (100 / 137) = 0
            ∧ 0 < evolvedRatio (137 / 100) (80 / 100))
        ∧ (∀ {cA qA cX qX : Rat},
            A3667Box cA qA → RXCJBox cX qX →
            evolvedRatio cX qX < evolvedRatio cA qA)
        ∧ (∀ {c q : Rat}, 0 < c → 0 < q →
            evolvedRatio c q
              = LeanPool.BounceInterface.rFromZRatio
                  (c * q)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro c q hc hq A Y
    obtain ⟨D, -, hY, -, -⟩ :=
      target_reflection_attainment hc hq A Y
    exact ⟨D, hY⟩
  · intro c q h
    have hw := a3667_evolved_window h
    exact ⟨hw.1, hw.2.1, hw.2.2.1⟩
  · have h := rxcj_temperature_witnesses
    exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
      h.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro cA qA cX qX hA hX
    exact (evolved_front_ordering hA hX).1
  · intro c q _ _
    exact evolvedRatio_eq c q

end

end LeanPool.ColdFrontEvolution
