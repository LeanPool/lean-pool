/-
Copyright (c) 2026 Joseph Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Bolle
-/

module

public import LeanPool.BounceInterface.Predictions
public import LeanPool.BounceInterface.C19

/-!
# Cold-front intervals under declared uncertainty

Joe approved derive-all 2026-12-26. Gate first:
derive-all-2026-12-26/gate.py. Candidate only, predicted
not measured.

Extension beyond point predictions, and extension beyond the
cited Zenodo record 10.5281/zenodo.25661461: the sign and
uncertainty scenarios in this file are not in that record.
Contrast and temperature ratio carry intervals, bounce,
reflected energy and transmitted energy intervals follow by
monotonicity, sign stability is proved or refuted per front.
The 10 percent scenario below is a DECLARED illustrative
uncertainty scenario, not observational error bars and not
observations (none are claimed here). Result: A3667 sign stable
positive under scenario, RXCJ0352 sign NOT determined under
scenario, its interval straddles zero. That asymmetry is a
falsifiable statement about which front can carry a sign test.
Bounce sign, energy conservation and bounds themselves are in
Interface/Bounds and are used, not reproved.
-/

namespace LeanPool.BounceInterface

public section

/-- Sign of bounce from impedance ratio alone. -/
theorem r_pos_of_z_gt_one {z : Rat} (h : 1 < z) :
    0 < rFromZRatio z := by
  unfold rFromZRatio
  rw [Rat.lt_div_iff (by grind : (0:Rat) < z + 1)]
  grind

theorem r_neg_of_z_lt_one {z : Rat} (h0 : 0 < z) (h : z < 1) :
    rFromZRatio z < 0 := by
  unfold rFromZRatio
  rw [Rat.div_lt_iff (by grind : (0:Rat) < z + 1)]
  grind

theorem r_zero_of_z_one : rFromZRatio 1 = 0 := by
  unfold rFromZRatio; grind

/-- Reciprocal ratio flips sign, same reflected energy. -/
theorem r_reciprocal {z : Rat} (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) :
    rFromZRatio (1 / z) = - rFromZRatio z := by
  unfold rFromZRatio; grind

theorem reflected_reciprocal {z : Rat} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) :
    reflected (rFromZRatio (1 / z)) = reflected (rFromZRatio z) := by
  rw [r_reciprocal hz hz1]; simp [reflected] <;> grind

/-- Energy interval from positive bounce interval. -/
theorem energy_interval_of_r_interval {r lo hi : Rat}
    (hlo : 0 ≤ lo) (h1 : lo < r) (h2 : r < hi) :
    lo * lo < reflected r ∧ reflected r < hi * hi
    ∧ 1 - hi * hi < transmitted r ∧ transmitted r < 1 - lo * lo := by
  have hr : 0 < r := by grind
  have hhi : 0 < hi := by grind
  have e1 : lo * lo < r * r := by
    by_cases hz : lo = 0
    · rw [hz]; simp
      exact Rat.mul_pos hr hr
    · have hpos : 0 < lo := by grind
      have m1 := Rat.mul_lt_mul_of_pos_right h1 hpos
      have m2 := Rat.mul_lt_mul_of_pos_left h1 hr
      grind
  have e2 : r * r < hi * hi := by
    have m1 := Rat.mul_lt_mul_of_pos_right h2 hr
    have m2 := Rat.mul_lt_mul_of_pos_left h2 hhi
    grind
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [reflected, transmitted] <;> grind

/-- Temperature interval propagation: contrast and q in
positive intervals force z and bounce intervals. -/
theorem coldfront_interval {c q clo chi qlo qhi : Rat}
    (hclo : 0 < clo) (hqlo : 0 < qlo)
    (hc1 : clo ≤ c) (hc2 : c ≤ chi)
    (hq1 : qlo ≤ q) (hq2 : q ≤ qhi) :
    clo * qlo ≤ zRatioTemp c q ∧ zRatioTemp c q ≤ chi * qhi
    ∧ rFromZRatio (clo * qlo) ≤ rFromZRatio (zRatioTemp c q)
    ∧ rFromZRatio (zRatioTemp c q) ≤ rFromZRatio (chi * qhi) := by
  have hc : 0 < c := by grind
  have hq : 0 < q := by grind
  have hz1 : clo * qlo ≤ c * q := by
    have m1 := Rat.mul_le_mul_of_nonneg_right hc1 (by grind : 0 ≤ qlo)
    have m2 := Rat.mul_le_mul_of_nonneg_left hq1 (by grind : 0 ≤ c)
    grind
  have hz2 : c * q ≤ chi * qhi := by
    have m1 := Rat.mul_le_mul_of_nonneg_right hc2 (by grind : 0 ≤ q)
    have m2 := Rat.mul_le_mul_of_nonneg_left hq2 (by grind : 0 ≤ chi)
    grind
  have mono : ∀ a b : Rat, 0 < a → a ≤ b →
      rFromZRatio a ≤ rFromZRatio b := by
    intro a b ha hab
    by_cases he : a = b
    · rw [he]; exact Rat.le_refl
    · have hlt : a < b := by grind
      have := rFromZRatio_mono a b ha hlt
      grind
  refine ⟨hz1, hz2, ?_, ?_⟩
  · exact mono _ _ (Rat.mul_pos hclo hqlo) hz1
  · exact mono _ _ (Rat.mul_pos hc hq) hz2

/-- A3667 under declared 10 percent scenario: contrast in
[351/100, 429/100], q bracket [69/100, 77/100] (from
q^2 in 9/10..11/10 of 41/77, bracket checked by squares in
gate). Bounce in (41/100, 54/100), sign stable positive,
reflected energy in (168/1000, 292/1000). -/
theorem a3667_scenario {c q : Rat}
    (hc1 : 351 / 100 ≤ c) (hc2 : c ≤ 429 / 100)
    (hq1 : 69 / 100 ≤ q) (hq2 : q ≤ 77 / 100) :
    41 / 100 < rFromZRatio (zRatioTemp c q)
    ∧ rFromZRatio (zRatioTemp c q) < 54 / 100
    ∧ 168 / 1000 < reflected (rFromZRatio (zRatioTemp c q))
    ∧ reflected (rFromZRatio (zRatioTemp c q)) < 292 / 1000 := by
  have hiv := coldfront_interval (c := c) (q := q)
    (clo := 351/100) (chi := 429/100) (qlo := 69/100) (qhi := 77/100)
    (by grind) (by grind) hc1 hc2 hq1 hq2
  have hlo : (41:Rat) / 100 < rFromZRatio (351/100 * (69/100)) := by
    unfold rFromZRatio; grind
  have hhi : rFromZRatio (429/100 * (77/100)) < 54 / 100 := by
    unfold rFromZRatio; grind
  have hr1 : 41 / 100 < rFromZRatio (zRatioTemp c q) := by grind
  have hr2 : rFromZRatio (zRatioTemp c q) < 54 / 100 := by grind
  have he := energy_interval_of_r_interval (lo := 41/100)
    (hi := 54/100) (by grind) hr1 hr2
  refine ⟨hr1, hr2, ?_, ?_⟩ <;> grind

/-- RXCJ0352 under same declared scenario: contrast in
[1233/1000, 1507/1000], q bracket [724/1000, 801/1000].
Bounce in (-6/100, 10/100) and reflected energy below
1/100, but sign is not determined (next theorem). -/
theorem rxcj0352_scenario {c q : Rat}
    (hc1 : 1233 / 1000 ≤ c) (hc2 : c ≤ 1507 / 1000)
    (hq1 : 724 / 1000 ≤ q) (hq2 : q ≤ 801 / 1000) :
    -6 / 100 < rFromZRatio (zRatioTemp c q)
    ∧ rFromZRatio (zRatioTemp c q) < 10 / 100
    ∧ reflected (rFromZRatio (zRatioTemp c q)) < 1 / 100 := by
  have hiv := coldfront_interval (c := c) (q := q)
    (clo := 1233/1000) (chi := 1507/1000)
    (qlo := 724/1000) (qhi := 801/1000)
    (by grind) (by grind) hc1 hc2 hq1 hq2
  have hlo : (-6:Rat) / 100
      < rFromZRatio (1233/1000 * (724/1000)) := by
    unfold rFromZRatio; grind
  have hhi : rFromZRatio (1507/1000 * (801/1000)) < 10 / 100 := by
    unfold rFromZRatio; grind
  have hr1 : -6 / 100 < rFromZRatio (zRatioTemp c q) := by grind
  have hr2 : rFromZRatio (zRatioTemp c q) < 10 / 100 := by grind
  have key : ∀ r : Rat, -6 / 100 < r → r < 10 / 100 →
      reflected r < 1 / 100 := by
    intro r hr1' hr2'
    by_cases hsign : 0 ≤ r
    · by_cases hz : r = 0
      · simp [reflected, hz] <;> grind
      · have he := energy_interval_of_r_interval (r := r) (lo := 0)
          (hi := 10/100) (by grind) (by grind) hr2'
        simp [reflected] at he ⊢; grind
    · have hneg : 0 < -r := by grind
      have hlt : -r < 10 / 100 := by grind
      have m1 := Rat.mul_lt_mul_of_pos_right hlt hneg
      have m2 := Rat.mul_lt_mul_of_pos_left hlt (by grind : (0:Rat) < 10/100)
      simp [reflected]; grind
  have hE := key _ hr1 hr2
  exact ⟨hr1, hr2, hE⟩

/-- Sign instability witness, declared scenario only (extension
beyond the cited Zenodo record, not an observation): scenario
interval endpoints give opposite bounce signs, so no sign
claim survives the scenario. -/
theorem rxcj0352_sign_not_determined :
    rFromZRatio (1233/1000 * (724/1000)) < 0
    ∧ 0 < rFromZRatio (1507/1000 * (801/1000)) := by
  constructor <;> unfold rFromZRatio <;> grind

/-- Declared-scenario sign stability (extension beyond the
cited Zenodo record, not an observation): the A3667 scenario
lower endpoint has positive coefficient. -/
theorem a3667_sign_stable :
    0 < rFromZRatio (351/100 * (69/100)) := by
  unfold rFromZRatio; grind

end

end LeanPool.BounceInterface
