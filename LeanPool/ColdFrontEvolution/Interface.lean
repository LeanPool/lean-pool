/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ColdFrontEvolution.Evolution

/-!
# Sharp-interface matching

The outgoing amplitudes combine the left and right sharp responses of
BounceInterface. This module checks the matching and flux conditions for the
pair and derives its one-sided and impedance-readout consequences.
-/

namespace LeanPool.ColdFrontEvolution

public section

/--
Pressure matching at the front: light-side pressure with the outgoing amplitude equals
dense-side pressure.
-/
theorem out_pressure_match {z : Rat} (hz : z + 1 ≠ 0)
    (a d : Rat) : a + outLight z a d = outDense z a d + d := by
  have hT := transmit_eq_one_add_reflect hz
  have hC := cross_eq_one_sub_reflect hz
  unfold outLight outDense
  grind

/-- Velocity matching at the front: light-side velocity equals dense-side velocity. -/
theorem out_velocity_match {z : Rat} (hz : z ≠ 0)
    (hz1 : z + 1 ≠ 0) (a d : Rat) : a - outLight z a d = (outDense z a d - d) / z := by
  have left := LeanPool.BounceInterface.matching_of_reflect_transmit 1 z (by grind) hz hz1
  have right := LeanPool.BounceInterface.matching_of_reflect_transmit z 1 hz (by grind) (by grind)
  have hl := left.flow
  have hr := right.flow
  rw [LeanPool.BounceInterface.reflect_swap_eq_neg 1 z] at hr
  simp only [outLight, outDense, reflectCoeff_eq_sharp, crossCoeff_eq_sharp, transmitCoeff]
  grind

/--
**Main: interface matching is unique.** For positive impedance ratio, the outgoing pair
produced by the step is the unique pair matching pressure and velocity across the front.
This recovers the shared sharp matching law for the rational lattice update.
-/
theorem interface_matching_unique : ∀ {z : Rat} (_hz : 0 < z) (a d x y : Rat),
    a + outLight z a d = outDense z a d + d
      ∧ a - outLight z a d = (outDense z a d - d) / z
      ∧ (a + x = y + d → a - x = (y - d) / z →
        x = outLight z a d ∧ y = outDense z a d) := by
  intro z hz a d x y
  refine ⟨out_pressure_match (by grind) a d,
    out_velocity_match (by grind) (by grind) a d, ?_⟩
  intro hp hv
  have hmPressure := out_pressure_match (z := z) (by grind) a d
  have hmVelocity := out_velocity_match (z := z) (by grind) (by grind) a d
  have hzNonzero : z ≠ 0 := by grind
  have hzSum : z + 1 ≠ 0 := by grind
  constructor <;> grind

/--
Flux continuity at the front: signed flux arriving from the light side equals signed
flux leaving into the dense side, for the matched outgoing pair.
-/
theorem interface_flux_continuous {z : Rat}
    (hz : z ≠ 0) (hz1 : z + 1 ≠ 0) (a d : Rat) : a * a - outLight z a d * outLight z a d
      = (outDense z a d * outDense z a d - d * d) / z := by
  have h := interface_energy hz hz1 a d
  grind

/--
One-sided incidence from the light side: reflected amplitude is `R * a`, transmitted is
`T * a`. These are the amplitudes the packet attainment exhibits in an evolved state.
-/
theorem one_sided_light (z a : Rat) : outLight z a 0 = reflectCoeff z * a
      ∧ outDense z a 0 = transmitCoeff z * a := by
  unfold outLight outDense
  constructor <;> grind

/--
One-sided incidence from the dense side: the amplitude returned into the dense side is
`-R * d` (reflection with the opposite sign, as it must be from the other side) and the
amplitude crossing to the light side is `cross * d`.
-/
theorem one_sided_dense (z d : Rat) : outLight z 0 d = crossCoeff z * d
      ∧ outDense z 0 d = -reflectCoeff z * d := by
  unfold outLight outDense
  constructor <;> grind

/--
Two-sided superposition at the interface: the outgoing pair is the sum of the two one-
sided responses.
-/
theorem out_superposition (z a d : Rat) : outLight z a d
        = reflectCoeff z * a + crossCoeff z * d ∧ outDense z a d
        = transmitCoeff z * a - reflectCoeff z * d :=
  ⟨rfl, rfl⟩

/--
Reflected plus transmitted flux fractions partition the incident flux exactly, and
neither exceeds it, at positive impedance ratio.
-/
theorem energy_fractions_partition {z : Rat}
    (hz : 0 < z) : reflectCoeff z * reflectCoeff z
        + transmitCoeff z * transmitCoeff z / z = 1
      ∧ reflectCoeff z * reflectCoeff z ≤ 1 ∧ transmitCoeff z * transmitCoeff z / z ≤ 1
      ∧ 0 ≤ reflectCoeff z * reflectCoeff z
      ∧ 0 ≤ transmitCoeff z * transmitCoeff z / z := by
  have h1 := reflect_sq_add_transmitted
    (z := z) (by grind)
  have h2 := transmit_sq_div (z := z) (by grind)
    (by grind)
  have h3 := sq_nonneg (reflectCoeff z)
  have h4 : 0 ≤ transmitCoeff z * transmitCoeff z / z :=
    div_nonneg_of_nonneg_of_pos
      (sq_nonneg _) hz
  grind

/-- No reflection and identity transmission exactly at matching, and only there. -/
theorem matched_iff {z : Rat} (hz : 0 < z) : (reflectCoeff z = 0 ∧ transmitCoeff z = 1)
      ↔ z = 1 := by
  have h := reflect_zero_iff hz
  have ht := transmit_eq_one_add_reflect
    (z := z) (by grind)
  constructor
  · intro hcon
    exact h.mp hcon.1
  · intro hz1
    rw [hz1] at ht ⊢
    unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio transmitCoeff
      LeanPool.BounceInterface.transmit
    constructor <;> grind

/--
Sign regimes in one statement: reflection sign is the sign of `z - 1`, transmission is
in `(0, 2)` and above `1` iff `z > 1`, and reflection lies in `(-1, 1)`.
-/
theorem sign_regimes {z : Rat} (hz : 0 < z) : (0 < reflectCoeff z ↔ 1 < z)
      ∧ (reflectCoeff z < 0 ↔ z < 1) ∧ (reflectCoeff z = 0 ↔ z = 1)
      ∧ -1 < reflectCoeff z ∧ reflectCoeff z < 1
      ∧ 0 < transmitCoeff z ∧ transmitCoeff z < 2 ∧ (1 < transmitCoeff z ↔ 1 < z) :=
  ⟨reflect_pos_iff hz, reflect_neg_iff hz, reflect_zero_iff hz, neg_one_lt_reflect hz,
    reflect_lt_one hz, transmit_pos hz, transmit_lt_two hz, transmit_gt_one_iff hz⟩

/--
Identifiability: the impedance ratio is recovered exactly from the reflection
coefficient, and distinct positive ratios give distinct reflections, so an attained
reflected packet identifies `z = c * q` against retuning.
-/
theorem identifiability {z : Rat} (hz : 0 < z) :
    impedanceFromReflect (reflectCoeff z) = z ∧ ∀ w : Rat, 0 < w →
        reflectCoeff w = reflectCoeff z → w = z := by
  constructor
  · exact impedanceFromReflect_reflect (by grind)
      (by grind)
  · intro w hw h
    exact reflect_injective hw hz h

/--
Quantitative rigid limit: for any tolerance `eps > 0`, every sufficiently large
impedance ratio reflects within `eps` of total reflection `+1`, with the explicit
threshold `z ≥ 2 / eps`. Total reflection itself is not attained at any finite ratio.
-/
theorem rigid_limit {eps z : Rat} (heps : 0 < eps)
    (hz : 0 < z) (hlarge : 2 / eps ≤ z) :
    1 - eps ≤ reflectCoeff z ∧ reflectCoeff z < 1 := by
  have hlt := reflect_lt_one hz
  have hdiff : 1 - reflectCoeff z = 2 / (z + 1) := by
    unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio
    grind
  have hle : 2 / (z + 1) ≤ eps := by
    rw [div_le_iff_of_pos (by grind : (0 : Rat) < z + 1)]
    have h1 : 2 ≤ eps * z := by
      have h2 := mul_le_mul_of_nonneg_left hlarge
        (show (0 : Rat) ≤ eps by grind)
      have h3 : eps * (2 / eps) = 2 := by grind
      grind
    grind
  grind

/--
Quantitative pressure-release limit: for any tolerance `eps > 0`, every sufficiently
small positive impedance ratio reflects within `eps` of `-1`, with the explicit
threshold `z ≤ eps / 2`.
-/
theorem pressure_release_limit {eps z : Rat}
    (heps : 0 < eps) (hz : 0 < z)
    (hsmall : z ≤ eps / 2) : -1 < reflectCoeff z ∧ reflectCoeff z ≤ -1 + eps := by
  have hgt := neg_one_lt_reflect hz
  have hdiff : reflectCoeff z + 1 = 2 * z / (z + 1) := by
    unfold reflectCoeff LeanPool.BounceInterface.rFromZRatio
    grind
  have hle : 2 * z / (z + 1) ≤ eps := by
    rw [div_le_iff_of_pos (by grind : (0 : Rat) < z + 1)]
    have hprod := Rat.mul_pos heps hz
    grind
  grind

/--
Reflection is strictly increasing in contrast at fixed positive temperature factor: a
denser front reflects more, with no plateau to hide in.
-/
theorem reflect_strictMono_contrast {c₁ c₂ q : Rat}
    (hc : 0 < c₁) (hq : 0 < q) (h : c₁ < c₂) :
    reflectCoeff (c₁ * q) < reflectCoeff (c₂ * q) := by
  apply reflect_strictMono (Rat.mul_pos hc hq)
  exact mul_lt_mul_of_nonneg_of_pos h hq

/-- Reflection is strictly increasing in temperature factor at fixed positive contrast. -/
theorem reflect_strictMono_tempFactor {c q₁ q₂ : Rat}
    (hc : 0 < c) (hq : 0 < q₁) (h : q₁ < q₂) :
    reflectCoeff (c * q₁) < reflectCoeff (c * q₂) := by
  apply reflect_strictMono (Rat.mul_pos hc hq)
  have h1 := mul_lt_mul_of_nonneg_of_pos h hc
  grind

end

end LeanPool.ColdFrontEvolution
