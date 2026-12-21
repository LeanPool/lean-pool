/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Nat.PadicValNat

/-! # Cubic Two Adic Radius -/

@[expose] public section

namespace U1.N5
open Filter
open scoped Topology PadicInt

noncomputable section

theorem dyadicResidue_dist_le {s : ℕ} {a b : ℤ_[2]}
    (h : PadicInt.toZModPow s a = PadicInt.toZModPow s b) : dist a b ≤ (2 : ℝ) ^ (-(s : ℤ)) :=
  by
  have hmem : a - b ∈ RingHom.ker (PadicInt.toZModPow s) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow] at hmem
  simpa only [dist_eq_norm, Nat.cast_ofNat] using
    (PadicInt.norm_le_pow_iff_mem_span_pow (a - b) s).mpr hmem

theorem dyadicResidue_eq_of_dist_le {s : ℕ} {a b : ℤ_[2]}
    (h : dist a b ≤ (2 : ℝ) ^ (-(s : ℤ))) : PadicInt.toZModPow s a = PadicInt.toZModPow s b :=
  by
  have hmem :=
    (PadicInt.norm_le_pow_iff_mem_span_pow (a - b) s).mp
      (by simpa only [dist_eq_norm, Nat.cast_ofNat] using h)
  rwa [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero] at hmem

/-- Functions of a fixed number of residue digits are continuous. -/
theorem continuous_dyadicResidue (s : ℕ) (g : ZMod (2 ^ s) → ℝ) :
    Continuous (fun a : ℤ_[2] => g (PadicInt.toZModPow s a)) :=
  by
  refine Metric.continuous_iff.mpr fun a ε hε => ⟨(2 : ℝ) ^ (-(s : ℤ)), zpow_pos zero_lt_two _, ?_⟩
  intro b hb
  rw [dyadicResidue_eq_of_dist_le hb.le, dist_self]
  exact hε

/-- Stabilization in each finite residue quotient implies 2-adic convergence. -/
theorem tendsto_twoAdic_of_eventually_digits {α : Type*} {l : Filter α} {a : ℤ_[2]}
    {f : α → ℤ_[2]}
    (h : ∀ s, ∀ᶠ i in l, PadicInt.toZModPow s (f i) = PadicInt.toZModPow s a) :
    Tendsto f l (𝓝 a) :=
  by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨s, hs⟩ := PadicInt.exists_pow_neg_lt 2 hε
  exact (h s).mono fun _ hi => (dyadicResidue_dist_le hi).trans_lt hs

/-- Positive integer lifts of the germ, with an additive term ensuring that
the same lifts diverge in the ordinary order. -/
def ordinaryTwoAdicLift (a : ℤ_[2]) (j : ℕ) : ℕ :=
  (PadicInt.toZModPow j a).val + 2 ^ j

theorem ordinaryTwoAdicLift_digit (a : ℤ_[2]) {s j : ℕ} (hsj : s ≤ j) :
    PadicInt.toZModPow s (ordinaryTwoAdicLift a j : ℤ_[2]) = PadicInt.toZModPow s a :=
  by
  have hdvd := pow_dvd_pow (2 : ℕ) hsj
  have hpow : ((2 ^ j : ℕ) : ZMod (2 ^ s)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  rw [map_natCast, ordinaryTwoAdicLift, Nat.cast_add, hpow, add_zero, ←
    ZMod.cast_natCast hdvd, ZMod.natCast_zmod_val]
  exact PadicInt.cast_toZModPow s j hsj a

theorem tendsto_ordinaryTwoAdicLift_atTop (a : ℤ_[2]) :
    Tendsto (ordinaryTwoAdicLift a) atTop atTop :=
  tendsto_atTop_mono (fun j => Nat.lt_two_pow_self.le.trans (Nat.le_add_left (2 ^ j) _))
    tendsto_id

theorem tendsto_ordinaryTwoAdicLift_twoAdic (a : ℤ_[2]) :
    Tendsto (fun j => (ordinaryTwoAdicLift a j : ℤ_[2])) atTop (𝓝 a) :=
  tendsto_twoAdic_of_eventually_digits fun s =>
    (eventually_ge_atTop s).mono fun _ hj => ordinaryTwoAdicLift_digit a hj

theorem exists_twoAdic_nonzero_digit {a : ℤ_[2]} (ha : a ≠ 0) :
    ∃ s, PadicInt.toZModPow s a ≠ 0 := by
  by_contra! h
  apply ha
  exact PadicInt.ext_of_toZModPow.mp fun s => (h s).trans (map_zero _).symm

theorem twoAdic_natCast_digit_eq_zero_iff (R s : ℕ) :
    PadicInt.toZModPow s (R : ℤ_[2]) = 0 ↔ 2 ^ s ∣ R := by
  rw [map_natCast, ZMod.natCast_eq_zero_iff]

theorem twoPowerDivisor_isGreatest (R : ℕ) (hR : 0 < R) :
    IsGreatest {b : ℕ | ∃ s : ℕ, b = 2 ^ s ∧ b ∣ R} (2 ^ multiplicity 2 R) :=
  by
  refine ⟨⟨_, rfl, pow_multiplicity_dvd 2 R⟩, ?_⟩
  rintro _ ⟨s, rfl, hdvd⟩
  exact
    Nat.pow_le_pow_right (by decide)
      ((Nat.finiteMultiplicity_iff.mpr ⟨by decide, hR⟩).le_multiplicity_of_pow_dvd hdvd)

theorem twoPowerDivisor_le_of_not_dvd {R s : ℕ} (h : ¬(2 ^ s ∣ R)) :
    (2 : ℕ) ^ multiplicity 2 R ≤ 2 ^ s :=
  by
  apply Nat.pow_le_pow_right (by decide)
  exact le_of_lt (lt_of_not_ge fun hs => h (pow_dvd_of_le_multiplicity hs))

theorem tendsto_twoAdic_natCast_zero_of_twoPowerDivisor {α : Type*} {l : Filter α} {R : α → ℕ}
    (h : Tendsto (fun i => 2 ^ multiplicity 2 (R i) : α → ℕ) l atTop) :
    Tendsto (fun i => (R i : ℤ_[2])) l (𝓝 0) :=
  by
  refine tendsto_twoAdic_of_eventually_digits fun s => ?_
  filter_upwards [h.eventually_ge_atTop (2 ^ s)] with i hi
  rw [map_zero, twoAdic_natCast_digit_eq_zero_iff]
  apply pow_dvd_of_le_multiplicity
  change 2 ^ s ≤ 2 ^ multiplicity 2 (R i) at hi
  exact (Nat.pow_le_pow_iff_right (by decide : (1 : ℕ) < 2)).mp hi

theorem tendsto_twoAdic_dyadic_zero :
    Tendsto (fun j : ℕ => ((2 ^ j : ℕ) : ℤ_[2])) atTop (𝓝 0) :=
  by
  apply tendsto_twoAdic_of_eventually_digits
  intro s
  filter_upwards [eventually_ge_atTop s] with j hj
  rw [map_zero, twoAdic_natCast_digit_eq_zero_iff]
  exact pow_dvd_pow 2 hj

end
end U1.N5
