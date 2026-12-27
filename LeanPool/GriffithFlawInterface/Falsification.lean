/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Attainment
public import LeanPool.GriffithFlawInterface.Basic
public import LeanPool.GriffithFlawInterface.Evolution
public import LeanPool.GriffithFlawInterface.Interval
public import LeanPool.GriffithFlawInterface.Regimes

/-! # Readout obstructions and specimen exit

Different widths can share the same energy, barrier, or critical-stress-squared
readout when the model parameters vary. The obstructions below use the
normalized slope and energy laws. The subcritical capstone concerns those laws and the declared
orbit below the critical width with positive gain. With positive gain, the extended orbit
eventually stays above the upper specimen boundary from a supercritical start and stays at
nonpositive width from a subcritical start.
-/

namespace LeanPool.GriffithFlawInterface

public section

theorem energy_witness_zero :
    energy 1 1 1 0 = 0 := by
  unfold energy drive; grind

theorem energy_witness_two :
    energy 1 1 1 2 = 0 := by
  unfold energy drive; grind

theorem barrier_witness_one : barrier 1 1 1 = 1 := by
  unfold barrier; grind

theorem barrier_witness_two : barrier 2 1 2 = 1 := by
  unfold barrier; grind

theorem critStressSq_witness_one :
    critStressSq 1 1 1 = 1 := by
  unfold critStressSq; grind

theorem critStressSq_witness_two :
    critStressSq 2 1 2 = 1 := by
  unfold critStressSq; grind

/-! ## Main declarations -/

theorem degeneracy_obstruction :
    (¬ ∃ f : Rat → Rat, ∀ sigma : Rat, 0 ≤ sigma
        → f (energy 1 1 1 sigma) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ s E g sigma : Rat, 0 < s
        → 0 < E → 0 < g → 0 ≤ sigma
        → f (barrier s E g) = sigma) ∧
    (¬ ∃ f : Rat → Rat, ∀ E g sigma : Rat, 0 < E
        → 0 < g → 0 < sigma
        → f (critStressSq E g sigma) = sigma) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h1 := hf 0 (by grind)
    have h2 := hf 2 (by grind)
    rw [energy_witness_zero] at h1
    rw [energy_witness_two] at h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1 1 1 (by grind) (by grind) (by grind)
      (by grind)
    have h2 := hf 2 1 2 (1 / 4) (by grind) (by grind)
      (by grind) (by grind)
    rw [barrier_witness_one] at h1
    rw [barrier_witness_two] at h2
    grind
  · rintro ⟨f, hf⟩
    have h1 := hf 1 1 1 (by grind) (by grind) (by grind)
    have h2 := hf 2 1 2 (by grind) (by grind) (by grind)
    rw [critStressSq_witness_one] at h1
    rw [critStressSq_witness_two] at h2
    grind

theorem falsification_kill_criteria :
    ∀ {s E g H sigma : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 < sigma),
    (∀ y : Rat, barrier s E g < y
        → energy s E g sigma ≠ y) ∧
    (sigma < critWidth s E g → 0 < slope s E g sigma
        ∧ ¬ slope s E g sigma < 0) ∧
    (critWidth s E g < sigma → slope s E g sigma < 0
        ∧ ¬ 0 < slope s E g sigma) ∧
    (∀ r : Rat, critStressSq E g sigma = r
        → recSigma E g r = sigma
          ∧ (r ≠ s ^ 2 → sigma ≠ critWidth s E g)) ∧
    (∀ r : Rat, critStressSq E g sigma < r
        → recSigma E g r < sigma) ∧
    (∀ r : Rat, 0 < r → r < critStressSq E g sigma
        → sigma < recSigma E g r) ∧
    (∀ a : Rat, slope 0 E g a = 2 * g
        ∧ 0 < slope 0 E g a) ∧
    barrier s E g = g * critWidth s E g ∧
    drive s E * critWidth s E g = g ∧
    (H ≤ critWidth s E g → ∀ w : Rat, w < H
        → 0 < slope s E g w) := by
  intro s E g H sigma hs hE hg _hH hsg
  refine ⟨fun y hy h => ?_,
    fun h => ⟨(slope_pos_iff hs hE).mpr h, by
      have h2 := (slope_pos_iff hs hE).mpr h; grind⟩,
    fun h => ⟨(slope_neg_iff hs hE).mpr h, by
      have h2 := (slope_neg_iff hs hE).mpr h; grind⟩,
    fun r hr => ⟨by
        rw [← hr]
        exact recSigma_critStressSq hE hg hsg,
      fun hr2 hcrit => ?_⟩,
    fun r hr => ?_,
    fun r hr0 hr => ?_,
    fun a => ⟨slope_zero_stress, by
      rw [slope_zero_stress]; grind⟩,
    barrier_eq_g_mul_critWidth hs hE,
    drive_mul_critWidth hs hE,
    fun h => specimen_no_flip hs hE h⟩
  · have hle := energy_le_barrier (g := g) (a := sigma) hs hE
    grind
  · have h2 := (sigma_critical_iff hs hE hg hsg).mp hcrit
    grind
  · have hpos := critStressSq_pos hE hg hsg
    have h := recSigma_strictAnti hE hg hpos
      (by grind : (0 : Rat) < r) hr
    rw [recSigma_critStressSq hE hg hsg] at h
    exact h
  · have hpos := critStressSq_pos hE hg hsg
    have h := recSigma_strictAnti hE hg hr0 hpos hr
    rw [recSigma_critStressSq hE hg hsg] at h
    exact h

theorem capstone_griffith_flaw :
    ∀ {s E g H sigma lam : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hg : 0 < g) (_hH : 0 < H) (_hsg : 0 < sigma)
    (_hlt : sigma < critWidth s E g) (_hH2 : sigma < H)
    (_hlam : 0 < lam),
    0 < critWidth s E g ∧ 0 < slope s E g sigma ∧
    0 < margin s E g sigma ∧
    energy s E g sigma < barrier s E g ∧
    drive s E * critWidth s E g = g ∧
    barrier s E g = g * critWidth s E g ∧
    recSigma E g (critStressSq E g sigma) = sigma ∧
    (∀ n : Nat, crackOrbit lam (critWidth s E g) sigma n
        < critWidth s E g) ∧
    energy s E g (2 * critWidth s E g - sigma)
      = energy s E g sigma ∧
    (critWidth s E g < H
        → ∃ w : Rat, w < H ∧ slope s E g w < 0) ∧
    (H ≤ critWidth s E g → ∀ w : Rat, w < H
        → 0 < slope s E g w) := by
  intro s E g H sigma lam hs hE hg _hH hsg hlt _hH2 hlam
  refine ⟨critWidth_pos hs hE hg,
    (slope_pos_iff hs hE).mpr hlt, margin_pos_iff.mpr hlt,
    ?_, drive_mul_critWidth hs hE,
    barrier_eq_g_mul_critWidth hs hE,
    recSigma_critStressSq hE hg hsg,
    fun n => (orbit_sub hlam hlt n).1,
    energy_symm hs hE,
    fun h => (specimen_flip_inside hs hE hg h).1,
    fun h => specimen_no_flip hs hE h⟩
  have hle := energy_le_barrier (g := g) (a := sigma) hs hE
  by_cases he : energy s E g sigma = barrier s E g
  · exfalso
    have h2 := (energy_eq_barrier_iff hs hE).mp he
    grind
  · grind

/-- With positive crack gain, a supercritical extended orbit eventually exceeds the upper
specimen boundary and remains above it. -/
theorem supercritical_specimen_exit :
    ∀ {lam crit a0 H : Rat}, 0 < lam → crit < a0 →
      ∃ n : Nat, ∀ k ≥ n, H < crackOrbit lam crit a0 k := by
  intro lam crit a0 H hlam h0
  obtain ⟨n, hn⟩ := orbit_exceeds (B := H) hlam h0
  have increases : Monotone (crackOrbit lam crit a0) :=
    monotone_nat_of_le_succ fun m => (orbit_super hlam h0 m).2.le
  exact ⟨n, fun k hk => hn.trans_le (increases hk)⟩

/-- With positive crack gain, a subcritical extended orbit eventually reaches nonpositive
width and remains there. -/
theorem subcritical_specimen_exit :
    ∀ {lam crit a0 : Rat}, 0 < lam → a0 < crit →
      ∃ n : Nat, ∀ k ≥ n, crackOrbit lam crit a0 k ≤ 0 := by
  intro lam crit a0 hlam h0
  obtain ⟨n, hn⟩ := orbit_below (eps := 0) hlam h0
  have decreases : Antitone (crackOrbit lam crit a0) :=
    antitone_nat_of_succ_le fun m => (orbit_sub hlam h0 m).2.le
  exact ⟨n, fun k hk => (decreases hk).trans hn.le⟩

end

end GriffithFlawInterface

end LeanPool
