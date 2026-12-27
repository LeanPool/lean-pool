/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.ClusterCollisionOffset.Regimes

/-! # Identification, obstruction, falsification

Two offsets identify the mass ratio and the mass
fraction exactly. One offset alone identifies neither
the masses nor the ratio: scaling the masses, or
trading mass fraction against separation, leaves a
single readout unchanged, proved as no-function
obstructions. Kill criteria are statements the model
proves impossible; a mismatch kills, with no refit.
Candidate only; no added numbers. Concrete pairs in
the obstruction proofs are witnesses inside the
relations, not physical values.
-/

namespace LeanPool.ClusterCollisionOffset

public section

theorem ratio_from_offsets {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m)
    (hsep : separation xc xg ≠ 0) :
    offsetGas M m xc xg / offsetSector M m xc xg = M / m :=
  offset_ratio_eq_mass_ratio hM hm hsep

theorem fraction_from_offset_and_separation
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m)
    (hsep : separation xc xg ≠ 0) :
    offsetGas M m xc xg / separation xc xg
      = massFraction M m := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetGas_eq hsum]
  grind

theorem sector_mass_from_ratio {M m r : Rat}
    (hm : 0 < m) (hr : r = M / m) : M = r * m := by
  rw [hr]
  grind

theorem gas_mass_from_ratio {M m r : Rat}
    (_hM : 0 < M) (hr : r = M / m) (hr0 : r ≠ 0) :
    m = M / r := by
  rw [hr]
  grind

theorem masses_from_fraction_and_total {M m f : Rat}
    (hM : 0 < M) (hm : 0 < m) (hf : f = massFraction M m) :
    M = f * (M + m) ∧ m = (1 - f) * (M + m) := by
  have hsum : M + m ≠ 0 := by grind
  have hfrac := fraction_sum_eq_one hsum
  simp [massFraction] at hf
  constructor <;> grind

theorem offset_pair_determines_fraction {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m)
    (hsep : separation xc xg ≠ 0) :
    offsetGas M m xc xg
        / (offsetGas M m xc xg + offsetSector M m xc xg)
      = massFraction M m := by
  have hsum : M + m ≠ 0 := by grind
  rw [offset_sum_eq_separation hsum]
  exact fraction_from_offset_and_separation hM hm hsep

theorem identification_uniqueness {M₁ M₂ m xc xg : Rat}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hm : 0 < m)
    (hsep : separation xc xg ≠ 0)
    (h : offsetGas M₁ m xc xg = offsetGas M₂ m xc xg) :
    M₁ = M₂ := by
  have hf1 := fraction_from_offset_and_separation hM₁ hm hsep
  have hf2 := fraction_from_offset_and_separation hM₂ hm hsep
  have hfrac : massFraction M₁ m = massFraction M₂ m := by
    rw [← hf1, ← hf2, h]
  exact (massFraction_eq_iff_mass_eq hm
    (by grind : (0:Rat) < M₁ + m)
    (by grind : (0:Rat) < M₂ + m)).mp hfrac

/-- Scaling both masses leaves every offset readout
unchanged, so no function of the offsets alone can
return the sector mass. -/
theorem sector_mass_not_identified_by_offsets :
    ¬ ∃ F : Rat → Rat → Rat, ∀ M m xc xg : Rat,
      0 < M → 0 < m → separation xc xg ≠ 0 →
      F (offsetGas M m xc xg) (offsetSector M m xc xg) = M := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 1 1 0 (by grind) (by grind) (by
    simp [separation]; grind)
  have h2 := hF 2 2 1 0 (by grind) (by grind) (by
    simp [separation]; grind)
  have hscale := offset_scale_invariant
    (M := 1) (m := 1) (xc := 1) (xg := 0) (t := 2)
    (by grind) (by grind)
  simp at hscale
  rw [hscale.1, hscale.2] at h2
  grind

/-- One offset readout alone cannot return the mass
ratio: the same gas offset arises from different
ratios at different separations. -/
theorem ratio_not_identified_by_one_offset :
    ¬ ∃ F : Rat → Rat, ∀ M m xc xg : Rat,
      0 < M → 0 < m → separation xc xg ≠ 0 →
      F (offsetGas M m xc xg) = M / m := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 1 2 0 (by grind) (by grind) (by
    simp [separation]; grind)
  have h2 := hF 3 1 4 0 (by grind) (by grind) (by
    simp [separation]; grind)
  have hoff1 : offsetGas 1 1 2 0 = 1 := by
    simp [offsetGas, centroid]
    grind
  have hoff2 : offsetGas 3 1 4 0 = 3 := by
    simp [offsetGas, centroid]
    grind
  -- offsets differ; use a matched pair instead below
  have h3 := hF 1 3 4 0 (by grind) (by grind) (by
    simp [separation]; grind)
  have hoff3 : offsetGas 1 3 4 0 = 1 := by
    simp [offsetGas, centroid]
    grind
  rw [hoff1] at h1
  rw [hoff3] at h3
  grind

/-- One offset readout alone cannot return the mass
fraction either. -/
theorem fraction_not_identified_by_one_offset :
    ¬ ∃ F : Rat → Rat, ∀ M m xc xg : Rat,
      0 < M → 0 < m → separation xc xg ≠ 0 →
      F (offsetGas M m xc xg) = massFraction M m := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 1 2 0 (by grind) (by grind) (by
    simp [separation]; grind)
  have h3 := hF 1 3 4 0 (by grind) (by grind) (by
    simp [separation]; grind)
  have hoff1 : offsetGas 1 1 2 0 = 1 := by
    simp [offsetGas, centroid]
    grind
  have hoff3 : offsetGas 1 3 4 0 = 1 := by
    simp [offsetGas, centroid]
    grind
  rw [hoff1] at h1
  rw [hoff3] at h3
  simp [massFraction] at h1 h3
  grind

/-- At step zero every offset readout is zero whatever
the masses and speeds, so no function of the initial
offset identifies anything. -/
theorem initial_offset_identifies_nothing :
    ¬ ∃ F : Rat → Rat, ∀ M m v u q : Rat,
      0 < M → 0 < m → F (offsetAt M m v u q 0) = M / m := by
  rintro ⟨F, hF⟩
  have h1 := hF 1 1 1 1 0 (by grind) (by grind)
  have h2 := hF 2 1 1 1 0 (by grind) (by grind)
  rw [offsetAt_zero] at h1 h2
  grind

/-- A single separation readout at one step cannot
return the retention: different retentions with
different starting gas speeds give the same readout. -/
theorem retention_not_identified_by_one_readout :
    ¬ ∃ F : Rat → Rat, ∀ v u q : Rat,
      0 < v → 0 ≤ u → 0 ≤ q → q < 1 →
      F (sepAt v u q 2) = q := by
  rintro ⟨F, hF⟩
  have h1 := hF 3 3 0 (by grind) (by grind) (by grind)
    (by grind)
  have h2 := hF 3 2 (1 / 2) (by grind) (by grind) (by grind)
    (by grind)
  have hs1 : sepAt 3 3 0 2 = 3 := by
    rw [sepAt_closed (by grind : (0:Rat) ≠ 1)]
    simp
    grind
  have hs2 : sepAt 3 2 (1 / 2) 2 = 3 := by
    rw [sepAt_closed (by grind : (1:Rat) / 2 ≠ 1)]
    have hpow : ((1:Rat) / 2) ^ 2 = 1 / 4 := by grind
    rw [hpow]
    grind
  rw [hs1] at h1
  rw [hs2] at h2
  grind

theorem kill_reversed_offset {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg < xc) :
    ¬ offsetGas M m xc xg ≤ 0 := by
  have h := (offsetGas_pos_iff hM hm).mpr hsep
  grind

theorem kill_centroid_outside {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg ≤ xc) :
    ¬ (centroid M m xc xg < xg ∨ xc < centroid M m xc xg) := by
  have h := centroid_between hM hm hsep
  grind

theorem kill_offset_above_separation {M m xc xg : Rat}
    (hM : 0 < M) (hm : 0 < m) (hsep : xg < xc) :
    ¬ separation xc xg ≤ offsetGas M m xc xg := by
  have hsum : M + m ≠ 0 := by grind
  rw [offsetGas_eq hsum]
  have hf0 := massFraction_pos hM hm
  have hf1 := massFraction_lt_one hM hm
  have hs : 0 < separation xc xg := by
    simp [separation]; grind
  have hmul := Rat.mul_lt_mul_of_pos_right hf1 hs
  grind

theorem kill_wrong_ratio {M m xc xg r : Rat}
    (hM : 0 < M) (hm : 0 < m)
    (hsep : separation xc xg ≠ 0) (hr : r ≠ M / m) :
    ¬ offsetGas M m xc xg / offsetSector M m xc xg = r := by
  rw [offset_ratio_eq_mass_ratio hM hm hsep]
  exact fun h => hr h.symm

theorem kill_equal_speed_no_drag_offset {M m v : Rat}
    (hM : 0 < M) (hm : 0 < m) (n : Nat) :
    ¬ offsetAt M m v v 1 n ≠ 0 := by
  rw [equal_speed_no_drag_no_offset hM hm n]
  grind

theorem kill_gas_above_stopping {u q : Rat}
    (hu : 0 ≤ u) (hq0 : 0 ≤ q) (hq1 : q < 1) (n : Nat) :
    ¬ u / (1 - q) < gasPos u q n := by
  have h := gasPos_le_limit hu hq0 hq1 n
  grind

theorem kill_separation_decrease_equal_start
    {v q : Rat} (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (n : Nat) :
    ¬ sepAt v v q (n + 1) < sepAt v v q n := by
  have h := sepAt_mono_of_equal_start hv hq0 hq1 n
  grind

theorem kill_offset_at_zero_step {M m v u q : Rat} :
    ¬ offsetAt M m v u q 0 ≠ 0 := by
  rw [offsetAt_zero]
  grind

/-- Main: identification from two offsets. The offset
ratio is the mass ratio, offset over separation and
offset over offset-sum are the mass fraction, masses
recover from ratio or fraction plus total, and the
sector mass is uniquely determined by one offset once
gas mass and separation are fixed. -/
theorem identification_from_two_offsets
    {M m xc xg : Rat} (hM : 0 < M) (hm : 0 < m)
    (hsep : separation xc xg ≠ 0) :
    offsetGas M m xc xg / offsetSector M m xc xg = M / m
      ∧ offsetGas M m xc xg / separation xc xg
        = massFraction M m
      ∧ offsetGas M m xc xg
          / (offsetGas M m xc xg + offsetSector M m xc xg)
        = massFraction M m
      ∧ M = (M / m) * m
      ∧ (∀ M₂ : Rat, 0 < M₂ →
          offsetGas M₂ m xc xg = offsetGas M m xc xg → M₂ = M) := by
  refine ⟨ratio_from_offsets hM hm hsep,
    fraction_from_offset_and_separation hM hm hsep,
    offset_pair_determines_fraction hM hm hsep, by grind, ?_⟩
  intro M₂ hM₂ heq
  exact identification_uniqueness hM₂ hM hm hsep heq

/-- Main: identification obstructions. No function of
both offsets returns the sector mass, no function of
one offset returns the mass ratio or fraction, the
initial offset identifies nothing, and one separation
readout cannot return the retention. -/
theorem identification_obstructions :
    (¬ ∃ F : Rat → Rat → Rat, ∀ M m xc xg : Rat,
        0 < M → 0 < m → separation xc xg ≠ 0 →
        F (offsetGas M m xc xg) (offsetSector M m xc xg) = M)
      ∧ (¬ ∃ F : Rat → Rat, ∀ M m xc xg : Rat,
        0 < M → 0 < m → separation xc xg ≠ 0 →
        F (offsetGas M m xc xg) = M / m)
      ∧ (¬ ∃ F : Rat → Rat, ∀ M m xc xg : Rat,
        0 < M → 0 < m → separation xc xg ≠ 0 →
        F (offsetGas M m xc xg) = massFraction M m)
      ∧ (¬ ∃ F : Rat → Rat, ∀ M m v u q : Rat,
        0 < M → 0 < m → F (offsetAt M m v u q 0) = M / m)
      ∧ (¬ ∃ F : Rat → Rat, ∀ v u q : Rat,
        0 < v → 0 ≤ u → 0 ≤ q → q < 1 →
        F (sepAt v u q 2) = q) :=
  ⟨sector_mass_not_identified_by_offsets,
    ratio_not_identified_by_one_offset,
    fraction_not_identified_by_one_offset,
    initial_offset_identifies_nothing,
    retention_not_identified_by_one_readout⟩

/-- Main: falsification kill criteria. Reversed offset,
centroid outside the component interval, offset at or
above separation, wrong offset ratio, nonzero offset
at equal speeds with no drag, gas above its stopping
distance, separation decrease from equal starts, and
nonzero initial offset are each impossible in the
model. A mismatch kills, with no refit. -/
theorem falsification_kill_criteria
    {M m v q xc xg : Rat} (hM : 0 < M) (hm : 0 < m)
    (hv : 0 ≤ v) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hsep : xg < xc) (n : Nat) :
    ¬ offsetGas M m xc xg ≤ 0
      ∧ ¬ (centroid M m xc xg < xg ∨ xc < centroid M m xc xg)
      ∧ ¬ separation xc xg ≤ offsetGas M m xc xg
      ∧ (∀ r : Rat, r ≠ M / m →
          ¬ offsetGas M m xc xg / offsetSector M m xc xg = r)
      ∧ ¬ offsetAt M m v v 1 n ≠ 0
      ∧ ¬ v / (1 - q) < gasPos v q n
      ∧ ¬ sepAt v v q (n + 1) < sepAt v v q n
      ∧ ¬ offsetAt M m v v q 0 ≠ 0 := by
  have hsep' : separation xc xg ≠ 0 := by
    simp [separation]; grind
  exact ⟨kill_reversed_offset hM hm hsep,
    kill_centroid_outside hM hm (by grind),
    kill_offset_above_separation hM hm hsep,
    fun r hr => kill_wrong_ratio hM hm hsep' hr,
    kill_equal_speed_no_drag_offset hM hm n,
    kill_gas_above_stopping hv hq0 hq1 n,
    kill_separation_decrease_equal_start hv hq0 (by grind) n,
    kill_offset_at_zero_step⟩

/-- Main: capstone. Centroid relations, evolution
closed forms, separation and offset attainment,
stopping-distance attainment, mass-dominance boundary,
identification from two offsets, and obstruction from
one readout, in one statement. Candidate only. -/
theorem capstone_cluster_collision_offset
    {M m v q : Rat} (hM : 0 < M) (hm : 0 < m)
    (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    {eps T : Rat} (heps : 0 < eps) (n : Nat) :
    (∀ xc xg : Rat, xg < xc →
        offsetGas M m xc xg
            = massFraction M m * separation xc xg
          ∧ offsetGas M m xc xg / offsetSector M m xc xg
            = M / m)
      ∧ sepAt v v q n
        = n * v - v * (1 - q ^ n) / (1 - q)
      ∧ offsetAt M m v v q n
        = massFraction M m * sepAt v v q n
      ∧ (∃ k : Nat, T < offsetAt M m v v q k)
      ∧ (∃ k : Nat, v / (1 - q) - gasPos v q k < eps)
      ∧ (1 / 2 < massFraction M m ↔ m < M)
      ∧ (¬ ∃ F : Rat → Rat, ∀ M' m' xc xg : Rat,
          0 < M' → 0 < m' → separation xc xg ≠ 0 →
          F (offsetGas M' m' xc xg) = M' / m') := by
  have hq : q ≠ 1 := by grind
  have hsum : M + m ≠ 0 := by grind
  refine ⟨?_, sepAt_closed hq n, offsetAt_eq hsum n,
    offsetAt_exceeds_target hM hm hv (by grind) (by grind)
      hq1 T,
    gas_gap_below_tolerance (by grind) hq0 hq1 heps,
    massFraction_gt_half_iff hM hm,
    ratio_not_identified_by_one_offset⟩
  intro xc xg hsep
  have hsep' : separation xc xg ≠ 0 := by
    simp [separation]; grind
  exact ⟨offsetGas_eq hsum,
    offset_ratio_eq_mass_ratio hM hm hsep'⟩
