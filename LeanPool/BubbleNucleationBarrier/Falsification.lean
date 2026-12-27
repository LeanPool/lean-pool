/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.BubbleNucleationBarrier.Regimes

/-! # Identification, obstructions, falsification

Critical radius and barrier together identify both
declared coefficients exactly. Either readout alone
cannot: exact scaling pairs share one readout and
differ in the other, proved as no-function
obstructions. Kill criteria are stated as proved
impossibilities; mismatch kills, no refit. Candidate
only; no added numbers. The concrete scaling pairs in
the obstruction proofs are witnesses inside the
scaling laws, not assigned physical values.
-/

namespace LeanPool.BubbleNucleationBarrier

public section

theorem barrier_eq_b_crit_sq {a b : Rat} (ha : a ≠ 0) :
    barrier a b
      = b * (critRadius a b * critRadius a b) / 3 := by
  rw [barrier_formula ha]
  simp [critRadius]
  grind

theorem recovered_volume {c G : Rat}
    (hc : c ≠ 0) (hG : G ≠ 0) :
    critRadius (2 * G / (c * c * c)) (3 * G / (c * c))
      = c := by
  simp [critRadius]
  grind

theorem recovered_barrier {c G : Rat}
    (hc : c ≠ 0) (hG : G ≠ 0) :
    barrier (2 * G / (c * c * c)) (3 * G / (c * c))
      = G := by
  rw [barrier_formula (by grind)]
  grind

theorem identification_uniqueness {a b c G : Rat}
    (ha : 0 < a) (hb : 0 < b)
    (hc : critRadius a b = c) (hG : barrier a b = G) :
    a = 2 * G / (c * c * c) ∧ b = 3 * G / (c * c) := by
  have hcpos : 0 < c := by
    rw [← hc]; exact critRadius_pos ha hb
  have hbar := barrier_eq_b_crit_sq (a := a) (b := b)
    (by grind : a ≠ 0)
  rw [hc, hG] at hbar
  have hcc : c * c ≠ 0 := by
    have hpos := Rat.mul_pos hcpos hcpos
    grind
  have hccc : c * c * c ≠ 0 := by
    have hpos := Rat.mul_pos (Rat.mul_pos hcpos hcpos)
      hcpos
    grind
  have hb_eq : b = 3 * G / (c * c) := by grind
  have hcrit : 2 * b = 3 * a * c := by
    have h := hc
    simp [critRadius] at h
    grind
  refine ⟨?_, hb_eq⟩
  grind

theorem crit_alone_cannot_recover_volume :
    ¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = a := by
  intro hcon
  cases hcon with
  | intro f hf =>
    have h1 := hf 1 1 (by grind) (by grind)
    have h2 := hf 2 2 (by grind) (by grind)
    have heq : critRadius 1 1 = critRadius 2 2 := by
      simp [critRadius]; grind
    rw [heq] at h1
    grind

theorem crit_alone_cannot_recover_barrier :
    ¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = barrier a b := by
  intro hcon
  cases hcon with
  | intro f hf =>
    have h1 := hf 1 1 (by grind) (by grind)
    have h2 := hf 2 2 (by grind) (by grind)
    have heq : critRadius 1 1 = critRadius 2 2 := by
      simp [critRadius]; grind
    have hbar : barrier 1 1 ≠ barrier 2 2 := by
      rw [barrier_formula (by grind : (1 : Rat) ≠ 0),
        barrier_formula (by grind : (2 : Rat) ≠ 0)]
      grind
    rw [heq] at h1
    grind

theorem barrier_alone_cannot_recover_crit :
    ¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = critRadius a b := by
  intro hcon
  cases hcon with
  | intro f hf =>
    have h1 := hf 1 1 (by grind) (by grind)
    have h2 := hf 8 4 (by grind) (by grind)
    have heq : barrier 1 1 = barrier 8 4 := by
      rw [barrier_formula (by grind : (1 : Rat) ≠ 0),
        barrier_formula (by grind : (8 : Rat) ≠ 0)]
      grind
    have hcrit : critRadius 1 1 ≠ critRadius 8 4 := by
      simp [critRadius]; grind
    rw [heq] at h1
    grind

theorem barrier_alone_cannot_recover_volume :
    ¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = a := by
  intro hcon
  cases hcon with
  | intro f hf =>
    have h1 := hf 1 1 (by grind) (by grind)
    have h2 := hf 8 4 (by grind) (by grind)
    have heq : barrier 1 1 = barrier 8 4 := by
      rw [barrier_formula (by grind : (1 : Rat) ≠ 0),
        barrier_formula (by grind : (8 : Rat) ≠ 0)]
      grind
    rw [heq] at h1
    grind

/-! ## Main declarations 12-15 -/

/-- Main 12: critical radius and barrier together
identify both coefficients exactly, with attainment
of the recovered pair and uniqueness. -/
theorem identification_from_critical_and_barrier
    {a b c G : Rat} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hG : 0 < G) :
    critRadius (2 * G / (c * c * c)) (3 * G / (c * c))
      = c
    ∧ barrier (2 * G / (c * c * c)) (3 * G / (c * c))
      = G
    ∧ (critRadius a b = c → barrier a b = G
        → a = 2 * G / (c * c * c)
          ∧ b = 3 * G / (c * c))
    ∧ barrier a b
      = b * (critRadius a b * critRadius a b) / 3 := by
  exact ⟨recovered_volume (by grind) (by grind),
    recovered_barrier (by grind) (by grind),
    fun h1 h2 => identification_uniqueness ha hb h1 h2,
    barrier_eq_b_crit_sq (by grind)⟩

/-- Main 13: either readout alone is obstructed.
Critical radius alone recovers neither volume
coefficient nor barrier; barrier alone recovers
neither critical radius nor volume coefficient. -/
theorem identification_obstructions :
    (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = a)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (critRadius a b) = barrier a b)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = critRadius a b)
    ∧ (¬ ∃ f : Rat → Rat, ∀ a b : Rat,
      0 < a → 0 < b → f (barrier a b) = a) := by
  exact ⟨crit_alone_cannot_recover_volume,
    crit_alone_cannot_recover_barrier,
    barrier_alone_cannot_recover_crit,
    barrier_alone_cannot_recover_volume⟩

/-- Main 14: falsification kill criteria, all proved
impossible in the model. Mismatch kills, no refit. -/
theorem falsification_kill_criteria
    {a b h R : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hR : 0 < R) (n : Nat) :
    ¬ barrier a b < freeEnergy a b R
    ∧ (critRadius a b < R → ¬ step a b h R ≤ R)
    ∧ (R < critRadius a b → ¬ R ≤ step a b h R)
    ∧ (R ≠ critRadius a b
        → iter a b h n R ≠ critRadius a b)
    ∧ (R < zeroRadius a b
        → ¬ freeEnergy a b R < 0)
    ∧ (zeroRadius a b < R
        → ¬ 0 < freeEnergy a b R)
    ∧ ¬ barrier a b ≤ 0
    ∧ ¬ zeroRadius a b ≤ critRadius a b
    ∧ (critRadius a b < R
        → ¬ freeEnergy a b (step a b h R)
          ≥ freeEnergy a b R) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hle := freeEnergy_le_barrier ha hb
      (show (0 : Rat) ≤ R by grind)
    grind
  · intro hc
    have hgt := step_gt_of_supercritical ha hh hc
    grind
  · intro hc
    have hlt := step_lt_of_subcritical ha hh hc
    grind
  · intro hne
    exact iter_ne_critRadius_of_ne ha hh hne n
  · intro hz
    have hpos := freeEnergy_pos_of_lt_zeroRadius
      ha hR hz
    grind
  · intro hz
    have hneg := freeEnergy_neg_of_gt_zeroRadius
      ha hb hz
    grind
  · have hpos := barrier_pos ha hb
    grind
  · have hlt := critRadius_lt_zeroRadius ha hb
    grind
  · intro hc
    have hfall := energy_fall_supercritical_step
      ha hb hh hc
    grind

/-- Main 15: capstone. Barrier maximum, supercritical
runaway attainment, subcritical collapse, exact
identification from both readouts, obstruction from
one readout, and the Laplace threshold. Candidate
only; physical realization remains open. -/
theorem capstone_bubble_nucleation_barrier
    {a b h R S T gamma : Rat} (ha : 0 < a) (hb : 0 < b)
    (hh : 0 < h) (hg : 0 < gamma)
    (hR : critRadius a b < R) (hS : S < critRadius a b)
    (hSpos : 0 < S) :
    freeEnergy a b R < barrier a b
    ∧ (∃ n : Nat, T < iter a b h n R)
    ∧ (∃ n : Nat,
        freeEnergy a b (iter a b h n R) < 0)
    ∧ (∃ n : Nat, iter a b h n S ≤ 0)
    ∧ barrier a b = 4 * (b * b * b) / (27 * (a * a))
    ∧ (critRadius a b = critRadius a b
        → barrier a b = barrier a b
        → a = 2 * barrier a b
            / (critRadius a b * critRadius a b
              * critRadius a b)
          ∧ b = 3 * barrier a b
            / (critRadius a b * critRadius a b))
    ∧ (¬ ∃ f : Rat → Rat, ∀ a' b' : Rat,
        0 < a' → 0 < b' → f (critRadius a' b') = a')
    ∧ (critRadius a b < S
        ↔ laplace gamma S
          < laplace gamma (critRadius a b))
    ∧ (S < critRadius a b
        ↔ laplace gamma (critRadius a b)
          < laplace gamma S) := by
  have hcpos := critRadius_pos ha hb
  exact ⟨freeEnergy_lt_barrier_of_ne ha hb
      (by grind) (by grind),
    supercritical_exceeds_target ha hh hR T,
    supercritical_energy_eventually_negative
      ha hb hh hR,
    subcritical_collapse ha hh hS,
    barrier_formula (by grind),
    fun h1 h2 => identification_uniqueness ha hb h1 h2,
    crit_alone_cannot_recover_volume,
    supercritical_iff_laplace_below ha hb hg hSpos,
    subcritical_iff_laplace_above ha hb hg hSpos⟩
