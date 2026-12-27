/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedRingTopology.Coarsening

/-!
# Prepared ring topology: falsification and capstone

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Kill criteria, stated as exact implications so that any
counterexample would have to violate a proved identity.
Within this declared model (merged site energy, merged
bond law, one closing bond):

* if the ring two-block profile beats uniform at some
  coupling, that coupling is below `ringCrit d n`;
  a ring win at or above `ringCrit d n` kills the
  interface count;
* if the open two-block profile fails to beat uniform,
  the coupling is at or above `openCrit d n`;
* a nonempty flip interval forces
  `kappaCrit 361 d > 0`; if the interval were empty at
  `d = 184`, the merged bounds on `kappaCrit 361 184`
  would be wrong;
* the sign of each excess outside its predicted
  threshold is fixed: no nonnegative coupling makes the
  ring win while the open chain loses, at any size
  (at negative coupling, outside the model, the
  threshold order reverses and this can happen);
* coarsening cannot lose at `kappa > 0`, `d ≠ 0`:
  alternating at or below two-block ring energy forces
  `kappa ≤ 0` or `d = 0`.

These are model-internal discriminators. They do not
claim preparation existence, full C19 stability, or a
measured bounce; those remain open. What would kill the
physical reading is different and is not formalized
here: a derived interface bond different from the
declared `(kappa / 2) * (jump)^2`, or a prepared
background whose site energy is not `compF`.
-/

namespace LeanPool.PreparedRingTopology

public section

open LeanPool.PreparedStability

/-- Main 19. Falsification criteria, exact. Each clause
is the contrapositive of a threshold identity: a ring
win forces `kappa < ringCrit d n`; an open failure
forces `openCrit d n ≤ kappa`; ring win with open
failure is impossible at every size and coupling; a
strict flip interval `ringCrit d n < openCrit d n` at
`n ≥ 1` forces `kappaCrit 361 d > 0`, and
`kappaCrit 361 d ≤ 0` forces the interval empty in the
sense `openCrit d n ≤ ringCrit d n`; alternating
four-site ring energy at or below two-block forces
`kappa ≤ 0` when `d ≠ 0`. -/
theorem falsification_criteria (S0 : Rat) :
    (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
        ringExcess S0 kappa d n < 0 →
        kappa < ringCrit d n)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          ¬ openExcess S0 kappa d n < 0 →
          openCrit d n ≤ kappa)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          0 ≤ kappa →
          ¬ (ringExcess S0 kappa d n < 0
            ∧ ¬ openExcess S0 kappa d n < 0))
      ∧ (∀ d : Rat, ∀ n : Nat, n ≠ 0 →
          ringCrit d n < openCrit d n →
          0 < kappaCrit 361 d)
      ∧ (∀ d : Rat, ∀ n : Nat,
          kappaCrit 361 d ≤ 0 →
          openCrit d n ≤ ringCrit d n)
      ∧ (∀ kappa d : Rat, d ≠ 0 →
          ringEnergy S0 kappa
              [361 - d, 361 + d, 361 - d, 361 + d]
            ≤ ringEnergy S0 kappa
                [361 - d, 361 - d, 361 + d, 361 + d] →
          kappa ≤ 0)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          ringCrit d n ≤ kappa →
          0 ≤ ringExcess S0 kappa d n)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          0 ≤ kappa → kappa < ringCrit d n →
          openExcess S0 kappa d n < 0
          ∧ ringExcess S0 kappa d n < 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kappa d n hn hd hwin
    exact (ring_threshold_trichotomy
      (S0 := S0) (kappa := kappa) hn hd).1.mp hwin
  · intro kappa d n hn hd hfail
    by_cases hle : openCrit d n ≤ kappa
    · exact hle
    · have hwin : openExcess S0 kappa d n < 0 :=
        (open_threshold_trichotomy
          (S0 := S0) (kappa := kappa) hn hd).1.mpr
          (by grind)
      exact absurd hwin hfail
  · intro kappa d n hn hd hk hboth
    have h1 := (ring_threshold_trichotomy
      (S0 := S0) (kappa := kappa) hn hd).1.mp hboth.1
    have h2 : openCrit d n ≤ kappa := by
      by_cases hle : openCrit d n ≤ kappa
      · exact hle
      · have hwin : openExcess S0 kappa d n < 0 :=
          (open_threshold_trichotomy
            (S0 := S0) (kappa := kappa) hn hd).1.mpr
            (by grind)
        exact absurd hwin hboth.2
    have hhalf : 2 * ringCrit d n = openCrit d n :=
      (ring_threshold_trichotomy
        (S0 := S0) (kappa := kappa) hn hd).2.2.2.2.2
    have hring_pos : 0 < ringCrit d n := by grind
    have hopen_win : kappa < openCrit d n := by grind
    grind
  · intro d n hn hlt
    by_cases hpos : 0 < kappaCrit 361 d
    · exact hpos
    · have hle : openCrit d n ≤ ringCrit d n := by
        unfold openCrit ringCrit
        have hmul := Rat.mul_nonneg
          (nat_cast_nonneg_ring n)
          (by grind : (0 : Rat)
            ≤ -kappaCrit 361 d)
        have hexp : (n : Rat) * -kappaCrit 361 d
            = -((n : Rat) * kappaCrit 361 d) := by
          grind
        rw [hexp] at hmul
        grind
      grind
  · intro d n hkc
    unfold openCrit ringCrit
    have hmul := Rat.mul_nonneg
      (nat_cast_nonneg_ring n)
      (by grind : (0 : Rat) ≤ -kappaCrit 361 d)
    have hexp : (n : Rat) * -kappaCrit 361 d
        = -((n : Rat) * kappaCrit 361 d) := by grind
    rw [hexp] at hmul
    grind
  · intro kappa d hd hle
    have hdiff := (four_site_coarsening S0 kappa d)
      |>.2.2.2.2.2.2.1
    by_cases hk : kappa ≤ 0
    · exact hk
    · have hpos : 0 < 4 * kappa * (d * d) :=
        Rat.mul_pos (Rat.mul_pos (by grind)
          (by grind : (0 : Rat) < kappa))
          (sq_pos_ring hd)
      grind
  · intro kappa d n hn hd hk
    by_cases hnn : 0 ≤ ringExcess S0 kappa d n
    · exact hnn
    · have hwin : ringExcess S0 kappa d n < 0 := by
        grind
      have := (ring_threshold_trichotomy
        (S0 := S0) (kappa := kappa) hn hd).1.mp hwin
      grind
  · intro kappa d n hn hd hk0 hk
    have hring : ringExcess S0 kappa d n < 0 :=
      (ring_threshold_trichotomy
        (S0 := S0) (kappa := kappa) hn hd).1.mpr hk
    have hdiff := (two_block_interface_count
      (S0 := S0) (kappa := kappa) (d := d) hn).2.2.2.1
    have hopen_lt : openExcess S0 kappa d n
        ≤ ringExcess S0 kappa d n :=
      (two_block_interface_count
        (S0 := S0) (kappa := kappa) (d := d)
        hn).2.2.2.2.2.1 hk0
    exact ⟨by grind, hring⟩

/-- Main 20. Capstone, stated as a conjunction. For
every compensation level `S0` and block size `n ≥ 1`:
the ring is the open chain plus one closing bond; the
two-block excesses are exact with one against two
interfaces; the thresholds are `n * kappaCrit 361 d`
open and half that on the ring; at `d = 184` the flip
interval is nonempty with explicit brackets and the
open profile wins at the ring threshold while the ring
profile ties; both critical couplings grow linearly
and unboundedly in `n` at `d = 184`; the per-site ring
interface cost tends to zero in the epsilon sense at
nonnegative coupling; coarsening removes exactly
`4 * kappa * d^2`; and no nonnegative coupling makes the ring
win while the open chain loses. Candidate only. -/
theorem capstone_prepared_ring_topology (S0 : Rat)
    {n : Nat} (hn : n ≠ 0) :
    (∀ kappa : Rat, ∀ xs : List Rat,
        ringEnergy S0 kappa xs
          = stabChainEnergy S0 kappa xs
            + ringClosing kappa xs)
      ∧ (∀ kappa d : Rat,
          openExcess S0 kappa d n
            = (n : Rat) * splitDelta S0 361 d
              + 2 * kappa * (d * d)
          ∧ ringExcess S0 kappa d n
            = (n : Rat) * splitDelta S0 361 d
              + 4 * kappa * (d * d)
          ∧ ringExcess S0 kappa d n
              - openExcess S0 kappa d n
            = 2 * kappa * (d * d))
      ∧ (∀ d : Rat, 2 * ringCrit d n = openCrit d n
          ∧ ringCrit d n
            = (n : Rat) * kappaCrit 361 d / 2)
      ∧ 23 / 100 < kappaCrit 361 184
      ∧ kappaCrit 361 184 < 47 / 200
      ∧ ringCrit 184 n < openCrit 184 n
      ∧ openExcess S0 (ringCrit 184 n) 184 n < 0
      ∧ ringExcess S0 (ringCrit 184 n) 184 n = 0
      ∧ (∀ kappa : Rat, ringCrit 184 n ≤ kappa →
          kappa < openCrit 184 n →
          openExcess S0 kappa 184 n < 0
          ∧ ¬ ringExcess S0 kappa 184 n < 0)
      ∧ (∀ K : Rat, ∃ m : Nat, m ≠ 0
          ∧ K < ringCrit 184 m)
      ∧ (∀ kappa d eps : Rat, 0 ≤ kappa → 0 < eps →
          ∃ N : Nat, N ≠ 0 ∧ ∀ m : Nat, N ≤ m →
            4 * kappa * (d * d)
                / (((m + m : Nat)) : Rat) < eps)
      ∧ (∀ kappa d : Rat,
          ringEnergy S0 kappa
              [361 - d, 361 + d, 361 - d, 361 + d]
            - ringEnergy S0 kappa
                [361 - d, 361 - d, 361 + d, 361 + d]
          = 4 * kappa * (d * d))
      ∧ (∀ kappa d : Rat, d ≠ 0 → 0 ≤ kappa →
          ¬ (ringExcess S0 kappa d n < 0
            ∧ ¬ openExcess S0 kappa d n < 0)) := by
  have h184 := topology_flip_184 S0 hn
  have hkc : 0 < kappaCrit 361 184 := h184.2.2.1
  have hlin := ring_critical_coupling_linear
    (d := 184) hkc
  refine ⟨?_, ?_, ?_, h184.1, h184.2.1,
    h184.2.2.2.1, h184.2.2.2.2.2.2.1,
    h184.2.2.2.2.2.2.2.1, h184.2.2.2.2.2.2.2.2.1,
    ?_, ?_, ?_, ?_⟩
  · intro kappa xs
    rfl
  · intro kappa d
    exact ⟨(two_block_open_excess hn).1,
      (two_block_ring_excess hn).1,
      (two_block_interface_count
        (S0 := S0) (kappa := kappa) (d := d)
        hn).2.2.2.1⟩
  · intro d
    constructor
    · unfold ringCrit openCrit
      grind
    · rfl
  · intro K
    obtain ⟨m, hm, hring, -⟩ := hlin.2.2.2.1 K
    exact ⟨m, hm, hring⟩
  · intro kappa d eps hk heps
    obtain ⟨N, hN, hcost⟩ :=
      (per_site_interface_cost
        (S0 := S0) (kappa := kappa) (d := d) hk).2
        eps heps
    refine ⟨N, hN, ?_⟩
    intro m hm
    exact (hcost m hm).2.1
  · intro kappa d
    exact (four_site_coarsening S0 kappa d)
      |>.2.2.2.2.2.2.1
  · intro kappa d hd hk
    exact (falsification_criteria S0).2.2.1
      kappa d n hn hd hk

end

end LeanPool.PreparedRingTopology
