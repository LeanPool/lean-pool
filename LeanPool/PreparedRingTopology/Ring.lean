/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedRingTopology.Basic

/-!
# Prepared ring topology: two-block profile energies

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

The equal two-block reflected profile: `n` sites at
`361 - d`, then `n` sites at `361 + d`, mean exactly
`361`, length `n + n`. On the open chain it pays one
interface bond, between the blocks. On the ring it pays
two: the same bond between the blocks, plus the closing
bond from the last site `361 + d` back to the first site
`361 - d`. Each interface costs exactly
`2 * kappa * d^2` by the imported bond law. The local
energy is the same in both topologies and its excess
over the uniform profile is `n * splitDelta S0 361 d`.

So, exactly, for `n ≥ 1`:

* open excess `= n * splitDelta S0 361 d
  + 2 * kappa * d^2`;
* ring excess `= n * splitDelta S0 361 d
  + 4 * kappa * d^2`.

The factor of two in the interface term is the whole
topology effect. `Threshold` turns these identities into
the two critical couplings and the flip interval.
-/

namespace LeanPool.PreparedRingTopology

public section

open LeanPool.PreparedStability

/-! ## Two-block profile, elementary facts -/

/-- Length of the two-block profile. -/
theorem twoBlock_length (d : Rat) (n : Nat) :
    (twoBlock d n).length = n + n :=
  stabStepProfile_length (361 - d) (361 + d) n n

/-- First site of the two-block profile, `n ≥ 1`. -/
theorem twoBlock_head {d : Rat} {n : Nat}
    (hn : n ≠ 0) :
    (twoBlock d n).head? = some (361 - d) := by
  unfold twoBlock stabStepProfile
  rw [List.head?_append, List.head?_replicate]
  simp [hn]

/-- Last site of the two-block profile, `n ≥ 1`. -/
theorem twoBlock_last {d : Rat} {n : Nat}
    (hn : n ≠ 0) :
    (twoBlock d n).getLast? = some (361 + d) := by
  unfold twoBlock stabStepProfile
  rw [List.getLast?_append, List.getLast?_replicate]
  simp [hn]

/-- Sum of site densities of the two-block profile:
exactly `(n + n) * 361`, so the mean is `361`. -/
theorem twoBlock_sum (d : Rat) (n : Nat) :
    stabSum (twoBlock d n)
      = ((n + n : Nat) : Rat) * 361 := by
  unfold twoBlock stabStepProfile
  rw [stabSum_append, stabSum_replicate,
    stabSum_replicate]
  have hc : (((n + n : Nat)) : Rat)
      = (n : Rat) + (n : Rat) := by grind
  rw [hc]
  generalize (n : Rat) = N
  grind

/-- Deviation sum of the two-block profile from `361`
is zero: same mean as the uniform profile. -/
theorem twoBlock_devSum (d : Rat) (n : Nat) :
    stabDevSum 361 (twoBlock d n) = 0 := by
  rw [stabDevSum_eq, twoBlock_sum, twoBlock_length]
  grind

/-- Local energy of the two-block profile. -/
theorem twoBlock_local (S0 d : Rat) (n : Nat) :
    stabLocal S0 (twoBlock d n)
      = (n : Rat) * compF S0 (361 - d)
        + (n : Rat) * compF S0 (361 + d) :=
  stabStepProfile_local S0 (361 - d) (361 + d) n n

/-- Open coupling of the two-block profile, `n ≥ 1`:
exactly one interface bond, `2 * kappa * d^2`. -/
theorem twoBlock_open_coupling {kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    stabCoupling kappa (twoBlock d n)
      = 2 * kappa * (d * d) := by
  unfold twoBlock
  rw [stabStepProfile_coupling]
  simp [hn, (bond_reflected kappa d).1]

/-- Closing bond of the two-block profile, `n ≥ 1`:
exactly one more interface bond, from `361 + d` back
to `361 - d`, again `2 * kappa * d^2`. -/
theorem twoBlock_closing {kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    ringClosing kappa (twoBlock d n)
      = 2 * kappa * (d * d) := by
  rw [ringClosing_of_head_last (twoBlock_head hn)
    (twoBlock_last hn)]
  exact (bond_reflected kappa d).2

/-- Open-chain energy of the two-block profile, `n ≥ 1`,
from the merged step-profile energy. -/
theorem twoBlock_open_energy {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    stabChainEnergy S0 kappa (twoBlock d n)
      = (n : Rat) * compF S0 (361 - d)
        + (n : Rat) * compF S0 (361 + d)
        + 2 * kappa * (d * d) := by
  unfold twoBlock
  rw [stabStepProfile_energy hn hn,
    (bond_reflected kappa d).1]

/-- Ring energy of the two-block profile, `n ≥ 1`:
same local energy, two interface bonds. -/
theorem twoBlock_ring_energy {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    ringEnergy S0 kappa (twoBlock d n)
      = (n : Rat) * compF S0 (361 - d)
        + (n : Rat) * compF S0 (361 + d)
        + 4 * kappa * (d * d) := by
  unfold ringEnergy
  rw [twoBlock_open_energy hn, twoBlock_closing hn]
  generalize (n : Rat) * compF S0 (361 - d) = A
  generalize (n : Rat) * compF S0 (361 + d) = B
  generalize kappa * (d * d) = K
  grind

/-- Uniform comparison energy at length `n + n`. -/
theorem uniform_energy_nn (S0 kappa : Rat) (n : Nat) :
    stabChainEnergy S0 kappa
        (List.replicate (n + n) 361)
      = ((n + n : Nat) : Rat) * compF S0 361 :=
  stabChainEnergy_replicate S0 kappa 361 (n + n)

/-! ## Main results: profile and excesses -/

/-- Main 5. Two-block profile facts: length `n + n`,
mean exactly `361` in sum and deviation form, first
site `361 - d` and last site `361 + d` for `n ≥ 1`, and
the reflected pair sums to `2 * 361`. The comparison
with uniform is at equal length and equal mean; nothing
is gained by changing the mean. -/
theorem two_block_profile_facts (d : Rat) (n : Nat) :
    (twoBlock d n).length = n + n
      ∧ stabSum (twoBlock d n)
        = ((n + n : Nat) : Rat) * 361
      ∧ stabDevSum 361 (twoBlock d n) = 0
      ∧ (n ≠ 0 → (twoBlock d n).head? = some (361 - d)
          ∧ (twoBlock d n).getLast? = some (361 + d))
      ∧ (361 - d) + (361 + d) = 2 * 361
      ∧ stabSum (List.replicate (n + n) 361)
        = stabSum (twoBlock d n) := by
  refine ⟨twoBlock_length d n, twoBlock_sum d n,
    twoBlock_devSum d n, ?_, by grind, ?_⟩
  · intro hn
    exact ⟨twoBlock_head hn, twoBlock_last hn⟩
  · rw [stabSum_replicate, twoBlock_sum]

/-- Main 6. Open-chain excess of the two-block profile
over uniform, `n ≥ 1`: local excess
`n * splitDelta S0 361 d` plus exactly one interface
bond `2 * kappa * d^2`. Also in factored form
`2 * d^2 * (kappa - n * kappaCrit 361 d)`, using
`splitDelta = -2 * d^2 * kappaCrit` from `Basic`. -/
theorem two_block_open_excess {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    openExcess S0 kappa d n
        = (n : Rat) * splitDelta S0 361 d
          + 2 * kappa * (d * d)
      ∧ openExcess S0 kappa d n
        = 2 * (d * d)
          * (kappa - (n : Rat) * kappaCrit 361 d)
      ∧ openExcess S0 kappa d n
        = 2 * (d * d) * (kappa - openCrit d n) := by
  have hmain : openExcess S0 kappa d n
      = (n : Rat) * splitDelta S0 361 d
        + 2 * kappa * (d * d) := by
    unfold openExcess
    rw [twoBlock_open_energy hn, uniform_energy_nn]
    have hc : (((n + n : Nat)) : Rat)
        = (n : Rat) + (n : Rat) := by grind
    rw [hc]
    unfold splitDelta
    generalize compF S0 (361 - d) = A
    generalize compF S0 (361 + d) = B
    generalize compF S0 361 = C
    generalize (n : Rat) = N
    generalize kappa * (d * d) = K
    grind
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain, (split_delta_factor S0 361 d).2.2.1]
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    generalize d * d = Q
    grind
  · rw [hmain, (split_delta_factor S0 361 d).2.2.1]
    unfold openCrit
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    generalize d * d = Q
    grind

/-- Main 7. Ring excess of the two-block profile over
uniform, `n ≥ 1`: same local excess, exactly two
interface bonds, `4 * kappa * d^2`. Factored form
`2 * d^2 * (2 * kappa - n * kappaCrit 361 d)`. The
only difference from Main 6 is the interface count. -/
theorem two_block_ring_excess {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    ringExcess S0 kappa d n
        = (n : Rat) * splitDelta S0 361 d
          + 4 * kappa * (d * d)
      ∧ ringExcess S0 kappa d n
        = 2 * (d * d)
          * (2 * kappa - (n : Rat) * kappaCrit 361 d)
      ∧ ringExcess S0 kappa d n
        = 4 * (d * d) * (kappa - ringCrit d n) := by
  have hmain : ringExcess S0 kappa d n
      = (n : Rat) * splitDelta S0 361 d
        + 4 * kappa * (d * d) := by
    unfold ringExcess
    rw [twoBlock_ring_energy hn,
      (uniform_ring_energy S0 kappa 361 (n + n)).2.2]
    have hc : (((n + n : Nat)) : Rat)
        = (n : Rat) + (n : Rat) := by grind
    rw [hc]
    unfold splitDelta
    generalize compF S0 (361 - d) = A
    generalize compF S0 (361 + d) = B
    generalize compF S0 361 = C
    generalize (n : Rat) = N
    generalize kappa * (d * d) = K
    grind
  refine ⟨hmain, ?_, ?_⟩
  · rw [hmain, (split_delta_factor S0 361 d).2.2.1]
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    generalize d * d = Q
    grind
  · rw [hmain, (split_delta_factor S0 361 d).2.2.1]
    unfold ringCrit
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    generalize d * d = Q
    grind

/-- Main 8. Interface count, exact. Open coupling of
the two-block profile is one bond, closing bond is one
bond, total ring coupling is two bonds, and the ring
excess exceeds the open excess by exactly one bond
`2 * kappa * d^2`, for every `S0`, `kappa`, `d`, and
`n ≥ 1`. At `kappa ≥ 0` the ring excess is therefore
never below the open excess, with equality exactly at
`kappa = 0` or `d = 0`. -/
theorem two_block_interface_count {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) :
    stabCoupling kappa (twoBlock d n)
        = 2 * kappa * (d * d)
      ∧ ringClosing kappa (twoBlock d n)
        = 2 * kappa * (d * d)
      ∧ stabCoupling kappa (twoBlock d n)
          + ringClosing kappa (twoBlock d n)
        = 4 * kappa * (d * d)
      ∧ ringExcess S0 kappa d n
          - openExcess S0 kappa d n
        = 2 * kappa * (d * d)
      ∧ ringEnergy S0 kappa (twoBlock d n)
          - stabChainEnergy S0 kappa (twoBlock d n)
        = 2 * kappa * (d * d)
      ∧ (0 ≤ kappa →
          openExcess S0 kappa d n
            ≤ ringExcess S0 kappa d n)
      ∧ (0 < kappa → d ≠ 0 →
          openExcess S0 kappa d n
            < ringExcess S0 kappa d n) := by
  have hdiff : ringExcess S0 kappa d n
      - openExcess S0 kappa d n
      = 2 * kappa * (d * d) := by
    rw [(two_block_ring_excess hn).1,
      (two_block_open_excess hn).1]
    generalize (n : Rat) * splitDelta S0 361 d = L
    generalize kappa * (d * d) = K
    grind
  refine ⟨twoBlock_open_coupling hn,
    twoBlock_closing hn, ?_, hdiff, ?_, ?_, ?_⟩
  · rw [twoBlock_open_coupling hn, twoBlock_closing hn]
    generalize kappa * (d * d) = K
    grind
  · unfold ringEnergy
    rw [twoBlock_closing hn]
    generalize stabChainEnergy S0 kappa (twoBlock d n) = E
    generalize kappa * (d * d) = K
    grind
  · intro hk
    have hnn : 0 ≤ 2 * kappa * (d * d) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) hk)
        (sq_nonneg_ring d)
    grind
  · intro hk hd
    have hpos : 0 < 2 * kappa * (d * d) :=
      Rat.mul_pos (Rat.mul_pos (by grind) hk)
        (sq_pos_ring hd)
    grind

end

end LeanPool.PreparedRingTopology
