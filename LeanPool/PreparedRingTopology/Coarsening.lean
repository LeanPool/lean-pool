/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedRingTopology.Threshold

/-!
# Prepared ring topology: minimizer, coarsening, regimes

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

Three consequences of the closing bond, and the exact
boundaries of the model.

* Uniform ring minimizer: under the merged
  supporting-line hypothesis at mean `y` and `kappa ≥ 0`,
  the uniform ring profile minimizes ring energy among
  profiles of the same length and mean, strictly when
  `kappa > 0` and the profile has two distinct sites,
  and any tied minimizer at `kappa > 0` is identically
  `y`. The ring only adds a nonnegative bond to the open
  chain, so the merged open-chain minimizer lifts
  unchanged; topology cannot create a nonuniform winner
  where a supporting line exists.

* Coarsening witness: the four-site alternating profile
  and the four-site two-block profile have identical
  local energy, length, and mean. The alternating ring
  pays four interface bonds, the two-block ring pays
  two, and the exact difference is `4 * kappa * d^2`.
  Interfaces are priced per bond by the imported law;
  coarsening removes bonds, nothing else.

* General step: a two-block step between arbitrary
  densities `a`, `b` with block sizes `n`, `m ≥ 1` pays
  exactly two bonds on the ring, one on the open chain.

* Admissible regimes: `d = 0` is degenerate (both
  excesses zero, no flip); `kappaCrit 361 d ≤ 0` with
  `kappa ≥ 0` means neither topology beats uniform;
  `kappa < 0` is outside the model and reverses the
  ring/open ordering, which is stated and proved as a
  boundary, not used anywhere.
-/

namespace LeanPool.PreparedRingTopology

public section

open LeanPool.PreparedStability

/-! ## General step profile on the ring -/

/-- First site of a general step profile, `n ≥ 1`. -/
theorem step_head {a b : Rat} {n m : Nat}
    (hn : n ≠ 0) :
    (stabStepProfile a b n m).head? = some a := by
  unfold stabStepProfile
  rw [List.head?_append, List.head?_replicate]
  simp [hn]

/-- Last site of a general step profile, `m ≥ 1`. -/
theorem step_last {a b : Rat} {n m : Nat}
    (hm : m ≠ 0) :
    (stabStepProfile a b n m).getLast? = some b := by
  unfold stabStepProfile
  rw [List.getLast?_append, List.getLast?_replicate]
  simp [hm]

/-- Closing bond of a general step profile: the bond
from `b` back to `a`, equal to the open bond. -/
theorem step_closing {kappa a b : Rat}
    {n m : Nat} (hn : n ≠ 0) (hm : m ≠ 0) :
    ringClosing kappa (stabStepProfile a b n m)
      = stabBond kappa a b := by
  rw [ringClosing_of_head_last (step_head hn)
    (step_last hm), stabBond_symm]

/-! ## Main results -/

/-- Main 15. Uniform ring minimizer. Under the merged
supporting-line hypothesis at `y`, mean constraint
`stabDevSum y xs = 0`, and `kappa ≥ 0`, the uniform
profile minimizes ring energy at the same length.
Strict when `kappa > 0` and `xs` contains two distinct
sites (in particular when the closing jump is nonzero,
since then first and last sites are distinct). Any
nonempty tied minimizer at `kappa > 0` is identically
`y`. Reuses `stabConstant_minimizer` and
`stabConstant_unique` from the merged chain module; the
closing bond only helps the uniform profile. -/
theorem uniform_ring_minimizer {S0 kappa y s : Rat}
    {xs : List Rat} (hk : 0 ≤ kappa)
    (hsupp : ∀ x ∈ xs,
      compF S0 y + s * (x - y) ≤ compF S0 x)
    (hmean : stabDevSum y xs = 0) :
    ringEnergy S0 kappa (List.replicate xs.length y)
        ≤ ringEnergy S0 kappa xs
      ∧ (0 < kappa → (∃ a ∈ xs, ∃ b ∈ xs, a ≠ b) →
          ringEnergy S0 kappa
              (List.replicate xs.length y)
            < ringEnergy S0 kappa xs)
      ∧ (0 < kappa → xs ≠ [] →
          ringEnergy S0 kappa xs
            ≤ ringEnergy S0 kappa
                (List.replicate xs.length y) →
          ∀ x ∈ xs, x = y)
      ∧ ringEnergy S0 kappa
            (List.replicate xs.length y)
          = (xs.length : Rat) * compF S0 y := by
  have hopen := stabConstant_minimizer hk hsupp hmean
  have hunif := uniform_ring_energy S0 kappa y xs.length
  have hclose_nn := ringClosing_nonneg hk xs
  refine ⟨?_, ?_, ?_, hunif.2.2⟩
  · unfold ringEnergy
    rw [hunif.1]
    grind
  · intro hkpos hne
    have hstrict := stabConstant_strict_of_exists_ne
      hkpos hsupp hmean hne
    unfold ringEnergy
    rw [hunif.1]
    grind
  · intro hkpos hxs htie
    have hopen_le : stabChainEnergy S0 kappa xs
        ≤ stabChainEnergy S0 kappa
            (List.replicate xs.length y) := by
      unfold ringEnergy at htie
      rw [hunif.1] at htie
      grind
    exact stabConstant_unique hkpos hsupp hmean hxs
      hopen_le

/-- Main 16. Four-site coarsening witness, exact. The
alternating profile `[361-d, 361+d, 361-d, 361+d]` and
the two-block profile `[361-d, 361-d, 361+d, 361+d]`
have the same length, same sum, and same local energy.
Open coupling: three bonds against one. Closing bond:
one bond each. Ring coupling: four bonds
`8 * kappa * d^2` against two bonds `4 * kappa * d^2`.
Ring and open energy differences are both exactly
`4 * kappa * d^2`, strictly positive when `kappa > 0`
and `d ≠ 0`: coarsening wins by removing interfaces,
at the imported bond price, with no other effect. -/
theorem four_site_coarsening (S0 kappa d : Rat) :
    stabLocal S0 [361 - d, 361 + d, 361 - d, 361 + d]
        = stabLocal S0 [361 - d, 361 - d, 361 + d, 361 + d]
      ∧ stabSum [361 - d, 361 + d, 361 - d, 361 + d]
        = stabSum [361 - d, 361 - d, 361 + d, 361 + d]
      ∧ stabCoupling kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          = 6 * kappa * (d * d)
      ∧ stabCoupling kappa
            [361 - d, 361 - d, 361 + d, 361 + d]
          = 2 * kappa * (d * d)
      ∧ ringClosing kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          = 2 * kappa * (d * d)
      ∧ ringClosing kappa
            [361 - d, 361 - d, 361 + d, 361 + d]
          = 2 * kappa * (d * d)
      ∧ ringEnergy S0 kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          - ringEnergy S0 kappa
              [361 - d, 361 - d, 361 + d, 361 + d]
        = 4 * kappa * (d * d)
      ∧ stabChainEnergy S0 kappa
            [361 - d, 361 + d, 361 - d, 361 + d]
          - stabChainEnergy S0 kappa
              [361 - d, 361 - d, 361 + d, 361 + d]
        = 4 * kappa * (d * d)
      ∧ (0 < kappa → d ≠ 0 →
          ringEnergy S0 kappa
              [361 - d, 361 - d, 361 + d, 361 + d]
            < ringEnergy S0 kappa
                [361 - d, 361 + d, 361 - d, 361 + d])
      ∧ [361 - d, 361 - d, 361 + d, 361 + d]
          = twoBlock d 2 := by
  have hlocal : stabLocal S0
        [361 - d, 361 + d, 361 - d, 361 + d]
      = stabLocal S0 [361 - d, 361 - d, 361 + d, 361 + d] := by
    simp [stabLocal]
    grind
  have hsum : stabSum [361 - d, 361 + d, 361 - d, 361 + d]
      = stabSum [361 - d, 361 - d, 361 + d, 361 + d] := by
    simp [stabSum]
    grind
  have hcoup_alt : stabCoupling kappa
        [361 - d, 361 + d, 361 - d, 361 + d]
      = 6 * kappa * (d * d) := by
    simp [stabCoupling]
    grind
  have hcoup_block : stabCoupling kappa
        [361 - d, 361 - d, 361 + d, 361 + d]
      = 2 * kappa * (d * d) := by
    simp [stabCoupling]
    grind
  have hclose_alt : ringClosing kappa
        [361 - d, 361 + d, 361 - d, 361 + d]
      = 2 * kappa * (d * d) := by
    have h : ringClosing kappa
          [361 - d, 361 + d, 361 - d, 361 + d]
        = stabBond kappa (361 + d) (361 - d) :=
      ringClosing_of_head_last rfl rfl
    rw [h]
    exact (bond_reflected kappa d).2
  have hclose_block : ringClosing kappa
        [361 - d, 361 - d, 361 + d, 361 + d]
      = 2 * kappa * (d * d) := by
    have h : ringClosing kappa
          [361 - d, 361 - d, 361 + d, 361 + d]
        = stabBond kappa (361 + d) (361 - d) :=
      ringClosing_of_head_last rfl rfl
    rw [h]
    exact (bond_reflected kappa d).2
  have hring_diff : ringEnergy S0 kappa
        [361 - d, 361 + d, 361 - d, 361 + d]
      - ringEnergy S0 kappa
          [361 - d, 361 - d, 361 + d, 361 + d]
      = 4 * kappa * (d * d) := by
    unfold ringEnergy stabChainEnergy
    rw [hclose_alt, hclose_block, hcoup_alt,
      hcoup_block, hlocal]
    generalize stabLocal S0
      [361 - d, 361 - d, 361 + d, 361 + d] = L
    generalize kappa * (d * d) = K
    grind
  have hopen_diff : stabChainEnergy S0 kappa
        [361 - d, 361 + d, 361 - d, 361 + d]
      - stabChainEnergy S0 kappa
          [361 - d, 361 - d, 361 + d, 361 + d]
      = 4 * kappa * (d * d) := by
    unfold stabChainEnergy
    rw [hcoup_alt, hcoup_block, hlocal]
    generalize stabLocal S0
      [361 - d, 361 - d, 361 + d, 361 + d] = L
    generalize kappa * (d * d) = K
    grind
  refine ⟨hlocal, hsum, hcoup_alt, hcoup_block,
    hclose_alt, hclose_block, hring_diff, hopen_diff,
    ?_, ?_⟩
  · intro hk hd
    have hpos : 0 < 4 * kappa * (d * d) :=
      Rat.mul_pos (Rat.mul_pos (by grind) hk)
        (sq_pos_ring hd)
    grind
  · rfl

/-- Main 17. General two-block step on the ring,
arbitrary densities `a`, `b` and block sizes
`n, m ≥ 1`: ring energy is local energy plus exactly
two bonds; open energy is local plus one; excess over
the uniform-`a` ring profile is
`m * (compF S0 b - compF S0 a) + 2 * stabBond kappa a b`,
and symmetrically over uniform-`b`. The reflected
profile of `Ring` is the special case
`a = 361 - d`, `b = 361 + d`, `m = n`. -/
theorem step_ring_energy_general {S0 kappa a b : Rat}
    {n m : Nat} (hn : n ≠ 0) (hm : m ≠ 0) :
    ringClosing kappa (stabStepProfile a b n m)
        = stabBond kappa a b
      ∧ stabChainEnergy S0 kappa
            (stabStepProfile a b n m)
          = (n : Rat) * compF S0 a
            + (m : Rat) * compF S0 b
            + stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          = (n : Rat) * compF S0 a
            + (m : Rat) * compF S0 b
            + 2 * stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          - ringEnergy S0 kappa
              (List.replicate (n + m) a)
        = (m : Rat) * (compF S0 b - compF S0 a)
          + 2 * stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          - ringEnergy S0 kappa
              (List.replicate (n + m) b)
        = (n : Rat) * (compF S0 a - compF S0 b)
          + 2 * stabBond kappa a b
      ∧ ringEnergy S0 kappa (stabStepProfile a b n m)
          - stabChainEnergy S0 kappa
              (stabStepProfile a b n m)
        = stabBond kappa a b := by
  have hclose := step_closing (kappa := kappa) (a := a) (b := b) hn hm
  have hopen : stabChainEnergy S0 kappa
        (stabStepProfile a b n m)
      = (n : Rat) * compF S0 a
        + (m : Rat) * compF S0 b
        + stabBond kappa a b :=
    stabStepProfile_energy hn hm
  have hring : ringEnergy S0 kappa
        (stabStepProfile a b n m)
      = (n : Rat) * compF S0 a
        + (m : Rat) * compF S0 b
        + 2 * stabBond kappa a b := by
    unfold ringEnergy
    rw [hopen, hclose]
    generalize (n : Rat) * compF S0 a = A
    generalize (m : Rat) * compF S0 b = B
    generalize stabBond kappa a b = K
    grind
  refine ⟨hclose, hopen, hring, ?_, ?_, ?_⟩
  · rw [hring,
      (uniform_ring_energy S0 kappa a (n + m)).2.2]
    have hc : (((n + m : Nat)) : Rat)
        = (n : Rat) + (m : Rat) := by grind
    rw [hc]
    generalize compF S0 a = A
    generalize compF S0 b = B
    generalize (n : Rat) = N
    generalize (m : Rat) = M
    generalize stabBond kappa a b = K
    grind
  · rw [hring,
      (uniform_ring_energy S0 kappa b (n + m)).2.2]
    have hc : (((n + m : Nat)) : Rat)
        = (n : Rat) + (m : Rat) := by grind
    rw [hc]
    generalize compF S0 a = A
    generalize compF S0 b = B
    generalize (n : Rat) = N
    generalize (m : Rat) = M
    generalize stabBond kappa a b = K
    grind
  · unfold ringEnergy
    rw [hclose]
    generalize stabChainEnergy S0 kappa
      (stabStepProfile a b n m) = E
    generalize stabBond kappa a b = K
    grind

/-- Main 18. Admissible regimes, exact boundaries.
Degenerate split `d = 0`: both excesses are zero at
every coupling and size, so there is no flip.
Nonpositive critical coupling `kappaCrit 361 d ≤ 0`
with `kappa ≥ 0`, `d ≠ 0`, `n ≥ 1`: neither topology
beats uniform, both excesses are nonnegative. Zero
coupling: ring and open excesses coincide. Negative
coupling is outside the model: the closing bond is
negative, ring excess is strictly below open excess
for `d ≠ 0`, and the ring/open ordering of Main 2
reverses; nothing in this package uses `kappa < 0`. -/
theorem admissible_regimes (S0 : Rat) :
    (∀ kappa : Rat, ∀ n : Nat, n ≠ 0 →
        openExcess S0 kappa 0 n = 0
        ∧ ringExcess S0 kappa 0 n = 0
        ∧ ¬ openExcess S0 kappa 0 n < 0
        ∧ ¬ ringExcess S0 kappa 0 n < 0)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          kappaCrit 361 d ≤ 0 → 0 ≤ kappa →
          0 ≤ openExcess S0 kappa d n
          ∧ 0 ≤ ringExcess S0 kappa d n
          ∧ ¬ openExcess S0 kappa d n < 0
          ∧ ¬ ringExcess S0 kappa d n < 0)
      ∧ (∀ d : Rat, ∀ n : Nat, n ≠ 0 →
          ringExcess S0 0 d n = openExcess S0 0 d n
          ∧ ringExcess S0 0 d n
            = (n : Rat) * splitDelta S0 361 d)
      ∧ (∀ kappa d : Rat, ∀ n : Nat, n ≠ 0 → d ≠ 0 →
          kappa < 0 →
          ringExcess S0 kappa d n
            < openExcess S0 kappa d n
          ∧ ringClosing kappa (twoBlock d n) < 0
          ∧ ringEnergy S0 kappa (twoBlock d n)
            < stabChainEnergy S0 kappa (twoBlock d n)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro kappa n hn
    have hopen : openExcess S0 kappa 0 n = 0 := by
      rw [(two_block_open_excess hn).1,
        splitDelta_zero_d]
      grind
    have hring : ringExcess S0 kappa 0 n = 0 := by
      rw [(two_block_ring_excess hn).1,
        splitDelta_zero_d]
      grind
    exact ⟨hopen, hring, by grind, by grind⟩
  · intro kappa d n hn hd hkc hk
    have hnR : (0 : Rat) < n := nat_cast_pos_ring hn
    have hopenCrit : openCrit d n ≤ 0 := by
      unfold openCrit
      have hmul := Rat.mul_nonneg
        (nat_cast_nonneg_ring n)
        (by grind : (0 : Rat) ≤ -kappaCrit 361 d)
      have hexp : (n : Rat) * -kappaCrit 361 d
          = -((n : Rat) * kappaCrit 361 d) := by grind
      rw [hexp] at hmul
      grind
    have hringCrit : ringCrit d n ≤ 0 := by
      unfold ringCrit
      unfold openCrit at hopenCrit
      grind
    have hopen_not : ¬ openExcess S0 kappa d n < 0 := by
      intro hneg
      have := (open_threshold_trichotomy
        (S0 := S0) (kappa := kappa) hn hd).1.mp hneg
      grind
    have hring_not : ¬ ringExcess S0 kappa d n < 0 := by
      intro hneg
      have := (ring_threshold_trichotomy
        (S0 := S0) (kappa := kappa) hn hd).1.mp hneg
      grind
    exact ⟨by grind, by grind, hopen_not, hring_not⟩
  · intro d n hn
    have hdiff := (two_block_interface_count
      (S0 := S0) (kappa := 0) (d := d) hn).2.2.2.1
    have hopen := (two_block_open_excess
      (S0 := S0) (kappa := 0) (d := d) hn).1
    constructor <;> grind
  · intro kappa d n hn hd hk
    have hdiff := (two_block_interface_count
      (S0 := S0) (kappa := kappa) (d := d) hn).2.2.2.1
    have hclose := twoBlock_closing
      (kappa := kappa) (d := d) hn
    have hneg : 2 * kappa * (d * d) < 0 := by
      have hpos := Rat.mul_pos
        (by grind : (0 : Rat) < -kappa)
        (sq_pos_ring hd)
      grind
    refine ⟨by grind, by grind, ?_⟩
    unfold ringEnergy
    grind

end

end LeanPool.PreparedRingTopology
