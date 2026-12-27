/-
Copyright (c) 2026 Joe Bolle. Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedRingTopology.Ring

/-!
# Prepared ring topology: thresholds and the flip

Candidate only. Claims only what is proved below.
Lean core only, no Mathlib.

From the exact excesses of `Ring`, for `n ≥ 1` and
`d ≠ 0`:

* open two-block beats uniform iff
  `kappa < n * kappaCrit 361 d`, ties at equality,
  loses above;
* ring two-block beats uniform iff
  `kappa < n * kappaCrit 361 d / 2`, ties at equality,
  loses above.

The ring threshold is exactly half the open threshold.
When `kappaCrit 361 d > 0` the interval
`[n * kappaCrit 361 d / 2, n * kappaCrit 361 d)` is
nonempty, and at every coupling in it the open two-block
profile beats uniform while the ring two-block profile
does not. Same sites, same mean, same local energy, same
bond law: closing the chain flips the verdict. At the
existing witness `d = 184`, `kappaCrit 361 184` lies
between `23 / 100` and `47 / 200` by the merged bounds,
so the flip interval is explicit.

Finite size: both critical couplings grow linearly in
the block size `n`, with exact increments, and are
unbounded as `n` grows when `kappaCrit 361 d > 0`. The
per-site ring interface cost `4 * kappa * d^2 / (n + n)`
is exact and tends to zero in the exact epsilon sense:
for every `eps > 0` there is a block size beyond which
it is below `eps` (Archimedean over `Rat`). Topology
flips the verdict at every finite size, but the per-site
price of the second interface vanishes in the large
limit; both statements are proved, neither is blurred
into the other.
-/

namespace LeanPool.PreparedRingTopology

public section

open LeanPool.PreparedStability

/-! ## Sign of a factored excess -/

/-- Sign trichotomy for a positive multiple: the sign of
`c * x` is the sign of `x`, in all three cases. -/
theorem sign_factor_trichotomy {c x : Rat}
    (hc : 0 < c) :
    (c * x < 0 ↔ x < 0)
      ∧ (c * x = 0 ↔ x = 0)
      ∧ (0 < c * x ↔ 0 < x)
      ∧ (c * x ≤ 0 ↔ x ≤ 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    · intro h
      by_cases hx : x < 0
      · exact hx
      · have hnn := Rat.mul_nonneg
          (by grind : (0 : Rat) ≤ c)
          (by grind : (0 : Rat) ≤ x)
        grind
    · intro h
      have := Rat.mul_pos hc
        (by grind : (0 : Rat) < -x)
      grind
  · constructor
    · intro h
      by_cases hx : x = 0
      · exact hx
      · by_cases hlt : x < 0
        · have := Rat.mul_pos hc
            (by grind : (0 : Rat) < -x)
          grind
        · have := Rat.mul_pos hc
            (by grind : (0 : Rat) < x)
          grind
    · intro h
      rw [h]
      grind
  · constructor
    · intro h
      by_cases hx : 0 < x
      · exact hx
      · have hnn := Rat.mul_nonneg
          (by grind : (0 : Rat) ≤ c)
          (by grind : (0 : Rat) ≤ -x)
        grind
    · intro h
      exact Rat.mul_pos hc h
  · constructor
    · intro h
      by_cases hx : x ≤ 0
      · exact hx
      · have := Rat.mul_pos hc
          (by grind : (0 : Rat) < x)
        grind
    · intro h
      by_cases hx : x = 0
      · rw [hx]
        grind
      · have := Rat.mul_pos hc
          (by grind : (0 : Rat) < -x)
        grind

/-- Division below epsilon, exact form: for `n > 0`,
`a / n < eps` iff `a < eps * n`. -/
theorem div_lt_iff_pos_ring {a eps n : Rat}
    (hn : 0 < n) :
    a / n < eps ↔ a < eps * n := by
  have hinv : 0 < n⁻¹ := Rat.inv_pos.mpr hn
  constructor
  · intro h
    have hmul := Rat.mul_lt_mul_of_pos_right h hn
    have e : a / n * n = a := by grind
    grind
  · intro h
    have hmul := Rat.mul_lt_mul_of_pos_right h hinv
    have e1 : a / n = a * n⁻¹ := by grind
    have e2 : eps * n * n⁻¹ = eps := by grind
    grind

/-! ## Main results: thresholds -/

/-- Main 9. Open-chain threshold trichotomy, `n ≥ 1`,
`d ≠ 0`: the open two-block profile beats uniform iff
`kappa < openCrit d n = n * kappaCrit 361 d`, ties
exactly at the threshold, and loses above it. This is
the finite-size form of the merged two-site threshold:
the local gain scales with `n`, the single interface
does not. -/
theorem open_threshold_trichotomy {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) (hd : d ≠ 0) :
    (openExcess S0 kappa d n < 0
        ↔ kappa < openCrit d n)
      ∧ (openExcess S0 kappa d n = 0
        ↔ kappa = openCrit d n)
      ∧ (0 < openExcess S0 kappa d n
        ↔ openCrit d n < kappa)
      ∧ (openExcess S0 kappa d n ≤ 0
        ↔ kappa ≤ openCrit d n)
      ∧ openCrit d n = (n : Rat) * kappaCrit 361 d := by
  have hfact := (two_block_open_excess
    (S0 := S0) (kappa := kappa) (d := d) hn).2.2
  have hc : (0 : Rat) < 2 * (d * d) :=
    Rat.mul_pos (by grind) (sq_pos_ring hd)
  have hsign := sign_factor_trichotomy
    (c := 2 * (d * d)) (x := kappa - openCrit d n) hc
  refine ⟨?_, ?_, ?_, ?_, rfl⟩
  · rw [hfact]
    constructor
    · intro h
      have := hsign.1.mp h
      grind
    · intro h
      exact hsign.1.mpr (by grind)
  · rw [hfact]
    constructor
    · intro h
      have := hsign.2.1.mp h
      grind
    · intro h
      exact hsign.2.1.mpr (by grind)
  · rw [hfact]
    constructor
    · intro h
      have := hsign.2.2.1.mp h
      grind
    · intro h
      exact hsign.2.2.1.mpr (by grind)
  · rw [hfact]
    constructor
    · intro h
      have := hsign.2.2.2.mp h
      grind
    · intro h
      exact hsign.2.2.2.mpr (by grind)

/-- Main 10. Ring threshold trichotomy, `n ≥ 1`,
`d ≠ 0`: the ring two-block profile beats uniform iff
`kappa < ringCrit d n = n * kappaCrit 361 d / 2`, ties
exactly at the threshold, loses above it. The ring
threshold is exactly half the open threshold of Main 9:
two interfaces, each priced by the same bond law. -/
theorem ring_threshold_trichotomy {S0 kappa d : Rat}
    {n : Nat} (hn : n ≠ 0) (hd : d ≠ 0) :
    (ringExcess S0 kappa d n < 0
        ↔ kappa < ringCrit d n)
      ∧ (ringExcess S0 kappa d n = 0
        ↔ kappa = ringCrit d n)
      ∧ (0 < ringExcess S0 kappa d n
        ↔ ringCrit d n < kappa)
      ∧ (ringExcess S0 kappa d n ≤ 0
        ↔ kappa ≤ ringCrit d n)
      ∧ ringCrit d n
        = (n : Rat) * kappaCrit 361 d / 2
      ∧ 2 * ringCrit d n = openCrit d n := by
  have hfact := (two_block_ring_excess
    (S0 := S0) (kappa := kappa) (d := d) hn).2.2
  have hc : (0 : Rat) < 4 * (d * d) :=
    Rat.mul_pos (by grind) (sq_pos_ring hd)
  have hsign := sign_factor_trichotomy
    (c := 4 * (d * d)) (x := kappa - ringCrit d n) hc
  refine ⟨?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [hfact]
    constructor
    · intro h
      have := hsign.1.mp h
      grind
    · intro h
      exact hsign.1.mpr (by grind)
  · rw [hfact]
    constructor
    · intro h
      have := hsign.2.1.mp h
      grind
    · intro h
      exact hsign.2.1.mpr (by grind)
  · rw [hfact]
    constructor
    · intro h
      have := hsign.2.2.1.mp h
      grind
    · intro h
      exact hsign.2.2.1.mpr (by grind)
  · rw [hfact]
    constructor
    · intro h
      have := hsign.2.2.2.mp h
      grind
    · intro h
      exact hsign.2.2.2.mpr (by grind)
  · unfold ringCrit openCrit
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    grind

/-- Main 11. Topology flip interval. If
`kappaCrit 361 d > 0`, `n ≥ 1`, and `d ≠ 0`, then
`ringCrit d n < openCrit d n`, the interval
`[ringCrit d n, openCrit d n)` is nonempty (its left
endpoint is a witness), and at every coupling in it the
open two-block profile beats uniform while the ring
two-block profile does not beat uniform. At the left
endpoint the ring profile ties uniform exactly while
the open profile already wins strictly. Closing the
chain, with no other change, flips the verdict. -/
theorem topology_flip_interval {S0 d : Rat}
    {n : Nat} (hn : n ≠ 0) (hd : d ≠ 0)
    (hkc : 0 < kappaCrit 361 d) :
    ringCrit d n < openCrit d n
      ∧ (∃ kappa : Rat, ringCrit d n ≤ kappa
          ∧ kappa < openCrit d n
          ∧ openExcess S0 kappa d n < 0
          ∧ ¬ ringExcess S0 kappa d n < 0)
      ∧ (∀ kappa : Rat, ringCrit d n ≤ kappa →
          kappa < openCrit d n →
          openExcess S0 kappa d n < 0
          ∧ ¬ ringExcess S0 kappa d n < 0
          ∧ 0 ≤ ringExcess S0 kappa d n)
      ∧ openExcess S0 (ringCrit d n) d n < 0
      ∧ ringExcess S0 (ringCrit d n) d n = 0
      ∧ openCrit d n - ringCrit d n
        = (n : Rat) * kappaCrit 361 d / 2 := by
  have hnR : (0 : Rat) < n := nat_cast_pos_ring hn
  have hgap : openCrit d n - ringCrit d n
      = (n : Rat) * kappaCrit 361 d / 2 := by
    unfold openCrit ringCrit
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    grind
  have hgap_pos : 0 < openCrit d n - ringCrit d n := by
    rw [hgap]
    have := Rat.mul_pos hnR hkc
    grind
  have hlt : ringCrit d n < openCrit d n := by grind
  have hforall : ∀ kappa : Rat, ringCrit d n ≤ kappa →
      kappa < openCrit d n →
      openExcess S0 kappa d n < 0
      ∧ ¬ ringExcess S0 kappa d n < 0
      ∧ 0 ≤ ringExcess S0 kappa d n := by
    intro kappa h1 h2
    have hopen := (open_threshold_trichotomy
      (S0 := S0) (kappa := kappa) hn hd).1.mpr h2
    have hring_not : ¬ ringExcess S0 kappa d n < 0 := by
      intro hneg
      have := (ring_threshold_trichotomy
        (S0 := S0) (kappa := kappa) hn hd).1.mp hneg
      grind
    refine ⟨hopen, hring_not, by grind⟩
  refine ⟨hlt, ?_, hforall, ?_, ?_, hgap⟩
  · refine ⟨ringCrit d n, by grind, hlt, ?_, ?_⟩
    · exact (hforall (ringCrit d n) (by grind) hlt).1
    · exact (hforall (ringCrit d n) (by grind) hlt).2.1
  · exact (hforall (ringCrit d n) (by grind) hlt).1
  · exact (ring_threshold_trichotomy
      (S0 := S0) (kappa := ringCrit d n) hn hd).2.1.mpr rfl

/-- Main 12. Flip at the existing witness `d = 184`:
phases `177` and `545`, the integer convex bounds of
`Potential`. The merged bounds
`23 / 100 < kappaCrit 361 184 < 47 / 200` give positivity,
so for every block size `n ≥ 1` the flip interval is
nonempty, with explicit rational brackets
`23 * n / 200 < ringCrit 184 n` and
`openCrit 184 n < 47 * n / 200`, and at
`kappa = ringCrit 184 n` the open profile wins while
the ring profile ties. No new number is introduced:
`184` and its bounds are the merged witness. -/
theorem topology_flip_184 (S0 : Rat) {n : Nat}
    (hn : n ≠ 0) :
    23 / 100 < kappaCrit 361 184
      ∧ kappaCrit 361 184 < 47 / 200
      ∧ 0 < kappaCrit 361 184
      ∧ ringCrit 184 n < openCrit 184 n
      ∧ 23 * (n : Rat) / 200 < ringCrit 184 n
      ∧ openCrit 184 n < 47 * (n : Rat) / 200
      ∧ openExcess S0 (ringCrit 184 n) 184 n < 0
      ∧ ringExcess S0 (ringCrit 184 n) 184 n = 0
      ∧ (∀ kappa : Rat, ringCrit 184 n ≤ kappa →
          kappa < openCrit 184 n →
          openExcess S0 kappa 184 n < 0
          ∧ ¬ ringExcess S0 kappa 184 n < 0)
      ∧ 361 - 184 = 177 ∧ 361 + 184 = (545 : Rat) := by
  have hb := kappaCrit_361_184_bounds
  have hpos : 0 < kappaCrit 361 184 := by grind
  have hnR : (0 : Rat) < n := nat_cast_pos_ring hn
  have hflip := topology_flip_interval
    (S0 := S0) (d := 184) hn (by grind) hpos
  have hlow : 23 * (n : Rat) / 200 < ringCrit 184 n := by
    unfold ringCrit
    have hmul := Rat.mul_pos hnR
      (by grind : (0 : Rat)
        < kappaCrit 361 184 - 23 / 100)
    have hexp : (n : Rat)
        * (kappaCrit 361 184 - 23 / 100)
        = (n : Rat) * kappaCrit 361 184
          - 23 * (n : Rat) / 100 := by grind
    rw [hexp] at hmul
    grind
  have hhigh : openCrit 184 n < 47 * (n : Rat) / 200 := by
    unfold openCrit
    have hmul := Rat.mul_pos hnR
      (by grind : (0 : Rat)
        < 47 / 200 - kappaCrit 361 184)
    have hexp : (n : Rat)
        * (47 / 200 - kappaCrit 361 184)
        = 47 * (n : Rat) / 200
          - (n : Rat) * kappaCrit 361 184 := by grind
    rw [hexp] at hmul
    grind
  refine ⟨hb.1, hb.2, hpos, hflip.1, hlow, hhigh,
    hflip.2.2.2.1, hflip.2.2.2.2.1, ?_,
    split_phases_184.1, split_phases_184.2⟩
  intro kappa h1 h2
  have h := hflip.2.2.1 kappa h1 h2
  exact ⟨h.1, h.2.1⟩

/-- Main 13. Finite-size scaling, exact. Both critical
couplings are linear in the block size `n` with exact
increments `kappaCrit 361 d` (open) and
`kappaCrit 361 d / 2` (ring) per added site per block;
the ring threshold is half the open at every size; when
`kappaCrit 361 d > 0` both are strictly increasing in
`n` and unbounded: for every bound `K` some block size
has ring critical coupling above `K`, so at any fixed
coupling a large enough two-block profile beats uniform
even on the ring. -/
theorem ring_critical_coupling_linear {d : Rat}
    (hkc : 0 < kappaCrit 361 d) :
    (∀ n : Nat, ringCrit d n
        = (n : Rat) * kappaCrit 361 d / 2
      ∧ openCrit d n = (n : Rat) * kappaCrit 361 d
      ∧ 2 * ringCrit d n = openCrit d n)
      ∧ (∀ n : Nat, ringCrit d (n + 1) - ringCrit d n
          = kappaCrit 361 d / 2
        ∧ openCrit d (n + 1) - openCrit d n
          = kappaCrit 361 d)
      ∧ (∀ m n : Nat, m < n →
          ringCrit d m < ringCrit d n
          ∧ openCrit d m < openCrit d n)
      ∧ (∀ K : Rat, ∃ n : Nat, n ≠ 0
          ∧ K < ringCrit d n ∧ K < openCrit d n)
      ∧ ringCrit d 1 = kappaCrit 361 d / 2
      ∧ openCrit d 1 = kappaCrit 361 d := by
  have hform : ∀ n : Nat, ringCrit d n
        = (n : Rat) * kappaCrit 361 d / 2
      ∧ openCrit d n = (n : Rat) * kappaCrit 361 d
      ∧ 2 * ringCrit d n = openCrit d n := by
    intro n
    refine ⟨rfl, rfl, ?_⟩
    unfold ringCrit openCrit
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    grind
  refine ⟨hform, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    have hc : (((n + 1 : Nat)) : Rat)
        = (n : Rat) + 1 := by simp
    unfold ringCrit openCrit
    rw [hc]
    generalize (n : Rat) = N
    generalize kappaCrit 361 d = Kc
    constructor <;> grind
  · intro m n hmn
    have hcast : (m : Rat) < n := by
      have h1 : m + 1 ≤ n := hmn
      have h2 : ((m + 1 : Nat) : Rat) ≤ n := by
        exact_mod_cast h1
      have hc : (((m + 1 : Nat)) : Rat)
          = (m : Rat) + 1 := by simp
      rw [hc] at h2
      grind
    have hmul := Rat.mul_pos
      (by grind : (0 : Rat) < (n : Rat) - m) hkc
    have hexp : ((n : Rat) - m) * kappaCrit 361 d
        = (n : Rat) * kappaCrit 361 d
          - (m : Rat) * kappaCrit 361 d := by grind
    rw [hexp] at hmul
    unfold ringCrit openCrit
    constructor <;> grind
  · intro K
    obtain ⟨n, hn⟩ := exists_nat_gt_ring
      (2 * K / kappaCrit 361 d)
    refine ⟨n + 1, by simp, ?_, ?_⟩
    · have hnR : (0 : Rat) < (n : Rat) + 1 := by
        have := nat_cast_nonneg_ring n
        grind
      have hmul := Rat.mul_pos hnR hkc
      have hK : 2 * K < ((n : Rat) + 1)
          * kappaCrit 361 d := by
        by_cases hlt : 2 * K < ((n : Rat) + 1)
            * kappaCrit 361 d
        · exact hlt
        · have hle : (n : Rat)
              ≤ 2 * K / kappaCrit 361 d := by
            by_cases he : (n : Rat)
                ≤ 2 * K / kappaCrit 361 d
            · exact he
            · have hpos : 0 < kappaCrit 361 d
                  * ((n : Rat)
                    - 2 * K / kappaCrit 361 d) :=
                Rat.mul_pos hkc (by grind)
              have e : kappaCrit 361 d
                  * (2 * K / kappaCrit 361 d)
                  = 2 * K := by grind
              grind
          grind
      unfold ringCrit
      have hc : (((n + 1 : Nat)) : Rat)
          = (n : Rat) + 1 := by simp
      rw [hc]
      grind
    · have hring : K < ringCrit d (n + 1) := by
        have hnR : (0 : Rat) < (n : Rat) + 1 := by
          have := nat_cast_nonneg_ring n
          grind
        have hK : 2 * K < ((n : Rat) + 1)
            * kappaCrit 361 d := by
          by_cases hlt : 2 * K < ((n : Rat) + 1)
              * kappaCrit 361 d
          · exact hlt
          · have hle : (n : Rat)
                ≤ 2 * K / kappaCrit 361 d := by
              by_cases he : (n : Rat)
                  ≤ 2 * K / kappaCrit 361 d
              · exact he
              · have hpos : 0 < kappaCrit 361 d
                    * ((n : Rat)
                      - 2 * K / kappaCrit 361 d) :=
                  Rat.mul_pos hkc (by grind)
                have e : kappaCrit 361 d
                    * (2 * K / kappaCrit 361 d)
                    = 2 * K := by grind
                grind
            grind
        unfold ringCrit
        have hc : (((n + 1 : Nat)) : Rat)
            = (n : Rat) + 1 := by simp
        rw [hc]
        grind
      have h2 := (hform (n + 1)).2.2
      have hring_pos : 0 < ringCrit d (n + 1) := by
        unfold ringCrit
        have hc : (((n + 1 : Nat)) : Rat)
            = (n : Rat) + 1 := by simp
        rw [hc]
        have hnR : (0 : Rat) < (n : Rat) + 1 := by
          have := nat_cast_nonneg_ring n
          grind
        have hmul := Rat.mul_pos hnR hkc
        grind
      grind
  · unfold ringCrit
    grind
  · unfold openCrit
    grind

/-- Main 14. Per-site interface cost, exact and in the
epsilon sense. For `n ≥ 1` the ring interface cost per
site is `4 * kappa * d^2 / (n + n) = 2 * kappa * d^2 / n`
and the ring excess per site is
`splitDelta S0 361 d / 2 + 2 * kappa * d^2 / n`. At
`kappa ≥ 0`, for every `eps > 0` there is a block size
`N ≥ 1` beyond which the per-site interface cost is
nonnegative and below `eps`, so the per-site ring
excess lies within `eps` above the local per-site gain
term. Archimedean over `Rat`, no limit machinery. -/
theorem per_site_interface_cost {S0 kappa d : Rat}
    (hk : 0 ≤ kappa) :
    (∀ n : Nat, n ≠ 0 →
        4 * kappa * (d * d) / (((n + n : Nat)) : Rat)
          = 2 * kappa * (d * d) / (n : Rat)
        ∧ ringExcess S0 kappa d n
            / (((n + n : Nat)) : Rat)
          = splitDelta S0 361 d / 2
            + 2 * kappa * (d * d) / (n : Rat))
      ∧ (∀ eps : Rat, 0 < eps → ∃ N : Nat, N ≠ 0
          ∧ ∀ n : Nat, N ≤ n →
            0 ≤ 4 * kappa * (d * d)
                / (((n + n : Nat)) : Rat)
            ∧ 4 * kappa * (d * d)
                / (((n + n : Nat)) : Rat) < eps
            ∧ splitDelta S0 361 d / 2
                ≤ ringExcess S0 kappa d n
                  / (((n + n : Nat)) : Rat)
            ∧ ringExcess S0 kappa d n
                / (((n + n : Nat)) : Rat)
              < splitDelta S0 361 d / 2 + eps) := by
  have hexact : ∀ n : Nat, n ≠ 0 →
        4 * kappa * (d * d) / (((n + n : Nat)) : Rat)
          = 2 * kappa * (d * d) / (n : Rat)
        ∧ ringExcess S0 kappa d n
            / (((n + n : Nat)) : Rat)
          = splitDelta S0 361 d / 2
            + 2 * kappa * (d * d) / (n : Rat) := by
    intro n hn
    have hnR : (0 : Rat) < n := nat_cast_pos_ring hn
    have hc : (((n + n : Nat)) : Rat)
        = (n : Rat) + (n : Rat) := by grind
    constructor
    · rw [hc]
      generalize (n : Rat) = N
      generalize kappa * (d * d) = K
      grind
    · rw [hc, (two_block_ring_excess (d := d) hn).1]
      have hnne : (n : Rat) ≠ 0 := by grind
      have key : ∀ N S K : Rat, N ≠ 0 →
          (N * S + 4 * K) / (N + N)
            = S / 2 + 2 * K / N := by
        intro N S K hN
        grind
      have hkey := key (n : Rat) (splitDelta S0 361 d)
        (kappa * (d * d)) hnne
      grind
  refine ⟨hexact, ?_⟩
  intro eps heps
  obtain ⟨N0, hN0⟩ := exists_nat_gt_ring
    (2 * kappa * (d * d) / eps)
  refine ⟨N0 + 1, by simp, ?_⟩
  intro n hnN
  have hn : n ≠ 0 := by
    intro h
    rw [h] at hnN
    simp at hnN
  have hnR : (0 : Rat) < n := nat_cast_pos_ring hn
  have hNcast : ((N0 + 1 : Nat) : Rat) ≤ n := by
    exact_mod_cast hnN
  have hc1 : (((N0 + 1 : Nat)) : Rat)
      = (N0 : Rat) + 1 := by simp
  rw [hc1] at hNcast
  have hcost_nn : 0 ≤ 2 * kappa * (d * d) / (n : Rat) := by
    have hnum : 0 ≤ 2 * kappa * (d * d) :=
      Rat.mul_nonneg (Rat.mul_nonneg (by grind) hk)
        (sq_nonneg_ring d)
    exact ratDiv_nonneg hnum hnR
  have hcost_lt : 2 * kappa * (d * d) / (n : Rat)
      < eps := by
    rw [div_lt_iff_pos_ring hnR]
    by_cases hlt : 2 * kappa * (d * d) < eps * n
    · exact hlt
    · have hle : (N0 : Rat)
          ≤ 2 * kappa * (d * d) / eps := by
        by_cases he : (N0 : Rat)
            ≤ 2 * kappa * (d * d) / eps
        · exact he
        · have hpos : 0 < eps
              * ((N0 : Rat)
                - 2 * kappa * (d * d) / eps) :=
            Rat.mul_pos heps (by grind)
          have e : eps
              * (2 * kappa * (d * d) / eps)
              = 2 * kappa * (d * d) := by grind
          have hmul := Rat.mul_pos
            (by grind : (0 : Rat) < (n : Rat) - N0)
            heps
          grind
      grind
  have h1 := (hexact n hn).1
  have h2 := (hexact n hn).2
  refine ⟨by rw [h1]; exact hcost_nn,
    by rw [h1]; exact hcost_lt, ?_, ?_⟩
  · rw [h2]
    grind
  · rw [h2]
    grind

end

end LeanPool.PreparedRingTopology
