/-
Copyright (c) 2026 Joe Bolle and Kai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.GriffithFlawInterface.Basic
public import LeanPool.PreparedStability.Dynamics
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Order.Monotone.Basic

/-! # Declared crack dynamics

The crack step adds the declared gain times the width's deviation from critical width. With
positive gain, the critical width is an unstable equilibrium. The algebraic orbit continues
beyond the specimen, while admissible histories use only positive widths at most the specimen
size. The deviation is geometric. With positive gain, supercritical flaws grow and subcritical
flaws shrink, and an orbit started away from critical width never reaches it in finite steps.
Energy along the orbit is the barrier minus the drive times the squared deviation. Positive
width ramps cross critical width in finite steps when they start below it. Accumulation closed
forms are exact. -/

namespace LeanPool.GriffithFlawInterface

public section

/-- The crack step adds `lam` times the width's deviation from the critical width.
A positive `lam` moves the width away from criticality. -/
@[expose] def crackStep (lam crit a : Rat) : Rat :=
  a + lam * (a - crit)

/-- Declared crack orbit from initial width a0. -/
@[expose] def crackOrbit (lam crit a0 : Rat) : Nat → Rat
  | 0 => a0
  | n + 1 => crackStep lam crit (crackOrbit lam crit a0 n)

/-- Accumulated orbit widths over the first n steps. -/
@[expose] def accumOrbit (lam crit a0 : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumOrbit lam crit a0 n
      + crackOrbit lam crit a0 n

/-- Geometric sum of ratio r over the first n terms. -/
@[expose] def geom (r : Rat) (n : Nat) : Rat :=
  (Finset.range n).sum (fun k => r ^ k)

/-- Width ramp from a0 with declared step d. -/
@[expose] def rampWidth (a0 d : Rat) (n : Nat) : Rat :=
  a0 + n * d

/-- Accumulated ramp widths over the first n steps. -/
@[expose] def accumRamp (a0 d : Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => accumRamp a0 d n + rampWidth a0 d n

/-- Triangular sum of the first n step indices. -/
@[expose] def tri : Nat → Rat
  | 0 => 0
  | n + 1 => tri n + n

private theorem geomPow_eq_pow (r : Rat) (n : Nat) :
    PreparedStability.geomPow r n = r ^ n := by
  induction n with
  | zero => simp [PreparedStability.geomPow_zero]
  | succ n inductionHypothesis =>
    rw [PreparedStability.geomPow_succ, inductionHypothesis, pow_succ, mul_comm]

/-- Two-site relaxation with parameter `-lam` reproduces the crack orbit on its first site. -/
theorem crackOrbit_eq_relaxIter (lam crit a0 : Rat) (n : Nat) :
    crackOrbit lam crit a0 n =
      (PreparedStability.relaxIter (-lam) n (a0, 2 * crit - a0)).1 := by
  induction n with
  | zero => rfl
  | succ n inductionHypothesis =>
    have sum := PreparedStability.relaxIter_sum (-lam) a0 (2 * crit - a0) n
    rw [crackOrbit, inductionHypothesis, PreparedStability.relaxIter_succ,
      PreparedStability.relaxStep_fst, crackStep]
    grind

theorem orbit_eq {lam crit a0 : Rat} (n : Nat) :
    crackOrbit lam crit a0 n
      = crit + (1 + lam) ^ n * (a0 - crit) := by
  rw [crackOrbit_eq_relaxIter, PreparedStability.relaxIter_fst, geomPow_eq_pow]
  grind

theorem orbit_deviation {lam crit a0 : Rat} (n : Nat) :
    crackOrbit lam crit a0 n - crit = (1 + lam) ^ n * (a0 - crit) := by
  rw [orbit_eq]
  grind

theorem orbit_ne_crit {lam crit a0 : Rat} (hlam : 0 < lam)
    (h0 : a0 ≠ crit) (n : Nat) :
    crackOrbit lam crit a0 n ≠ crit := by
  rw [orbit_eq]
  have hpow : (0 : Rat) < (1 + lam) ^ n :=
    pow_pos (by grind) n
  intro h
  have h2 : (1 + lam) ^ n * (a0 - crit) = 0 := by grind
  exact mul_ne_zero_rat (ne_zero_of_pos hpow)
    (by grind : a0 - crit ≠ 0) h2

theorem orbit_super {lam crit a0 : Rat} (hlam : 0 < lam)
    (h0 : crit < a0) (n : Nat) :
    crit < crackOrbit lam crit a0 n
      ∧ crackOrbit lam crit a0 n
        < crackOrbit lam crit a0 (n + 1) := by
  have hpow : (0 : Rat) < (1 + lam) ^ n :=
    pow_pos (by grind) n
  have hdev : (0 : Rat) < (1 + lam) ^ n * (a0 - crit) :=
    Rat.mul_pos hpow (by grind)
  refine ⟨by rw [orbit_eq]; grind, ?_⟩
  simp only [crackOrbit, crackStep]
  have h1 : crit < crackOrbit lam crit a0 n := by
    rw [orbit_eq]; grind
  have h2 : (0 : Rat)
      < lam * (crackOrbit lam crit a0 n - crit) :=
    Rat.mul_pos hlam (by grind)
  grind

theorem orbit_sub {lam crit a0 : Rat} (hlam : 0 < lam)
    (h0 : a0 < crit) (n : Nat) :
    crackOrbit lam crit a0 n < crit
      ∧ crackOrbit lam crit a0 (n + 1)
        < crackOrbit lam crit a0 n := by
  have hpow : (0 : Rat) < (1 + lam) ^ n :=
    pow_pos (by grind) n
  have hdev : (1 + lam) ^ n * (a0 - crit) < 0 :=
    mul_neg_pos_neg hpow (by grind)
  refine ⟨by rw [orbit_eq]; grind, ?_⟩
  simp only [crackOrbit, crackStep]
  have h1 : crackOrbit lam crit a0 n < crit := by
    rw [orbit_eq]; grind
  have h2 : lam * (crackOrbit lam crit a0 n - crit) < 0 :=
    mul_neg_pos_neg hlam (by grind)
  grind

theorem orbit_at_crit {lam crit : Rat} :
    ∀ n : Nat, crackOrbit lam crit crit n = crit
  | 0 => by grind [crackOrbit]
  | n + 1 => by
    have h := orbit_at_crit (lam := lam) (crit := crit) n
    simp only [crackOrbit, crackStep]
    rw [h]; grind

theorem orbit_super_monotone {lam crit a0 : Rat}
    (hlam : 0 < lam) (h0 : crit < a0) :
    Monotone (crackOrbit lam crit a0) :=
  monotone_nat_of_le_succ fun m => (orbit_super hlam h0 m).2.le

theorem orbit_sub_antitone {lam crit a0 : Rat}
    (hlam : 0 < lam) (h0 : a0 < crit) :
    Antitone (crackOrbit lam crit a0) :=
  antitone_nat_of_succ_le fun m => (orbit_sub hlam h0 m).2.le

/-- With positive crack gain and an initially admissible width, the entire history through
step `n` stays in the specimen exactly when its closed-form endpoint lies in the specimen. -/
theorem admissible_crack_history :
    ∀ {lam crit a0 H : Rat}, 0 < lam → 0 < a0 → a0 ≤ H → ∀ n : Nat,
      (∀ k ≤ n, 0 < crackOrbit lam crit a0 k ∧ crackOrbit lam crit a0 k ≤ H) ↔
        0 < crit + (1 + lam) ^ n * (a0 - crit) ∧
          crit + (1 + lam) ^ n * (a0 - crit) ≤ H := by
  intro lam crit a0 H hlam ha0 haH n
  rw [← orbit_eq (lam := lam) (crit := crit) (a0 := a0) n]
  refine ⟨fun h => h n le_rfl, ?_⟩
  intro endpoint k hk
  rcases lt_trichotomy a0 crit with subcritical | critical | supercritical
  · have decreases := orbit_sub_antitone hlam subcritical
    exact ⟨endpoint.1.trans_le (decreases hk),
      (decreases (Nat.zero_le k)).trans haH⟩
  · rw [critical, orbit_at_crit]
    exact ⟨critical ▸ ha0, critical ▸ haH⟩
  · have increases := orbit_super_monotone hlam supercritical
    exact ⟨ha0.trans_le (increases (Nat.zero_le k)),
      (increases hk).trans endpoint.2⟩

theorem orbit_energy {s E g lam a0 : Rat} (hs : 0 < s)
    (hE : 0 < E) (n : Nat) :
    energy s E g (crackOrbit lam (critWidth s E g) a0 n)
      = barrier s E g - drive s E
        * ((1 + lam) ^ n) ^ 2 * (a0 - critWidth s E g) ^ 2 := by
  rw [energy_eq_barrier_sub hs hE]
  have h := orbit_deviation (lam := lam)
    (crit := critWidth s E g) (a0 := a0) n
  grind

theorem geom_mul {r : Rat} (n : Nat) : (r - 1) * geom r n = r ^ n - 1 :=
  mul_geom_sum r n

theorem accum_orbit_eq {lam crit a0 : Rat} :
    ∀ n : Nat, accumOrbit lam crit a0 n
      = n * crit + (a0 - crit) * geom (1 + lam) n
  | 0 => by simp [accumOrbit, geom]
  | n + 1 => by
    have h := accum_orbit_eq (lam := lam) (crit := crit)
      (a0 := a0) n
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
      simp
    simp only [accumOrbit, geom, Finset.sum_range_succ] at h ⊢
    rw [h, hcast, orbit_eq]
    grind

theorem accum_ramp_eq {a0 d : Rat} :
    ∀ n : Nat, accumRamp a0 d n = n * a0 + d * tri n
  | 0 => by grind [accumRamp, tri]
  | n + 1 => by
    have h := accum_ramp_eq (a0 := a0) (d := d) n
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
      simp
    simp only [accumRamp, tri, rampWidth]
    rw [h, hcast]
    grind

theorem tri_two :
    ∀ n : Nat, 2 * tri n = (n : Rat) * ((n : Rat) - 1)
  | 0 => by grind [tri]
  | n + 1 => by
    have h := tri_two n
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
      simp
    simp only [tri]
    rw [hcast]
    grind

theorem nat_cast_le {n m : Nat} (h : n ≤ m) :
    (n : Rat) ≤ m := by
  obtain ⟨k, hk⟩ := Nat.le.dest h
  have hcast : ((n + k : Nat) : Rat) = (n : Rat) + k := by
    simp
  rw [← hk, hcast]
  have hk2 := nat_cast_nonneg k
  grind

theorem ramp_cross {crit a0 d : Rat} (hd : 0 < d) :
    ∃ n : Nat, crit < rampWidth a0 d n
      ∧ ∀ m : Nat, n ≤ m → crit < rampWidth a0 d m := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((crit - a0) / d)
  refine ⟨n, ?_, ?_⟩
  · unfold rampWidth
    have h : crit - a0 < n * d := by
      have h2 := (Rat.div_lt_iff hd).mp hn
      grind
    grind
  · intro m hm
    unfold rampWidth
    have h : crit - a0 < n * d := by
      have h2 := (Rat.div_lt_iff hd).mp hn
      grind
    have h3 : (n : Rat) * d ≤ (m : Rat) * d :=
      Rat.mul_le_mul_of_nonneg_right (nat_cast_le hm)
        (by grind)
    grind

theorem pow_ge_one {lam : Rat} (hlam : 0 ≤ lam) :
    ∀ n : Nat, 1 ≤ (1 + lam) ^ n
  | 0 => by grind
  | n + 1 => by
    have h := pow_ge_one hlam n
    rw [pow_succ_rat]
    have h2 : (1 : Rat) * (1 + lam)
        ≤ (1 + lam) ^ n * (1 + lam) :=
      Rat.mul_le_mul_of_nonneg_right h (by grind)
    grind

theorem bernoulli {lam : Rat} (hlam : 0 ≤ lam) :
    ∀ n : Nat, 1 + n * lam ≤ (1 + lam) ^ n
  | 0 => by grind
  | n + 1 => by
    have h := bernoulli hlam n
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
      simp
    rw [pow_succ_rat, hcast]
    have h2 : (1 + (n : Rat) * lam) * (1 + lam)
        ≤ (1 + lam) ^ n * (1 + lam) :=
      Rat.mul_le_mul_of_nonneg_right h (by grind)
    have h3 : (0 : Rat) ≤ (n : Rat) * lam * lam := by
      have h4 := Rat.mul_nonneg (nat_cast_nonneg n) hlam
      exact Rat.mul_nonneg h4 hlam
    grind

/-! ## Main declarations -/

theorem width_ramp_evolution :
    ∀ {s E g a0 d : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hd : 0 < d),
    (∀ n : Nat, rampWidth a0 d n = a0 + n * d) ∧
    (∃ n : Nat, critWidth s E g < rampWidth a0 d n
        ∧ ∀ m : Nat, n ≤ m
          → critWidth s E g < rampWidth a0 d m
            ∧ slope s E g (rampWidth a0 d m) < 0
            ∧ margin s E g (rampWidth a0 d m) < 0) ∧
    (∀ n : Nat, rampWidth a0 d n < critWidth s E g
        → 0 < slope s E g (rampWidth a0 d n)) ∧
    (∀ n : Nat, rampWidth a0 d n
        < rampWidth a0 d (n + 1)) := by
  intro s E g a0 d hs hE hd
  obtain ⟨n, hn1, hn2⟩ := ramp_cross (crit := critWidth s E g)
    (a0 := a0) hd
  refine ⟨fun n => rfl, ⟨n, hn1, fun m hm => ?_⟩,
    fun n h => (slope_pos_iff hs hE).mpr h, fun n => ?_⟩
  · have h := hn2 m hm
    exact ⟨h, (slope_neg_iff hs hE).mpr h,
      margin_neg_iff.mpr h⟩
  · unfold rampWidth
    have hcast : (((n + 1 : Nat)) : Rat) = (n : Rat) + 1 := by
      simp
    rw [hcast]; grind

theorem crack_orbit_evolution :
    ∀ {s E g lam a0 : Rat} (_hs : 0 < s) (_hE : 0 < E)
    (_hlam : 0 < lam),
    (∀ n : Nat, crackOrbit lam (critWidth s E g) a0 n
        - critWidth s E g
        = (1 + lam) ^ n * (a0 - critWidth s E g)) ∧
    (∀ n : Nat, crackOrbit lam (critWidth s E g) a0 n
        = critWidth s E g
          + (1 + lam) ^ n * (a0 - critWidth s E g)) ∧
    (a0 ≠ critWidth s E g → ∀ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n
          ≠ critWidth s E g) ∧
    (critWidth s E g < a0 → ∀ n : Nat,
        critWidth s E g
          < crackOrbit lam (critWidth s E g) a0 n
        ∧ crackOrbit lam (critWidth s E g) a0 n
          < crackOrbit lam (critWidth s E g) a0 (n + 1)) ∧
    (a0 < critWidth s E g → ∀ n : Nat,
        crackOrbit lam (critWidth s E g) a0 n
          < critWidth s E g
        ∧ crackOrbit lam (critWidth s E g) a0 (n + 1)
          < crackOrbit lam (critWidth s E g) a0 n) ∧
    (∀ n : Nat, energy s E g
        (crackOrbit lam (critWidth s E g) a0 n)
        = barrier s E g - drive s E
          * ((1 + lam) ^ n) ^ 2
          * (a0 - critWidth s E g) ^ 2) ∧
    (∀ n : Nat, crackOrbit lam (critWidth s E g)
        (critWidth s E g) n = critWidth s E g) := by
  intro s E g lam a0 hs hE hlam
  exact ⟨fun n => orbit_deviation n, fun n => orbit_eq n,
    fun h n => orbit_ne_crit hlam h n,
    fun h n => orbit_super hlam h n,
    fun h n => orbit_sub hlam h n,
    fun n => orbit_energy hs hE n,
    fun n => orbit_at_crit n⟩

theorem accumulation_exact :
    ∀ {lam crit a0 a d r : Rat} (_hlam : 0 ≤ lam),
    (∀ n : Nat, (r - 1) * geom r n = r ^ n - 1) ∧
    (∀ n : Nat, accumOrbit lam crit a0 n
        = n * crit + (a0 - crit) * geom (1 + lam) n) ∧
    (∀ n : Nat, accumRamp a d n = n * a + d * tri n) ∧
    (∀ n : Nat, 2 * tri n = (n : Rat) * ((n : Rat) - 1)) ∧
    (∀ n : Nat, 1 + n * lam ≤ (1 + lam) ^ n) ∧
    (∀ n : Nat, 1 ≤ (1 + lam) ^ n) := by
  intro lam crit a0 a d r hlam
  exact ⟨fun n => geom_mul n, fun n => accum_orbit_eq n,
    fun n => accum_ramp_eq n, fun n => tri_two n,
    fun n => bernoulli hlam n, fun n => pow_ge_one hlam n⟩

end

end GriffithFlawInterface

end LeanPool
