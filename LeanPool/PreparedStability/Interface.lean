/-
Copyright (c) 2026 Joe Bolle. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joe Bolle, Kai
-/

module

public import LeanPool.PreparedStability.Chain

/-!
# C19 prepared-background stability — interfaces and ramps

Candidate only. Claims only what is proved below.
Standalone stability slice: Lean core only, no Mathlib.

Two interface profiles are compared on the finite chain
of `Chain`:

* a two-block step: `n` sites at density `a`, then `m`
  sites at density `b`, paying exactly one bond
  `(kappa/2) * (b-a)^2` when both blocks are nonempty;
* a linear ramp over `k` bonds from `a` to `b`, paying
  exactly `(kappa/2) * (b-a)^2 / k` in coupling: the
  bond cost is spread over `k` equal small jumps.

Proved: exact step and ramp coupling and step energy,
ramp coupling nonincreasing in the width `k`, with the
exact saving `bond * (k-1) / k`, ramp sites lying
between the endpoint densities, and smoothing criteria:
a ramp beats the single-bond step whenever its
local-energy excess over the step is at most the
coupling saving, with exact width-threshold forms of
that condition, both for a fixed total local excess and
for a per-site local excess.  Wider is not
unconditionally better: coupling saving saturates at
the single bond cost, while per-site local excess grows
with width, and the threshold theorems state that
tradeoff exactly.

Not proved: that the local excess of any particular
ramp in the C19 potential satisfies those bounds (that
depends on where `a` and `b` sit relative to the
concave band), an optimal width for the full model,
or dynamical interface motion.  Those remain open.
-/

namespace LeanPool.PreparedStability

public section

/-! ## Single bond -/

/-- Cost of one adjacent bond between densities `a`, `b`. -/
@[expose] def stabBond (kappa a b : Rat) : Rat :=
  kappa / 2 * ((b - a) * (b - a))

theorem stabBond_nonneg {kappa a b : Rat} (hk : 0 ≤ kappa) :
    0 ≤ stabBond kappa a b :=
  stabBondTerm_nonneg hk

theorem stabBond_self (kappa a : Rat) : stabBond kappa a a = 0 := by
  unfold stabBond; grind

theorem stabBond_symm (kappa a b : Rat) :
    stabBond kappa a b = stabBond kappa b a := by
  unfold stabBond; grind

/-- Bond cost in terms of the jump `t = b - a`. -/
theorem stabBond_jump (kappa a t : Rat) :
    stabBond kappa a (a + t) = kappa / 2 * (t * t) := by
  unfold stabBond; grind

/-- Doubling the jump quadruples the bond cost. -/
theorem stabBond_double_jump (kappa a t : Rat) :
    stabBond kappa a (a + 2 * t) = 4 * stabBond kappa a (a + t) := by
  rw [stabBond_jump, stabBond_jump]; grind

theorem stabBond_eq_zero_iff {kappa a b : Rat} (hk : 0 < kappa) :
    stabBond kappa a b = 0 ↔ a = b := by
  unfold stabBond
  constructor
  · intro h
    have hsq : (b - a) * (b - a) = 0 := by
      by_cases hs : (b - a) * (b - a) = 0
      · exact hs
      · have hpos : 0 < kappa / 2 * ((b - a) * (b - a)) :=
          Rat.mul_pos (by grind)
            (by have := sq_nonneg' (b - a); grind)
        grind
    grind
  · intro h; rw [← h]; grind

theorem stabBond_pos_of_ne {kappa a b : Rat} (hk : 0 < kappa)
    (h : a ≠ b) : 0 < stabBond kappa a b := by
  have hnn := stabBond_nonneg (show 0 ≤ kappa by grind) (a := a) (b := b)
  by_cases hz : stabBond kappa a b = 0
  · exact absurd ((stabBond_eq_zero_iff hk).mp hz) h
  · grind

theorem stabBond_mono_kappa {k1 k2 a b : Rat} (h : k1 ≤ k2) :
    stabBond k1 a b ≤ stabBond k2 a b := by
  unfold stabBond
  have hsq := sq_nonneg' (b - a)
  have hle := Rat.mul_le_mul_of_nonneg_right
    (show k1 / 2 ≤ k2 / 2 by grind) hsq
  grind

/-- A jump bounded in square by `J^2` costs at most the
bond of a jump of size `J`. -/
theorem stabBond_le_of_sq_le {kappa a b J : Rat} (hk : 0 ≤ kappa)
    (h : (b - a) * (b - a) ≤ J * J) :
    stabBond kappa a b ≤ kappa / 2 * (J * J) := by
  unfold stabBond
  exact Rat.mul_le_mul_of_nonneg_left h (by grind)

/-! ## Two-block step profile -/

/-- `n` sites at `a`, then `m` sites at `b`. -/
@[expose] def stabStepProfile (a b : Rat) (n m : Nat) : List Rat :=
  List.replicate n a ++ List.replicate m b

theorem stabStepProfile_length (a b : Rat) (n m : Nat) :
    (stabStepProfile a b n m).length = n + m := by
  simp [stabStepProfile]

theorem stabStepProfile_local (S0 a b : Rat) (n m : Nat) :
    stabLocal S0 (stabStepProfile a b n m)
      = (n : Rat) * compF S0 a + (m : Rat) * compF S0 b := by
  unfold stabStepProfile
  rw [stabLocal_append, stabLocal_replicate, stabLocal_replicate]

/-- Coupling of a constant block followed by a nonempty
tail: exactly one bond into the tail head, however long
the block is. -/
theorem stabCoupling_replicate_append_cons (kappa a b : Rat)
    (n : Nat) (ys : List Rat) :
    stabCoupling kappa (a :: List.replicate n a ++ b :: ys)
      = stabBond kappa a b + stabCoupling kappa (b :: ys) := by
  induction n with
  | zero =>
      show stabCoupling kappa (a :: b :: ys) = _
      rw [stabCoupling_cons_cons]
      unfold stabBond; grind
  | succ n ih =>
      rw [List.replicate_succ]
      show stabCoupling kappa (a :: a :: (List.replicate n a ++ b :: ys))
        = _
      rw [stabCoupling_cons_cons]
      have e : a :: (List.replicate n a ++ b :: ys)
          = a :: List.replicate n a ++ b :: ys := rfl
      rw [e, ih]
      grind

/-- Step coupling: one bond if both blocks are nonempty,
zero if either block is empty. -/
theorem stabStepProfile_coupling (kappa a b : Rat) (n m : Nat) :
    stabCoupling kappa (stabStepProfile a b n m)
      = if n = 0 ∨ m = 0 then 0 else stabBond kappa a b := by
  unfold stabStepProfile
  cases n with
  | zero =>
      simp only [List.replicate_zero, List.nil_append]
      rw [stabCoupling_replicate]
      simp
  | succ n =>
      cases m with
      | zero =>
          simp only [List.replicate_zero, List.append_nil]
          rw [stabCoupling_replicate]
          simp
      | succ m =>
          rw [List.replicate_succ, List.replicate_succ]
          show stabCoupling kappa
              (a :: List.replicate n a ++ b :: List.replicate m b) = _
          rw [stabCoupling_replicate_append_cons,
            ← List.replicate_succ, stabCoupling_replicate]
          simp
          grind

/-- Exact two-block step energy, both blocks nonempty. -/
theorem stabStepProfile_energy {S0 kappa a b : Rat} {n m : Nat}
    (hn : n ≠ 0) (hm : m ≠ 0) :
    stabChainEnergy S0 kappa (stabStepProfile a b n m)
      = (n : Rat) * compF S0 a + (m : Rat) * compF S0 b
        + stabBond kappa a b := by
  unfold stabChainEnergy
  rw [stabStepProfile_local, stabStepProfile_coupling]
  simp [hn, hm]

theorem stabStepProfile_energy_left_empty (S0 kappa a b : Rat)
    (m : Nat) :
    stabChainEnergy S0 kappa (stabStepProfile a b 0 m)
      = (m : Rat) * compF S0 b := by
  unfold stabChainEnergy
  rw [stabStepProfile_local, stabStepProfile_coupling]
  simp
  grind

theorem stabStepProfile_energy_right_empty (S0 kappa a b : Rat)
    (n : Nat) :
    stabChainEnergy S0 kappa (stabStepProfile a b n 0)
      = (n : Rat) * compF S0 a := by
  unfold stabChainEnergy
  rw [stabStepProfile_local, stabStepProfile_coupling]
  simp
  grind

/-- Step excess over the uniform-`a` profile of the same
length: the `b` block's local difference plus the bond. -/
theorem stabStepProfile_excess_uniform_left {S0 kappa a b : Rat}
    {n m : Nat} (hn : n ≠ 0) (hm : m ≠ 0) :
    stabChainEnergy S0 kappa (stabStepProfile a b n m)
      - stabChainEnergy S0 kappa (List.replicate (n + m) a)
    = (m : Rat) * (compF S0 b - compF S0 a) + stabBond kappa a b := by
  rw [stabStepProfile_energy hn hm, stabChainEnergy_replicate]
  have hc : ((n + m : Nat) : Rat) = (n : Rat) + (m : Rat) := by grind
  rw [hc]
  generalize compF S0 a = A
  generalize compF S0 b = B
  generalize stabBond kappa a b = K
  generalize (n : Rat) = N
  generalize (m : Rat) = M
  grind

theorem stabStepProfile_excess_uniform_right {S0 kappa a b : Rat}
    {n m : Nat} (hn : n ≠ 0) (hm : m ≠ 0) :
    stabChainEnergy S0 kappa (stabStepProfile a b n m)
      - stabChainEnergy S0 kappa (List.replicate (n + m) b)
    = (n : Rat) * (compF S0 a - compF S0 b) + stabBond kappa a b := by
  rw [stabStepProfile_energy hn hm, stabChainEnergy_replicate]
  have hc : ((n + m : Nat) : Rat) = (n : Rat) + (m : Rat) := by grind
  rw [hc]
  generalize compF S0 a = A
  generalize compF S0 b = B
  generalize stabBond kappa a b = K
  generalize (n : Rat) = N
  generalize (m : Rat) = M
  grind

/-- A step between equal densities is energetically the
constant profile. -/
theorem stabStepProfile_self_energy (S0 kappa a : Rat) (n m : Nat) :
    stabChainEnergy S0 kappa (stabStepProfile a a n m)
      = ((n + m : Nat) : Rat) * compF S0 a := by
  have hc : ((n + m : Nat) : Rat) = (n : Rat) + (m : Rat) := by grind
  rw [hc]
  unfold stabChainEnergy
  rw [stabStepProfile_local, stabStepProfile_coupling]
  by_cases h : n = 0 ∨ m = 0
  · simp [h] <;> grind
  · simp [h, stabBond_self] <;> grind

/-! ## Linear ramp profile -/

/-- Ramp with step `h` over `k` bonds: `k + 1` sites
`a, a+h, ..., a+k*h`. -/
@[expose] def stabRampFrom (a h : Rat) : Nat → List Rat
  | 0 => [a]
  | k + 1 => a :: stabRampFrom (a + h) h k

/-- Linear ramp from `a` to `b` over `k` bonds.  For
`k = 0` this is the single site `[a]`; the endpoint
claims below assume `k >= 1`. -/
@[expose] def stabRamp (a b : Rat) (k : Nat) : List Rat :=
  stabRampFrom a ((b - a) / k) k

theorem stabRampFrom_length (a h : Rat) (k : Nat) :
    (stabRampFrom a h k).length = k + 1 := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
      show (a :: stabRampFrom (a + h) h k).length = k + 1 + 1
      simp only [List.length_cons, ih]

theorem stabRamp_length (a b : Rat) (k : Nat) :
    (stabRamp a b k).length = k + 1 :=
  stabRampFrom_length a ((b - a) / k) k

theorem stabRampFrom_head (a h : Rat) (k : Nat) :
    (stabRampFrom a h k).head? = some a := by
  cases k with
  | zero => rfl
  | succ k => rfl

theorem stabRampFrom_last (a h : Rat) (k : Nat) :
    (stabRampFrom a h k).getLast? = some (a + (k : Rat) * h) := by
  induction k generalizing a with
  | zero => simp [stabRampFrom] <;> grind
  | succ k ih =>
      cases k with
      | zero =>
          show ([a, a + h] : List Rat).getLast? = _
          simp <;> grind
      | succ k =>
          show (a :: (a + h) :: stabRampFrom (a + h + h) h k).getLast?
            = _
          rw [List.getLast?_cons_cons]
          have e : (a + h) :: stabRampFrom (a + h + h) h k
              = stabRampFrom (a + h) h (k + 1) := rfl
          rw [e, ih]
          congr 1
          have hc : ((k + 1 + 1 : Nat) : Rat)
              = (k : Rat) + 1 + 1 := by grind
          have hc2 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
          rw [hc, hc2]; grind

/-- The ramp really ends at `b` when `k >= 1`. -/
theorem stabRamp_last {a b : Rat} {k : Nat} (hk : k ≠ 0) :
    (stabRamp a b k).getLast? = some b := by
  unfold stabRamp
  rw [stabRampFrom_last]
  congr 1
  have hk' : (k : Rat) ≠ 0 := by
    intro hzero
    apply hk
    by_cases hk0 : k = 0
    · exact hk0
    · have h1 : 1 ≤ k := by omega
      have h2 : (1 : Rat) ≤ k := by exact_mod_cast h1
      grind
  grind

theorem stabRampFrom_mem {a h x : Rat} {k : Nat}
    (hx : x ∈ stabRampFrom a h k) :
    ∃ i : Nat, i ≤ k ∧ x = a + (i : Rat) * h := by
  induction k generalizing a with
  | zero =>
      simp only [stabRampFrom, List.mem_singleton] at hx
      exact ⟨0, by omega, by rw [hx]; simp <;> grind⟩
  | succ k ih =>
      have hx' : x ∈ a :: stabRampFrom (a + h) h k := hx
      rw [List.mem_cons] at hx'
      rcases hx' with rfl | hx
      · exact ⟨0, by omega, by simp <;> grind⟩
      · obtain ⟨i, hi, rfl⟩ := ih hx
        refine ⟨i + 1, by omega, ?_⟩
        have hc : ((i + 1 : Nat) : Rat) = (i : Rat) + 1 := by grind
        rw [hc]; grind

/-- Ramp sites lie between the endpoints when the step
is nonnegative. -/
theorem stabRampFrom_mem_between {a h x : Rat} {k : Nat}
    (hh : 0 ≤ h) (hx : x ∈ stabRampFrom a h k) :
    a ≤ x ∧ x ≤ a + (k : Rat) * h := by
  obtain ⟨i, hi, rfl⟩ := stabRampFrom_mem hx
  have hi' : (i : Rat) ≤ k := by exact_mod_cast hi
  have hi0 : (0 : Rat) ≤ i := by
    have h0 : ((0 : Nat) : Rat) ≤ i := by exact_mod_cast Nat.zero_le i
    simpa using h0
  constructor
  · have := Rat.mul_nonneg hi0 hh
    grind
  · have := Rat.mul_le_mul_of_nonneg_right hi' hh
    grind

theorem stabRamp_mem_between {a b x : Rat} {k : Nat}
    (hab : a ≤ b) (hk : k ≠ 0) (hx : x ∈ stabRamp a b k) :
    a ≤ x ∧ x ≤ b := by
  unfold stabRamp at hx
  have hkpos : (0 : Rat) < k := by
    have h1 : 1 ≤ k := by omega
    have h2 : (1 : Rat) ≤ k := by exact_mod_cast h1
    grind
  have hh : 0 ≤ (b - a) / k :=
    ratDiv_nonneg (by grind) hkpos
  have hbetween := stabRampFrom_mem_between hh hx
  refine ⟨hbetween.1, ?_⟩
  have e : a + (k : Rat) * ((b - a) / k) = b := by grind
  rw [e] at hbetween
  exact hbetween.2

/-- Ramp coupling with step `h`: `k` equal bonds. -/
theorem stabRampFrom_coupling (kappa a h : Rat) (k : Nat) :
    stabCoupling kappa (stabRampFrom a h k)
      = (k : Rat) * (kappa / 2 * (h * h)) := by
  induction k generalizing a with
  | zero => simp [stabRampFrom, stabCoupling] <;> grind
  | succ k ih =>
      cases k with
      | zero =>
          have e : stabRampFrom a h 1 = [a, a + h] := rfl
          rw [e, stabCoupling_pair]
          simp <;> grind
      | succ k =>
          have e0 : stabRampFrom a h (k + 1 + 1)
              = a :: (a + h) :: stabRampFrom (a + h + h) h k := rfl
          rw [e0, stabCoupling_cons_cons]
          have e : (a + h) :: stabRampFrom (a + h + h) h k
              = stabRampFrom (a + h) h (k + 1) := rfl
          rw [e, ih]
          have hc : ((k + 1 + 1 : Nat) : Rat)
              = (k : Rat) + 1 + 1 := by grind
          have hc2 : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
          rw [hc, hc2]
          have eb : kappa / 2 * ((a + h - a) * (a + h - a))
              = kappa / 2 * (h * h) := by grind
          rw [eb]
          generalize kappa / 2 * (h * h) = B
          generalize (k : Rat) = K
          grind

/-- Exact ramp coupling: the single-bond cost divided
by the width. -/
theorem stabRamp_coupling {kappa a b : Rat} {k : Nat} (hk : k ≠ 0) :
    stabCoupling kappa (stabRamp a b k)
      = stabBond kappa a b / k := by
  unfold stabRamp stabBond
  rw [stabRampFrom_coupling]
  have hk' : (k : Rat) ≠ 0 := by
    intro hzero
    apply hk
    by_cases hk0 : k = 0
    · exact hk0
    · have h1 : 1 ≤ k := by omega
      have h2 : (1 : Rat) ≤ k := by exact_mod_cast h1
      grind
  generalize (b - a) = J
  generalize (k : Rat) = K at hk' ⊢
  have e1 : (J / K) * (J / K) = (J * J) / (K * K) := by grind
  rw [e1]
  grind

theorem stabRamp_one (a b : Rat) : stabRamp a b 1 = [a, b] := by
  show [a, a + (b - a) / ((1 : Nat) : Rat)] = [a, b]
  have e : a + (b - a) / ((1 : Nat) : Rat) = b := by grind
  rw [e]

theorem stabRamp_coupling_one (kappa a b : Rat) :
    stabCoupling kappa (stabRamp a b 1) = stabBond kappa a b := by
  rw [stabRamp_one, stabCoupling_pair]
  unfold stabBond; grind

theorem stabRamp_coupling_two (kappa a b : Rat) :
    stabCoupling kappa (stabRamp a b 2) = stabBond kappa a b / 2 := by
  rw [stabRamp_coupling (by omega)]
  congr 1

/-- Wider ramp, less coupling: coupling is nonincreasing
in the width, for `kappa >= 0`. -/
theorem stabRamp_coupling_succ_le {kappa a b : Rat} {k : Nat}
    (hk : 0 ≤ kappa) (hk1 : 1 ≤ k) :
    stabCoupling kappa (stabRamp a b (k + 1))
      ≤ stabCoupling kappa (stabRamp a b k) := by
  rw [stabRamp_coupling (by omega), stabRamp_coupling (by omega)]
  have hbond := stabBond_nonneg hk (a := a) (b := b)
  have hkpos : (0 : Rat) < k := by
    have h2 : (1 : Rat) ≤ k := by exact_mod_cast hk1
    have h3 : (0 : Rat) < 1 := by grind
    grind
  have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
  rw [hc]
  exact ratDiv_succ_le hbond hkpos

/-- Any ramp of width at least one costs no more coupling
than the single bond. -/
theorem stabRamp_coupling_le_bond {kappa a b : Rat} {k : Nat}
    (hk : 0 ≤ kappa) (hk1 : 1 ≤ k) :
    stabCoupling kappa (stabRamp a b k) ≤ stabBond kappa a b := by
  rw [stabRamp_coupling (by omega)]
  have hbond := stabBond_nonneg hk (a := a) (b := b)
  have hkpos : (0 : Rat) < k := by
    have h2 : (1 : Rat) ≤ k := by exact_mod_cast hk1
    have h3 : (0 : Rat) < 1 := by grind
    grind
  apply ratLe_of_mul_le_mul_left hkpos
  have hk' : (k : Rat) ≠ 0 := by
    intro hz; rw [hz] at hkpos; exact absurd hkpos (by decide)
  have e : (k : Rat) * (stabBond kappa a b / k)
      = stabBond kappa a b := by
    generalize stabBond kappa a b = B
    generalize (k : Rat) = K at hk' ⊢
    rw [show B / K = B * K⁻¹ by grind]
    have hcancel := Rat.mul_inv_cancel K hk'
    have e2 : K * (B * K⁻¹) = B * (K * K⁻¹) := by
      rw [← Rat.mul_assoc, Rat.mul_comm K B, Rat.mul_assoc]
    rw [e2, hcancel]
    exact Rat.mul_one B
  rw [e]
  have hle := Rat.mul_le_mul_of_nonneg_right
    (show (1 : Rat) ≤ k by exact_mod_cast hk1) hbond
  generalize stabBond kappa a b = B at hbond hle ⊢
  generalize (k : Rat) = K at hle ⊢
  have e3 : (1 : Rat) * B = B := by grind
  rw [e3] at hle
  exact hle

theorem stabRamp_coupling_nonneg {kappa a b : Rat} (hk : 0 ≤ kappa)
    (k : Nat) :
    0 ≤ stabCoupling kappa (stabRamp a b k) :=
  stabCoupling_nonneg hk _

/-- Exact coupling saving of width `k` over the single
bond: `bond * (k-1) / k`, saturating at the bond cost. -/
theorem stabRamp_saving {kappa a b : Rat} {k : Nat} (hk : k ≠ 0) :
    stabBond kappa a b - stabCoupling kappa (stabRamp a b k)
      = stabBond kappa a b * ((k : Rat) - 1) / k := by
  rw [stabRamp_coupling hk]
  have hk' : (k : Rat) ≠ 0 := by
    intro hzero
    apply hk
    by_cases hk0 : k = 0
    · exact hk0
    · have h1 : 1 ≤ k := by omega
      have h2 : (1 : Rat) ≤ k := by exact_mod_cast h1
      grind
  generalize stabBond kappa a b = B
  generalize (k : Rat) = K at hk' ⊢
  grind

/-- For width at least two, at least half the bond cost
is saved. -/
theorem stabRamp_saving_ge_half {kappa a b : Rat} {k : Nat}
    (hk : 0 ≤ kappa) (hk2 : 2 ≤ k) :
    stabBond kappa a b / 2
      ≤ stabBond kappa a b - stabCoupling kappa (stabRamp a b k) := by
  rw [stabRamp_saving (by omega)]
  have hbond := stabBond_nonneg hk (a := a) (b := b)
  have hkpos : (0 : Rat) < k := by
    have h2 : (2 : Rat) ≤ k := by exact_mod_cast hk2
    grind
  apply ratLe_of_mul_le_mul_left hkpos
  have e : (k : Rat) * (stabBond kappa a b * ((k : Rat) - 1) / k)
      = stabBond kappa a b * ((k : Rat) - 1) := by grind
  rw [e]
  have h2 : (2 : Rat) ≤ (k : Rat) := by exact_mod_cast hk2
  generalize stabBond kappa a b = B at hbond ⊢
  generalize (k : Rat) = K at hkpos h2 ⊢
  have hle := Rat.mul_le_mul_of_nonneg_right
    (show (1 : Rat) ≤ K / 2 by grind) hbond
  have e2 : K * (B / 2) = K * B / 2 := by grind
  have e3 : (K / 2) * B = K * B / 2 := by grind
  have e4 : B * (K - 1) = K * B - B := by grind
  rw [e2, e4]
  rw [e3] at hle
  generalize K * B = P at hle ⊢
  have e5 : (1 : Rat) * B = B := by grind
  rw [e5] at hle
  grind

/-- Energy-budget width bound: if ramp coupling fits a
budget `E`, the width must satisfy `bond <= k * E`. -/
theorem stabRamp_width_of_coupling_le {kappa a b E : Rat} {k : Nat}
    (hk : k ≠ 0)
    (h : stabCoupling kappa (stabRamp a b k) ≤ E) :
    stabBond kappa a b ≤ (k : Rat) * E := by
  rw [stabRamp_coupling hk] at h
  have hkpos : (0 : Rat) < k := by
    have h1 : 1 ≤ k := by omega
    have h2 : (1 : Rat) ≤ k := by exact_mod_cast h1
    grind
  have hle := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ (k : Rat)
    by grind)
  have e : (k : Rat) * (stabBond kappa a b / k)
      = stabBond kappa a b := by grind
  rw [e] at hle
  exact hle

/-! ## Smoothing a step: saving versus local cost -/

/-- Abstract smoothing criterion.  If the ramp's local
energy exceeds the two-site step's local energy by at
most `D`, and `D` is at most the coupling saving, the
ramp's total energy is at most the step's.  The local
excess hypothesis is stated, not derived: it is where
the C19 potential's shape enters. -/
theorem stabSmoothing_le_of_local_excess_le_saving
    {S0 kappa a b D : Rat} {k : Nat}
    (hlocal : stabLocal S0 (stabRamp a b k)
      ≤ stabLocal S0 [a, b] + D)
    (hD : D ≤ stabBond kappa a b
      - stabCoupling kappa (stabRamp a b k)) :
    stabChainEnergy S0 kappa (stabRamp a b k)
      ≤ stabChainEnergy S0 kappa [a, b] := by
  unfold stabChainEnergy
  rw [stabCoupling_pair]
  have e : kappa / 2 * ((b - a) * (b - a)) = stabBond kappa a b := rfl
  rw [e]
  grind

/-- Exact width threshold for a fixed local excess `D`:
`D` fits the saving iff `k * D <= bond * (k - 1)`. -/
theorem stabSmoothing_threshold_iff {kappa a b D : Rat} {k : Nat}
    (hk : k ≠ 0) :
    D ≤ stabBond kappa a b - stabCoupling kappa (stabRamp a b k)
      ↔ (k : Rat) * D ≤ stabBond kappa a b * ((k : Rat) - 1) := by
  rw [stabRamp_saving hk]
  have hkpos : (0 : Rat) < k := by
    have h1 : 1 ≤ k := by omega
    have h2 : (1 : Rat) ≤ k := by exact_mod_cast h1
    grind
  constructor
  · intro h
    have hle := Rat.mul_le_mul_of_nonneg_left h
      (show 0 ≤ (k : Rat) by grind)
    have e : (k : Rat)
        * (stabBond kappa a b * ((k : Rat) - 1) / k)
        = stabBond kappa a b * ((k : Rat) - 1) := by grind
    rw [e] at hle
    exact hle
  · intro h
    apply ratLe_of_mul_le_mul_left hkpos
    have e : (k : Rat)
        * (stabBond kappa a b * ((k : Rat) - 1) / k)
        = stabBond kappa a b * ((k : Rat) - 1) := by grind
    rw [e]
    exact h

/-- Sufficient width condition, fixed excess: width at
least two and `D` at most half the bond cost. -/
theorem stabSmoothing_of_width_two {S0 kappa a b D : Rat} {k : Nat}
    (hk : 0 ≤ kappa) (hk2 : 2 ≤ k)
    (hlocal : stabLocal S0 (stabRamp a b k)
      ≤ stabLocal S0 [a, b] + D)
    (hD : D ≤ stabBond kappa a b / 2) :
    stabChainEnergy S0 kappa (stabRamp a b k)
      ≤ stabChainEnergy S0 kappa [a, b] :=
  stabSmoothing_le_of_local_excess_le_saving hlocal
    (by
      have hhalf := stabRamp_saving_ge_half (a := a) (b := b) hk hk2
      grind)

/-- Per-site local excess: if the ramp's local excess is
at most `k * L` (width times a per-bond allowance `L`),
width at least two and `4 * (k * L) <= bond` suffices
for smoothing to win.  Note the direction: for fixed
`L > 0` this bounds the width above, because the
saving saturates while local excess accumulates. -/
theorem stabSmoothing_per_site {S0 kappa a b L : Rat} {k : Nat}
    (hk : 0 ≤ kappa) (hk2 : 2 ≤ k)
    (hlocal : stabLocal S0 (stabRamp a b k)
      ≤ stabLocal S0 [a, b] + (k : Rat) * L)
    (hL : 4 * ((k : Rat) * L) ≤ stabBond kappa a b) :
    stabChainEnergy S0 kappa (stabRamp a b k)
      ≤ stabChainEnergy S0 kappa [a, b] := by
  apply stabSmoothing_of_width_two hk hk2 hlocal
  have hkpos : (0 : Rat) < k := by
    have h2 : (2 : Rat) ≤ k := by exact_mod_cast hk2
    grind
  apply ratLe_of_mul_le_mul_left (show (0 : Rat) < 4 by grind)
  have hbond := stabBond_nonneg hk (a := a) (b := b)
  generalize (k : Rat) * L = P at hL ⊢
  generalize stabBond kappa a b = B at hL hbond ⊢
  have e : 4 * (B / 2) = 2 * B := by
    have hhalf : B / 2 + B / 2 = B := by grind
    grind
  rw [e]; grind

/-- Local cost bound from a per-site cap: if every ramp
site has local energy at most `C`, ramp local energy is
at most `(k+1) * C`. -/
theorem stabRamp_local_le_of_cap {S0 a b C : Rat} {k : Nat}
    (h : ∀ x ∈ stabRamp a b k, compF S0 x ≤ C) :
    stabLocal S0 (stabRamp a b k) ≤ ((k : Rat) + 1) * C := by
  have hle := stabLocal_le_of_forall_le h
  rw [stabRamp_length] at hle
  have hc : ((k + 1 : Nat) : Rat) = (k : Rat) + 1 := by grind
  rw [hc] at hle
  exact hle

/-- Smoothing from a per-site cap, combined form: cap
cost `(k+1) * C` within step local energy plus half the
bond, at width at least two, implies the ramp wins. -/
theorem stabSmoothing_of_cap {S0 kappa a b C : Rat} {k : Nat}
    (hk : 0 ≤ kappa) (hk2 : 2 ≤ k)
    (hcap : ∀ x ∈ stabRamp a b k, compF S0 x ≤ C)
    (hbudget : ((k : Rat) + 1) * C
      ≤ stabLocal S0 [a, b] + stabBond kappa a b / 2) :
    stabChainEnergy S0 kappa (stabRamp a b k)
      ≤ stabChainEnergy S0 kappa [a, b] := by
  have hlocal := stabRamp_local_le_of_cap hcap
  apply stabSmoothing_of_width_two hk hk2 (D := stabBond kappa a b / 2)
  · grind
  · exact Rat.le_refl

/-! ## Midpoint interface -/

theorem stabMidpointProfile_energy (S0 kappa a b : Rat) :
    stabChainEnergy S0 kappa [a, (a + b) / 2, b]
      = compF S0 a + compF S0 ((a + b) / 2) + compF S0 b
        + stabBond kappa a b / 2 := by
  rw [stabChainEnergy_triple]
  unfold stabBond
  grind

/-- One midpoint site halves the coupling and, when
`compFpp` at the midpoint is nonnegative, its local
energy is at most the average of the endpoint local
energies.  Total bound stated exactly. -/
theorem stabMidpointProfile_le {S0 kappa a b : Rat}
    (h : 0 ≤ compFpp ((a + b) / 2)) :
    stabChainEnergy S0 kappa [a, (a + b) / 2, b]
      ≤ compF S0 a + compF S0 b
        + (compF S0 a + compF S0 b) / 2
        + stabBond kappa a b / 2 := by
  rw [stabMidpointProfile_energy]
  have hloc := stabPairAveraging_local (S0 := S0) (a := a) (b := b) h
  generalize compF S0 a = A at hloc ⊢
  generalize compF S0 b = B at hloc ⊢
  generalize compF S0 ((a + b) / 2) = M at hloc ⊢
  generalize stabBond kappa a b = K
  grind

/-- Step energy is at least its local part, and ramp
energy likewise: coupling never subsidizes an interface
when `kappa >= 0`. -/
theorem stabStepProfile_energy_ge_local {S0 kappa a b : Rat}
    (hk : 0 ≤ kappa) (n m : Nat) :
    (n : Rat) * compF S0 a + (m : Rat) * compF S0 b
      ≤ stabChainEnergy S0 kappa (stabStepProfile a b n m) := by
  have h := stabChainEnergy_ge_local (S0 := S0) hk
    (stabStepProfile a b n m)
  rw [stabStepProfile_local] at h
  exact h

theorem stabRamp_energy_ge_local {S0 kappa a b : Rat}
    (hk : 0 ≤ kappa) (k : Nat) :
    stabLocal S0 (stabRamp a b k)
      ≤ stabChainEnergy S0 kappa (stabRamp a b k) :=
  stabChainEnergy_ge_local hk _

/-- Ramp total energy, exact coupling part separated. -/
theorem stabRamp_energy {S0 kappa a b : Rat} {k : Nat} (hk : k ≠ 0) :
    stabChainEnergy S0 kappa (stabRamp a b k)
      = stabLocal S0 (stabRamp a b k) + stabBond kappa a b / k := by
  unfold stabChainEnergy
  rw [stabRamp_coupling hk]

end

end LeanPool.PreparedStability
