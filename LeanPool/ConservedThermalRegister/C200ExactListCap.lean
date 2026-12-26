/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-! # Exact integer top-list capacity for the C200 v13 code
The existing v13 accept/list proof uses a real ceiling, not a floor. This
implements that very ceiling for fixed rational bit-rate thresholds. -/

@[expose] public section

namespace C200.Coding.Resource

/-- Integer-only binary search for the first x with N≤x^b; returns the
number of actual midpoint power comparisons as well as the integer answer. -/
def firstPower (b N : ℕ) : ℕ → ℕ → ℕ → ℕ×ℕ
  | 0, _, hi => (hi, 0)
  | fuel + 1, lo, hi => if hi ≤ lo + 1 then (hi, 0) else
    let mid := (lo + hi) / 2
    let result := if N ≤ mid ^ b then firstPower b N fuel lo mid
      else firstPower b N fuel mid hi
    (result.1, result.2 + 1)

/-- Exactly bounded count: one integer-power comparison per bisection. -/
theorem firstPower_comparisons (b N fuel lo hi : ℕ) :
    (firstPower b N fuel lo hi).2 ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => simp [firstPower]
  | succ fuel ih =>
    rw [firstPower]
    split
    · simp
    · dsimp only
      split <;> exact Nat.succ_le_succ (ih _ _)

/-- A genuine lower/upper integer bracket reaches adjacent endpoints within
its logarithmic search fuel, preserving both power inequalities throughout. -/
theorem firstPower_correct (b N fuel lo hi : ℕ)
    (hlo : lo ^ b < N) (hhi : N ≤ hi ^ b) (hlt : lo < hi) (gap : hi - lo ≤ 2 ^ fuel) :
    let a := (firstPower b N fuel lo hi).1
    lo < a ∧ a ≤ hi ∧ (a - 1) ^ b < N ∧ N ≤ a ^ b := by
  induction fuel generalizing lo hi with
  | zero =>
    dsimp [firstPower]
    simp at gap
    have E : hi - 1 = lo := by omega
    exact ⟨hlt, le_rfl, E ▸ hlo, hhi⟩
  | succ fuel ih =>
    have g : hi - lo ≤ 2 ^ fuel * 2 := by simpa only [pow_succ] using gap
    by_cases close : hi ≤ lo + 1
    · simp only [firstPower, ite_eq_left close]
      have E : hi - 1 = lo := by omega
      exact ⟨hlt, le_rfl, E ▸ hlo, hhi⟩
    · let mid := (lo + hi) / 2
      have hm : lo < mid ∧ mid < hi := by dsimp [mid]; omega
      have left : mid - lo ≤ 2 ^ fuel := by dsimp [mid]; omega
      have right : hi - mid ≤ 2 ^ fuel := by dsimp [mid]; omega
      simp only [firstPower, ite_eq_right close]
      change let a := (if N ≤ mid ^ b then firstPower b N fuel lo mid else firstPower b N fuel mid
        hi).1;
        lo < a ∧ a ≤ hi ∧ (a - 1) ^ b < N ∧ N ≤ a ^ b
      by_cases hpow : N ≤ mid ^ b
      · simp only [ite_eq_left hpow]
        obtain ⟨a, z, low, up⟩ := ih lo mid hlo hpow hm.1 left
        exact ⟨a, z.trans hm.2.le, low, up⟩
      · simp only [ite_eq_right hpow]
        obtain ⟨a, z, low, up⟩ := ih mid hi (lt_of_not_ge hpow) hhi hm.2 right
        exact ⟨hm.1.trans a, z, low, up⟩

/-- Ceiling b-th root of 2^(aL). Only fixed integer rate parameters a,b
and the current block length L are needed by the actual algorithm. -/
def exactCap (a b L : ℕ) : ℕ :=
  (firstPower b (2 ^ (a * L)) (a * L) 0 (2 ^ (a * L))).1

theorem exactCap_bracket (a b L : ℕ) (hb : 0 < b) :
    0 < exactCap a b L ∧ exactCap a b L ≤ 2 ^ (a * L) ∧
    (exactCap a b L - 1) ^ b < 2 ^ (a * L) ∧ 2 ^ (a * L) ≤ (exactCap a b L) ^ b := by
  unfold exactCap
  apply firstPower_correct
  · simp [zero_pow hb.ne']
  · exact Nat.le_pow hb
  · positivity
  · simp

/-- Max midpoint and powered midpoint sizes for fixed b. With N=2^(aL),
each powered candidate occupies at most aLb+1 bits. -/
theorem midpoint_storage (a b L lo hi : ℕ) (h : lo ≤ hi) (hhi : hi ≤ 2 ^ (a * L)) :
    (lo + hi) / 2 ≤ 2 ^ (a * L) ∧ ((lo + hi) / 2) ^ b ≤ 2 ^ (a * L * b) := by
  have m : (lo + hi) / 2 ≤ hi := by omega
  exact ⟨m.trans hhi, by simpa only [pow_mul] using Nat.pow_le_pow_left (m.trans hhi) b⟩

/-- In particular no precision oracle for the real-valued entropy threshold
is needed once a fixed positive rational margin a/b is selected. -/
theorem exactCap_eq_printed (a b L : ℕ) (hb : 0 < b) :
    exactCap a b L = ⌈Real.exp ((L : ℝ) * ((a : ℝ) / b * Real.log 2))⌉₊ := by
  let y := Real.exp ((L : ℝ) * ((a : ℝ) / b * Real.log 2))
  have yp : 0 < y := Real.exp_pos _
  have b0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  have yP : y ^ b = (2 : ℝ) ^ (a * L) := by
    dsimp only [y]
    rw [←Real.exp_natCast_mul]
    rw [show (b : ℝ) * (L * ((a : ℝ) / b * Real.log 2)) = ((a * L : ℕ) : ℝ) * Real.log 2 by
      push_cast; field_simp]
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]
  obtain ⟨ap, _, al, au⟩ := exactCap_bracket a b L hb
  symm
  apply (Nat.ceil_eq_iff ap.ne').mpr
  constructor
  · by_contra! h
    have hl := pow_le_pow_left₀ yp.le h b
    rw [yP] at hl
    exact (not_le_of_gt al) (by exact_mod_cast hl)
  · by_contra! h
    have hl := pow_lt_pow_left₀ h (Nat.cast_nonneg _) hb.ne'
    rw [yP] at hl
    exact (not_lt_of_ge au) (by exact_mod_cast hl)


/-- Any strict positive nats-per-site interval admits a dyadic-base rational
threshold a·log(2)/b. This preserves the strict ideal rate margins rather
than changing the cap or rounding entropy estimates. -/
theorem exists_integer_threshold {A C : ℝ} (ha : 0 ≤ A) (h : A < C) :
    ∃ a b : ℕ, 0 < b ∧ A < (a : ℝ) / b * Real.log 2 ∧ (a : ℝ) / b * Real.log 2 < C := by
  have lp : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have leftPos : (0 : ℝ) ≤ A / Real.log 2 := div_nonneg ha lp.le
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (div_lt_div_of_pos_right h lp)
  have qpos : 0 ≤ q := by exact_mod_cast (leftPos.trans hq.le)
  have npos : 0 ≤ q.num := Rat.num_nonneg.mpr qpos
  have eqq : (q : ℝ) = (q.num.toNat : ℝ) / q.den := by
    rw [Rat.cast_def, ←Int.toNat_of_nonneg npos]
    push_cast
    rw [Int.toNat_of_nonneg npos]
  refine ⟨q.num.toNat, q.den, q.den_pos, ?_, ?_⟩
  · rw [←eqq]; exact (div_lt_iff₀ lp).mp hq
  · rw [←eqq]; exact (lt_div_iff₀ lp).mp hq'

/-- The exact algorithm takes aL or fewer midpoint tests on its 2^(aL) bracket. -/
theorem exactCap_trials (a b L : ℕ) :
    (firstPower b (2 ^ (a * L)) (a * L) 0 (2 ^ (a * L))).2 ≤ a * L :=
  firstPower_comparisons _ _ _ _ _

end C200.Coding.Resource
