/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift

/-!
# Base cases of the Lonely Runner Conjecture (`LRC 0` through `LRC 3`)

Proves `LRC 0`, `LRC 1`, `LRC 2`, and `LRC 3` directly from first principles, together with
`hypH_four : HypH 4` and `hypH_of_ge4` isolating the prior-work boundary `4 ≤ m < K`.

Proof overview:
* `lrc_zero`: vacuous (`t = 0`).
* `lrc_one`: for `{a}`, take `t = 1 / (2a)`.
* `lrc_two`: for `{a, b}` with `0 < a < b`:
  - if `b ≤ 2a`, take `t = 1 / (a + b)`;
  - if `2a < b`, the interval `[b/(3a), 2b/(3a)]` has length `> 2/3`, so it contains some `x`
    with `dist1 x ≥ 1/3`; take `t = x / b`.
* `lrc_three`: for `{a, b, c}`, divide out `g = gcd(a, gcd(b, c))` so not all three are even:
  - all 3 odd: `t = 1/2`;
  - 1 odd, 2 even: `weighted_shift` at `K = 3, d = 2` (using `HypH 3`);
  - 2 odd (`x, y`), 1 even (`z`):
    * if `z % 4 = 2`: `t = 1/4`;
    * if `4 ∣ z`: write `z = 2^r * m` with `r ≥ 2`, `m` odd, `M = 2^(r-1)` (even, `≥ 2`).
      Using `x⁻¹ mod 8M`, an explicit odd residue `w` gives either `t = (w * x⁻¹) / (4M)` or
      `t = (w * x⁻¹) / (8M)` with `dist1 ≥ 1/4` on all three speeds.
-/

@[expose] public section

namespace LonelyRunner

/-! ### Helper lemmas for `dist1` -/

theorem le_dist1_of_forall_int {x c : ℝ} (h : ∀ z : ℤ, c ≤ |x - (z : ℝ)|) :
    c ≤ dist1 x :=
  h (round x)

theorem dist1_ge_of_mem_Icc {x c : ℝ} (hc : 0 ≤ c) (h1 : c ≤ x) (h2 : x ≤ 1 - c) :
    c ≤ dist1 x := by
  apply le_dist1_of_forall_int
  intro z
  by_cases hz : z ≤ 0
  · have hzr : (z : ℝ) ≤ 0 := by exact_mod_cast hz
    rw [abs_of_nonneg (by linarith)]
    linarith
  · have hz1 : (1 : ℤ) ≤ z := by omega
    have hzr : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
    rw [abs_of_nonpos (by linarith)]
    linarith

theorem dist1_ge_of_mem_Icc_add_int {x c : ℝ} {n : ℤ} (hc : 0 ≤ c)
    (h1 : (n : ℝ) + c ≤ x) (h2 : x ≤ (n : ℝ) + 1 - c) :
    c ≤ dist1 x := by
  have hx : x = (x - (n : ℝ)) + (n : ℝ) := by ring
  rw [hx, dist1_add_int]
  exact dist1_ge_of_mem_Icc hc (by linarith) (by linarith)

theorem dist1_div_two_of_odd {a : ℕ} (ha : a % 2 = 1) :
    (1 : ℝ) / 2 ≤ dist1 ((a : ℝ) / 2) := by
  have hdiv : a = 2 * (a / 2) + 1 := by omega
  have hcast : (a : ℝ) = 2 * ((a / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
  have hx : (a : ℝ) / 2 = (1 / 2 : ℝ) + (((a / 2 : ℕ) : ℤ) : ℝ) := by
    rw [hcast, Int.cast_natCast]; ring
  rw [hx, dist1_add_int]
  exact dist1_ge_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)

theorem dist1_div_four_of_odd {a : ℕ} (ha : a % 2 = 1) :
    (1 : ℝ) / 4 ≤ dist1 ((a : ℝ) / 4) := by
  have hmod : a % 4 = 1 ∨ a % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · have hdiv : a = 4 * (a / 4) + 1 := by omega
    have hcast : (a : ℝ) = 4 * ((a / 4 : ℕ) : ℝ) + 1 := by exact_mod_cast hdiv
    have hx : (a : ℝ) / 4 = (1 / 4 : ℝ) + (((a / 4 : ℕ) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_natCast]; ring
    rw [hx, dist1_add_int]
    exact dist1_ge_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)
  · have hdiv : a = 4 * (a / 4) + 3 := by omega
    have hcast : (a : ℝ) = 4 * ((a / 4 : ℕ) : ℝ) + 3 := by exact_mod_cast hdiv
    have hx : (a : ℝ) / 4 = (3 / 4 : ℝ) + (((a / 4 : ℕ) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_natCast]; ring
    rw [hx, dist1_add_int]
    exact dist1_ge_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)

theorem dist1_div_four_of_mod_four_eq_two {a : ℕ} (ha : a % 4 = 2) :
    (1 : ℝ) / 4 ≤ dist1 ((a : ℝ) / 4) := by
  have hdiv : a = 4 * (a / 4) + 2 := by omega
  have hcast : (a : ℝ) = 4 * ((a / 4 : ℕ) : ℝ) + 2 := by exact_mod_cast hdiv
  have hx : (a : ℝ) / 4 = (1 / 2 : ℝ) + (((a / 4 : ℕ) : ℤ) : ℝ) := by
    rw [hcast, Int.cast_natCast]; ring
  rw [hx, dist1_add_int]
  exact dist1_ge_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)

theorem dist1_div_of_mod_mem_Icc {a N : ℕ} (hN : 0 < N)
    (h1 : N ≤ 4 * (a % N)) (h2 : 4 * (a % N) ≤ 3 * N) :
    (1 : ℝ) / 4 ≤ dist1 ((a : ℝ) / (N : ℝ)) := by
  have hdiv : a = N * (a / N) + a % N := (Nat.div_add_mod a N).symm
  have hNr : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := hNr.ne'
  have hx : (a : ℝ) / (N : ℝ) = ((a % N : ℕ) : ℝ) / (N : ℝ) + (((a / N : ℕ) : ℤ) : ℝ) := by
    have hcast : (a : ℝ) = (N : ℝ) * ((a / N : ℕ) : ℝ) + ((a % N : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [hcast, Int.cast_natCast]
    field_simp
    ring
  rw [hx, dist1_add_int]
  have h1r : (N : ℝ) ≤ 4 * ((a % N : ℕ) : ℝ) := by exact_mod_cast h1
  have h2r : 4 * ((a % N : ℕ) : ℝ) ≤ 3 * (N : ℝ) := by exact_mod_cast h2
  apply dist1_ge_of_mem_Icc (by norm_num)
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) hNr]
    linarith
  · have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h34, div_le_div_iff₀ hNr (by norm_num : (0 : ℝ) < 4)]
    linarith

/-! ### `LRC 0`, `LRC 1`, and `LRC 2` -/

/-- `LRC 0`: vacuously true for the empty set of speeds. -/
theorem lrc_zero : LRC 0 := by
  intro s hs _
  have hempty : s = ∅ := Finset.card_eq_zero.mp hs
  subst hempty
  exact ⟨0, by simp⟩

/-- `LRC 1`: for a single positive speed `a`, `t = 1 / (2a)` gives `dist1(t a) = 1/2`. -/
theorem lrc_one : LRC 1 := by
  intro s hs hpos
  obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hs
  have ha : 0 < a := hpos a (Finset.mem_singleton_self a)
  have har : (a : ℝ) ≠ 0 := by exact_mod_cast ha.ne'
  refine ⟨1 / (2 * (a : ℝ)), fun x hx => ?_⟩
  rw [Finset.mem_singleton.mp hx]
  have e : 1 / (2 * (a : ℝ)) * (a : ℝ) = 1 / 2 := by field_simp
  rw [e]
  have hhalf : (1 : ℝ) / ((1 : ℕ) + 1) = 1 / 2 := by norm_num
  rw [hhalf]
  exact dist1_ge_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)

private theorem exists_mem_Icc_dist1_ge_third {u v : ℝ} (h : (2 : ℝ) / 3 ≤ v - u) :
    ∃ x : ℝ, u ≤ x ∧ x ≤ v ∧ (1 : ℝ) / 3 ≤ dist1 x := by
  set n : ℤ := ⌊u⌋
  have hnu : (n : ℝ) ≤ u := Int.floor_le u
  have hun : u < (n : ℝ) + 1 := Int.lt_floor_add_one u
  by_cases h1 : u ≤ (n : ℝ) + 1 / 3
  · refine ⟨(n : ℝ) + 1 / 3, h1, by linarith, ?_⟩
    exact dist1_ge_of_mem_Icc_add_int (n := n) (by norm_num) (by linarith) (by linarith)
  · by_cases h2 : u ≤ (n : ℝ) + 2 / 3
    · refine ⟨u, le_rfl, by linarith, ?_⟩
      exact dist1_ge_of_mem_Icc_add_int (n := n) (by norm_num) (by linarith) (by linarith)
    · refine ⟨((n + 1 : ℤ) : ℝ) + 1 / 3, ?_, ?_, ?_⟩
      · push_cast; linarith
      · push_cast; linarith
      · exact dist1_ge_of_mem_Icc_add_int (n := n + 1) (by norm_num) (by linarith) (by linarith)

private theorem lrc_two_ordered {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    ∃ t : ℝ, (1 : ℝ) / 3 ≤ dist1 (t * (a : ℝ)) ∧ (1 : ℝ) / 3 ≤ dist1 (t * (b : ℝ)) := by
  have har : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (lt_trans ha hab)
  have habr : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  by_cases hle : b ≤ 2 * a
  · have hler : (b : ℝ) ≤ 2 * (a : ℝ) := by exact_mod_cast hle
    have habpos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by linarith
    refine ⟨1 / ((a : ℝ) + (b : ℝ)), ?_, ?_⟩
    · apply dist1_ge_of_mem_Icc (by norm_num)
      · rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) habpos]
        linarith
      · have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
        rw [h23, one_div_mul_eq_div, div_le_div_iff₀ habpos (by norm_num : (0 : ℝ) < 3)]
        linarith
    · apply dist1_ge_of_mem_Icc (by norm_num)
      · rw [one_div_mul_eq_div, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) habpos]
        linarith
      · have h23 : (1 : ℝ) - 1 / 3 = 2 / 3 := by norm_num
        rw [h23, one_div_mul_eq_div, div_le_div_iff₀ habpos (by norm_num : (0 : ℝ) < 3)]
        linarith
  · have hgt : 2 * (a : ℝ) < (b : ℝ) := by exact_mod_cast (not_le.mp hle)
    have hlen : (2 : ℝ) / 3 ≤ 2 * (b : ℝ) / (3 * (a : ℝ)) - (b : ℝ) / (3 * (a : ℝ)) := by
      have e : 2 * (b : ℝ) / (3 * (a : ℝ)) - (b : ℝ) / (3 * (a : ℝ)) = (b : ℝ) / (3 * (a : ℝ)) := by
        ring
      rw [e, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < 3 * (a : ℝ))]
      linarith
    obtain ⟨x, hxu, hxv, hxdist⟩ := exists_mem_Icc_dist1_ge_third hlen
    refine ⟨x / (b : ℝ), ?_, ?_⟩
    · apply dist1_ge_of_mem_Icc (by norm_num)
      · have h1 : (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) / (b : ℝ) = 1 / 3 := by field_simp
        rw [← h1]
        have hmul : (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) ≤ x * (a : ℝ) :=
          mul_le_mul_of_nonneg_right hxu har.le
        have hdiv := div_le_div_of_nonneg_right hmul hbr.le
        linarith [show x / (b : ℝ) * (a : ℝ) = x * (a : ℝ) / (b : ℝ) by ring]
      · have h2 : 2 * (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) / (b : ℝ) = 1 - 1 / 3 := by
          field_simp; ring
        rw [← h2]
        have hmul : x * (a : ℝ) ≤ 2 * (b : ℝ) / (3 * (a : ℝ)) * (a : ℝ) :=
          mul_le_mul_of_nonneg_right hxv har.le
        have hdiv := div_le_div_of_nonneg_right hmul hbr.le
        linarith [show x / (b : ℝ) * (a : ℝ) = x * (a : ℝ) / (b : ℝ) by ring]
    · have e : x / (b : ℝ) * (b : ℝ) = x := by field_simp
      rw [e]
      exact hxdist

/-- `LRC 2`: every 2 distinct positive speeds have the LR property (gap `≥ 1/3`). -/
theorem lrc_two : LRC 2 := by
  intro s hs hpos
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have h3 : (1 : ℝ) / ((2 : ℕ) + 1) = 1 / 3 := by norm_num
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · obtain ⟨t, hta, htb⟩ := lrc_two_ordered ha hlt
    refine ⟨t, fun x hx => ?_⟩
    rw [h3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · obtain ⟨t, htb, hta⟩ := lrc_two_ordered hb hgt
    refine ⟨t, fun x hx => ?_⟩
    rw [h3]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption

/-- `HypH 3`: `LRC m` holds for all `m < 3`. -/
theorem hypH_three : HypH 3 := by
  intro m hm
  interval_cases m
  · exact lrc_zero
  · exact lrc_one
  · exact lrc_two

/-! ### `LRC 3` -/

private theorem exists_pow_two_mul_odd_aux :
    ∀ n : ℕ, 0 < n → ∃ r m : ℕ, m % 2 = 1 ∧ n = 2 ^ r * m := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hodd : n % 2 = 1
    · exact ⟨0, n, hodd, by simp⟩
    · have hhalf_pos : 0 < n / 2 := by omega
      have hhalf_lt : n / 2 < n := by omega
      obtain ⟨r, m, hm, hrec⟩ := ih (n / 2) hhalf_lt hhalf_pos
      refine ⟨r + 1, m, hm, ?_⟩
      rw [pow_succ', mul_assoc, ← hrec]
      omega

private theorem exists_pow_two_mul_odd {z : ℕ} (hz : 0 < z) (h4 : 4 ∣ z) :
    ∃ r m : ℕ, 2 ≤ r ∧ m % 2 = 1 ∧ z = 2 ^ r * m := by
  obtain ⟨r, m, hm, hzm⟩ := exists_pow_two_mul_odd_aux z hz
  refine ⟨r, m, ?_, hm, hzm⟩
  by_contra hr
  have hr2 : r = 0 ∨ r = 1 := by omega
  rcases hr2 with rfl | rfl
  · simp at hzm; omega
  · simp at hzm; omega

/-- Multiplicative inverse modulo `N > 1` for coprime `x`. -/
private theorem exists_mul_mod_eq_one {x N : ℕ} (hcop : Nat.Coprime x N) (hN : 1 < N) :
    ∃ y : ℕ, (x * y) % N = 1 := by
  have hbez : (1 : ℤ) = (x : ℤ) * Nat.gcdA x N + (N : ℤ) * Nat.gcdB x N := by
    have h := Nat.gcd_eq_gcd_ab x N
    rw [hcop.gcd_eq_one] at h
    exact_mod_cast h
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  set a : ℤ := Nat.gcdA x N % (N : ℤ)
  have ha_nonneg : 0 ≤ a := Int.emod_nonneg _ hNpos.ne'
  refine ⟨a.toNat, ?_⟩
  have ha_cast : (a.toNat : ℤ) = a := Int.toNat_of_nonneg ha_nonneg
  have hmodZ : ((x * a.toNat : ℕ) : ℤ) % (N : ℤ) = 1 := by
    push_cast
    rw [ha_cast]
    have h1 : (x : ℤ) * (Nat.gcdA x N % (N : ℤ)) % (N : ℤ) =
        ((x : ℤ) * Nat.gcdA x N) % (N : ℤ) := by
      rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
    rw [h1]
    have h2 : (x : ℤ) * Nat.gcdA x N = 1 + (N : ℤ) * (-Nat.gcdB x N) := by linarith
    rw [h2, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]
  exact_mod_cast hmodZ

/-- Core 2-adic residue lemma for `LRC 3`: for even `M ≥ 2` and odd `u`, there is an odd `w`
such that either `w, w*u ∈ [M, 3M] (mod 4M)` or `w, w*u ∈ [2M, 6M] (mod 8M)`. -/
private theorem exists_odd_good_mod_4M_or_8M {M u : ℕ} (hM : 2 ≤ M) (hMeven : M % 2 = 0)
    (hu : u % 2 = 1) :
    (∃ w : ℕ, w % 2 = 1 ∧
      M ≤ w % (4 * M) ∧ w % (4 * M) ≤ 3 * M ∧
      M ≤ (w * u) % (4 * M) ∧ (w * u) % (4 * M) ≤ 3 * M) ∨
    (∃ w : ℕ, w % 2 = 1 ∧
      2 * M ≤ w % (8 * M) ∧ w % (8 * M) ≤ 6 * M ∧
      2 * M ≤ (w * u) % (8 * M) ∧ (w * u) % (8 * M) ≤ 6 * M) := by
  set r := u % (4 * M)
  have hr_lt : r < 4 * M := Nat.mod_lt u (by omega)
  have hr_odd : r % 2 = 1 := by
    have h2 : 2 ∣ 4 * M := ⟨2 * M, by ring⟩
    rw [show r % 2 = u % (4 * M) % 2 from rfl, Nat.mod_mod_of_dvd u h2]
    exact hu
  by_cases hcase1 : r < M ∨ 3 * M < r
  · left
    have hwu : ((2 * M + 1) * u) % (4 * M) = (2 * M + r) % (4 * M) := by
      have h1 : (2 * M + 1) * u = (4 * M) * (u / 2) + (2 * M + u) := by
        have hu2 : u = 2 * (u / 2) + 1 := by omega
        calc (2 * M + 1) * u = 2 * M * u + u := by ring
          _ = 2 * M * (2 * (u / 2) + 1) + u := by rw [← hu2]
          _ = 4 * M * (u / 2) + (2 * M + u) := by ring
      rw [h1, Nat.mul_add_mod, Nat.add_mod, Nat.add_mod (2 * M) r,
        show u % (4 * M) = r from rfl, Nat.mod_eq_of_lt hr_lt]
    have hwu_bounds : M ≤ ((2 * M + 1) * u) % (4 * M) ∧ ((2 * M + 1) * u) % (4 * M) ≤ 3 * M := by
      rw [hwu]
      rcases hcase1 with hlt | hgt
      · rw [Nat.mod_eq_of_lt (by omega)]; omega
      · have e : 2 * M + r = 4 * M + (r - 2 * M) := by omega
        rw [e, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
    refine ⟨2 * M + 1, by omega, ?_, ?_, hwu_bounds.1, hwu_bounds.2⟩
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · right
    have hr_mid : M < r ∧ r < 3 * M := by omega
    set u0 := u % (8 * M)
    have hu0_lt : u0 < 8 * M := Nat.mod_lt u (by omega)
    have hu0_odd : u0 % 2 = 1 := by
      have h2 : 2 ∣ 8 * M := ⟨4 * M, by ring⟩
      rw [show u0 % 2 = u % (8 * M) % 2 from rfl, Nat.mod_mod_of_dvd u h2]
      exact hu
    have hu0_mod4M : u0 % (4 * M) = r := by
      have h1 : 4 * M ∣ 8 * M := ⟨2, by ring⟩
      exact Nat.mod_mod_of_dvd u h1
    have hu0_range : (M < u0 ∧ u0 < 3 * M) ∨ (5 * M < u0 ∧ u0 < 7 * M) := by
      have h1 : 4 * M * (u0 / (4 * M)) + r = u0 := by
        have h := Nat.div_add_mod u0 (4 * M)
        rwa [hu0_mod4M] at h
      have hq : u0 / (4 * M) < 2 := Nat.div_lt_of_lt_mul (by omega)
      generalize u0 / (4 * M) = q at h1 hq
      have hq2 : q = 0 ∨ q = 1 := by omega
      rcases hq2 with hq0 | hq1
      · rw [hq0, mul_zero, zero_add] at h1; left; omega
      · rw [hq1, mul_one] at h1; right; omega
    have hred : ∀ w : ℕ, (w * u) % (8 * M) = (w * u0) % (8 * M) := by
      intro w
      rw [Nat.mul_mod, Nat.mul_mod w u0, show u % (8 * M) = u0 from rfl,
        Nat.mod_eq_of_lt hu0_lt]
    -- Helper for any odd `v0` with `2 * M < v0 < 3 * M`
    have hmid : ∀ v0 : ℕ, v0 % 2 = 1 → 2 * M < v0 → v0 < 3 * M →
        ∃ w : ℕ, w % 2 = 1 ∧ 2 * M ≤ w % (8 * M) ∧ w % (8 * M) ≤ 6 * M ∧
          2 * M ≤ (w * v0) % (8 * M) ∧ (w * v0) % (8 * M) ≤ 6 * M := by
      intro v0 hv0_odd hv0_lo hv0_hi
      have hmod8 : v0 % 4 = 1 ∨ v0 % 8 = 3 ∨ v0 % 8 = 7 := by omega
      rcases hmod8 with h41 | h83 | h87
      · have e : (2 * M + 1) * v0 = (8 * M) * (v0 / 4) + (2 * M + v0) := by
          have hv : v0 = 4 * (v0 / 4) + 1 := by omega
          calc (2 * M + 1) * v0 = 2 * M * v0 + v0 := by ring
            _ = 2 * M * (4 * (v0 / 4) + 1) + v0 := by rw [← hv]
            _ = 8 * M * (v0 / 4) + (2 * M + v0) := by ring
        have hm : ((2 * M + 1) * v0) % (8 * M) = 2 * M + v0 := by
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact ⟨2 * M + 1, by omega,
          by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [hm]; omega, by rw [hm]; omega⟩
      · have e : (3 * M + 1) * v0 = (8 * M) * (3 * (v0 / 8) + 1) + (M + v0) := by
          have hv : v0 = 8 * (v0 / 8) + 3 := by omega
          calc (3 * M + 1) * v0 = 3 * M * v0 + v0 := by ring
            _ = 3 * M * (8 * (v0 / 8) + 3) + v0 := by rw [← hv]
            _ = 8 * M * (3 * (v0 / 8) + 1) + (M + v0) := by ring
        have hm : ((3 * M + 1) * v0) % (8 * M) = M + v0 := by
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact ⟨3 * M + 1, by omega,
          by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [hm]; omega, by rw [hm]; omega⟩
      · have e : (5 * M + 1) * v0 = (8 * M) * (5 * (v0 / 8) + 4) + (3 * M + v0) := by
          have hv : v0 = 8 * (v0 / 8) + 7 := by omega
          calc (5 * M + 1) * v0 = 5 * M * v0 + v0 := by ring
            _ = 5 * M * (8 * (v0 / 8) + 7) + v0 := by rw [← hv]
            _ = 8 * M * (5 * (v0 / 8) + 4) + (3 * M + v0) := by ring
        have hm : ((5 * M + 1) * v0) % (8 * M) = 3 * M + v0 := by
          rw [e, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
        exact ⟨5 * M + 1, by omega,
          by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [Nat.mod_eq_of_lt (by omega)]; omega,
          by rw [hm]; omega, by rw [hm]; omega⟩
    by_cases houter : u0 < 2 * M ∨ 6 * M < u0
    · have e : (4 * M + 1) * u0 = (8 * M) * (u0 / 2) + (4 * M + u0) := by
        have hu02 : u0 = 2 * (u0 / 2) + 1 := by omega
        calc (4 * M + 1) * u0 = 4 * M * u0 + u0 := by ring
          _ = 4 * M * (2 * (u0 / 2) + 1) + u0 := by rw [← hu02]
          _ = 8 * M * (u0 / 2) + (4 * M + u0) := by ring
      have hbounds : 2 * M ≤ ((4 * M + 1) * u0) % (8 * M) ∧
          ((4 * M + 1) * u0) % (8 * M) ≤ 6 * M := by
        rw [e, Nat.mul_add_mod]
        rcases houter with hlt | hgt
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
        · have e2 : 4 * M + u0 = 8 * M + (u0 - 4 * M) := by omega
          rw [e2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]; omega
      exact ⟨4 * M + 1, by omega,
        by rw [Nat.mod_eq_of_lt (by omega)]; omega,
        by rw [Nat.mod_eq_of_lt (by omega)]; omega,
        by rw [hred]; exact hbounds.1, by rw [hred]; exact hbounds.2⟩
    · by_cases hlo : u0 < 3 * M
      · obtain ⟨w, hw1, hw2, hw3, hw4, hw5⟩ := hmid u0 hu0_odd (by omega) hlo
        exact ⟨w, hw1, hw2, hw3, by rw [hred]; exact hw4, by rw [hred]; exact hw5⟩
      · set v0 := 8 * M - u0
        have hv0_odd : v0 % 2 = 1 := by omega
        have hv0_lo : 2 * M < v0 := by omega
        have hv0_hi : v0 < 3 * M := by omega
        obtain ⟨w, hw1, hw2, hw3, hw4, hw5⟩ := hmid v0 hv0_odd hv0_lo hv0_hi
        have hsum : w * u0 + w * v0 = 8 * M * w := by
          calc w * u0 + w * v0 = w * (u0 + v0) := (mul_add _ _ _).symm
            _ = w * (8 * M) := by rw [show u0 + v0 = 8 * M by omega]
            _ = 8 * M * w := mul_comm _ _
        have hrel : (w * u0) % (8 * M) = 8 * M - (w * v0) % (8 * M) := by
          have ha_lt : (w * u0) % (8 * M) < 8 * M := Nat.mod_lt _ (by omega)
          have hb_lt : (w * v0) % (8 * M) < 8 * M := Nat.mod_lt _ (by omega)
          have hmod0 : ((w * u0) % (8 * M) + (w * v0) % (8 * M)) % (8 * M) = 0 := by
            rw [← Nat.add_mod, hsum, Nat.mul_mod_right]
          have hdiv : 8 * M * (((w * u0) % (8 * M) + (w * v0) % (8 * M)) / (8 * M)) =
              (w * u0) % (8 * M) + (w * v0) % (8 * M) := by
            have h := Nat.div_add_mod ((w * u0) % (8 * M) + (w * v0) % (8 * M)) (8 * M)
            rwa [hmod0, add_zero] at h
          have hq_lt : ((w * u0) % (8 * M) + (w * v0) % (8 * M)) / (8 * M) < 2 :=
            Nat.div_lt_of_lt_mul (by omega)
          generalize ((w * u0) % (8 * M) + (w * v0) % (8 * M)) / (8 * M) = q at hdiv hq_lt
          have hq_ne0 : q ≠ 0 := by
            intro hq0
            rw [hq0, mul_zero] at hdiv
            omega
          have hq1 : q = 1 := by omega
          rw [hq1, mul_one] at hdiv
          omega
        exact ⟨w, hw1, hw2, hw3,
          by rw [hred, hrel]; omega, by rw [hred, hrel]; omega⟩

private theorem lrc3_two_odd_four_dvd {x y z : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hz : 0 < z) (h4 : 4 ∣ z) :
    ∃ t : ℝ, (1 : ℝ) / 4 ≤ dist1 (t * (x : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t * (y : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t * (z : ℝ)) := by
  obtain ⟨r, m, hr, hm, hzm⟩ := exists_pow_two_mul_odd hz h4
  set M := 2 ^ (r - 1)
  have h2M : 2 * M = 2 ^ r := by
    have : r = (r - 1) + 1 := by omega
    conv_rhs => rw [this, pow_succ']
  have hM_ge2 : 2 ≤ M := by
    have : 1 ≤ r - 1 := by omega
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by norm_num) this
  have hMeven : M % 2 = 0 := by
    have : r - 1 = (r - 2) + 1 := by omega
    have hM2 : M = 2 * 2 ^ (r - 2) := by
      change 2 ^ (r - 1) = 2 * 2 ^ (r - 2)
      rw [this, pow_succ']
    omega
  have h8M_pow : 8 * M = 2 ^ (r + 2) := by
    calc 8 * M = 4 * (2 * M) := by ring
      _ = 2 ^ 2 * 2 ^ r := by rw [h2M]; norm_num
      _ = 2 ^ (r + 2) := by rw [← pow_add]; ring_nf
  have hcop : Nat.Coprime x (8 * M) := by
    rw [h8M_pow]
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  obtain ⟨xinv, hxinv⟩ := exists_mul_mod_eq_one hcop (by omega : 1 < 8 * M)
  have hxinv_odd : xinv % 2 = 1 := by
    have h2 : 2 ∣ 8 * M := ⟨4 * M, by ring⟩
    have hmod2 : (x * xinv) % 2 = 1 := by
      rw [← Nat.mod_mod_of_dvd (x * xinv) h2, hxinv]
    rw [Nat.mul_mod, hx, one_mul, Nat.mod_mod] at hmod2
    exact hmod2
  set u := (y * xinv) % (8 * M)
  have hu_odd : u % 2 = 1 := by
    have h2 : 2 ∣ 8 * M := ⟨4 * M, by ring⟩
    rw [show u % 2 = (y * xinv) % (8 * M) % 2 from rfl, Nat.mod_mod_of_dvd (y * xinv) h2,
      Nat.mul_mod, hy, hxinv_odd]
  have h4M_dvd_8M : 4 * M ∣ 8 * M := ⟨2, by ring⟩
  rcases exists_odd_good_mod_4M_or_8M hM_ge2 hMeven hu_odd with
    ⟨w, hw_odd, hw1, hw2, hwu1, hwu2⟩ | ⟨w, hw_odd, hw1, hw2, hwu1, hwu2⟩
  · -- `t = (w * xinv) / (4 * M)`
    set s := w * xinv
    have hs_odd : s % 2 = 1 := by
      rw [show s % 2 = (w * xinv) % 2 from rfl, Nat.mul_mod, hw_odd, hxinv_odd]
    have hsx : (s * x) % (4 * M) = w % (4 * M) := by
      have h1 : (x * xinv) % (4 * M) = 1 := by
        rw [← Nat.mod_mod_of_dvd (x * xinv) h4M_dvd_8M, hxinv, Nat.mod_eq_of_lt (by omega)]
      calc (s * x) % (4 * M) = (w * (x * xinv)) % (4 * M) := by congr 1; dsimp [s]; ring
        _ = (w % (4 * M) * ((x * xinv) % (4 * M))) % (4 * M) := Nat.mul_mod _ _ _
        _ = w % (4 * M) := by rw [h1, mul_one, Nat.mod_mod]
    have hsy : (s * y) % (4 * M) = (w * u) % (4 * M) := by
      calc (s * y) % (4 * M) = (w * (y * xinv)) % (4 * M) := by congr 1; dsimp [s]; ring
        _ = (w % (4 * M) * ((y * xinv) % (4 * M))) % (4 * M) := Nat.mul_mod _ _ _
        _ = (w % (4 * M) * (u % (4 * M))) % (4 * M) := by
            rw [Nat.mod_mod_of_dvd (y * xinv) h4M_dvd_8M]
        _ = (w * u) % (4 * M) := (Nat.mul_mod _ _ _).symm
    refine ⟨(s : ℝ) / ((4 * M : ℕ) : ℝ), ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, ← Nat.cast_mul]
      apply dist1_div_of_mod_mem_Icc (by omega) <;> (rw [hsx]; omega)
    · rw [div_mul_eq_mul_div, ← Nat.cast_mul]
      apply dist1_div_of_mod_mem_Icc (by omega) <;> (rw [hsy]; omega)
    · have hz_eq : (s : ℝ) / ((4 * M : ℕ) : ℝ) * (z : ℝ) = ((s * m : ℕ) : ℝ) / 2 := by
        have hz2 : z = 2 * M * m := by rw [hzm, h2M]
        rw [hz2]
        push_cast
        have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        field_simp
        ring
      rw [hz_eq]
      have hsm_odd : (s * m) % 2 = 1 := by rw [Nat.mul_mod, hs_odd, hm]
      linarith [dist1_div_two_of_odd hsm_odd]
  · -- `t = (w * xinv) / (8 * M)`
    set s := w * xinv
    have hs_odd : s % 2 = 1 := by
      rw [show s % 2 = (w * xinv) % 2 from rfl, Nat.mul_mod, hw_odd, hxinv_odd]
    have hsx : (s * x) % (8 * M) = w % (8 * M) := by
      calc (s * x) % (8 * M) = (w * (x * xinv)) % (8 * M) := by congr 1; dsimp [s]; ring
        _ = (w % (8 * M) * ((x * xinv) % (8 * M))) % (8 * M) := Nat.mul_mod _ _ _
        _ = w % (8 * M) := by rw [hxinv, mul_one, Nat.mod_mod]
    have hsy : (s * y) % (8 * M) = (w * u) % (8 * M) := by
      calc (s * y) % (8 * M) = (w * (y * xinv)) % (8 * M) := by congr 1; dsimp [s]; ring
        _ = (w % (8 * M) * u) % (8 * M) := Nat.mul_mod _ _ _
        _ = (w % (8 * M) * (u % (8 * M))) % (8 * M) := by rw [Nat.mod_mod]
        _ = (w * u) % (8 * M) := (Nat.mul_mod _ _ _).symm
    refine ⟨(s : ℝ) / ((8 * M : ℕ) : ℝ), ?_, ?_, ?_⟩
    · rw [div_mul_eq_mul_div, ← Nat.cast_mul]
      apply dist1_div_of_mod_mem_Icc (by omega) <;> (rw [hsx]; omega)
    · rw [div_mul_eq_mul_div, ← Nat.cast_mul]
      apply dist1_div_of_mod_mem_Icc (by omega) <;> (rw [hsy]; omega)
    · have hz_eq : (s : ℝ) / ((8 * M : ℕ) : ℝ) * (z : ℝ) = ((s * m : ℕ) : ℝ) / 4 := by
        have hz2 : z = 2 * M * m := by rw [hzm, h2M]
        rw [hz2]
        push_cast
        have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
        field_simp
        ring
      rw [hz_eq]
      have hsm_odd : (s * m) % 2 = 1 := by rw [Nat.mul_mod, hs_odd, hm]
      exact dist1_div_four_of_odd hsm_odd

private theorem lrc3_two_odd_one_even {x y z : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hz : 0 < z) (hzeven : z % 2 = 0) :
    ∃ t : ℝ, (1 : ℝ) / 4 ≤ dist1 (t * (x : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t * (y : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t * (z : ℝ)) := by
  by_cases h4 : 4 ∣ z
  · exact lrc3_two_odd_four_dvd hx hy hz h4
  · have hz4 : z % 4 = 2 := by omega
    refine ⟨1 / 4, ?_, ?_, ?_⟩
    · rw [one_div_mul_eq_div]; exact dist1_div_four_of_odd hx
    · rw [one_div_mul_eq_div]; exact dist1_div_four_of_odd hy
    · rw [one_div_mul_eq_div]; exact dist1_div_four_of_mod_four_eq_two hz4

private theorem lrc3_one_odd_two_even {x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hxodd : x % 2 = 1) (hyeven : y % 2 = 0) (hzeven : z % 2 = 0) :
    ∃ t : ℝ, (1 : ℝ) / 4 ≤ dist1 (t * (x : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t * (y : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t * (z : ℝ)) := by
  let u : Fin 3 → ℕ := ![x, y, z]
  have hu : ∀ i, 0 < u i := by
    intro i; fin_cases i <;> assumption
  have hE : ∃ i : Fin 3, ¬ (2 ∣ u i) := ⟨0, by change ¬ (2 ∣ x); omega⟩
  have hfilt : Finset.univ.filter (fun i : Fin 3 => ¬ (2 ∣ u i)) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    fin_cases i <;> simp [u] <;> omega
  have hcost : ∑ i ∈ Finset.univ.filter (fun i : Fin 3 => ¬ (2 ∣ u i)), cost 3 2 (u i) < 2 := by
    rw [hfilt, Finset.sum_singleton]
    change cost 3 2 x < 2
    unfold cost ceilDiv
    have hgcd : Nat.gcd x 2 = 1 := by
      rw [Nat.gcd_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    rw [hgcd]
    norm_num
  obtain ⟨t, ht⟩ := weighted_shift hypH_three u hu 2 le_rfl hE hcost
  have h4 : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  refine ⟨t, ?_, ?_, ?_⟩
  · have h0 := ht 0; rw [h4] at h0; simpa [u] using h0
  · have h1 := ht 1; rw [h4] at h1; simpa [u] using h1
  · have h2 := ht 2; rw [h4] at h2; simpa [u] using h2

/-- `LRC 3`: every 3 distinct positive speeds have the LR property (gap `≥ 1/4`). -/
theorem lrc_three : LRC 3 := by
  intro s hs hpos
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hs
  have ha : 0 < a := hpos a (by simp)
  have hb : 0 < b := hpos b (by simp)
  have hc : 0 < c := hpos c (by simp)
  -- Divide out `g = gcd(a, gcd(b, c))` so not all three are even
  set g := Nat.gcd a (Nat.gcd b c)
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ ha
  have hga : g ∣ a := Nat.gcd_dvd_left a _
  have hgb : g ∣ b := dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_left b c)
  have hgc : g ∣ c := dvd_trans (Nat.gcd_dvd_right a _) (Nat.gcd_dvd_right b c)
  set a' := a / g
  set b' := b / g
  set c' := c / g
  have ha_eq : g * a' = a := Nat.mul_div_cancel' hga
  have hb_eq : g * b' = b := Nat.mul_div_cancel' hgb
  have hc_eq : g * c' = c := Nat.mul_div_cancel' hgc
  have ha' : 0 < a' := by
    rcases Nat.eq_zero_or_pos a' with h | h
    · rw [h, mul_zero] at ha_eq; omega
    · exact h
  have hb' : 0 < b' := by
    rcases Nat.eq_zero_or_pos b' with h | h
    · rw [h, mul_zero] at hb_eq; omega
    · exact h
  have hc' : 0 < c' := by
    rcases Nat.eq_zero_or_pos c' with h | h
    · rw [h, mul_zero] at hc_eq; omega
    · exact h
  have hnot_all_even : ¬ (a' % 2 = 0 ∧ b' % 2 = 0 ∧ c' % 2 = 0) := by
    rintro ⟨ha2, hb2, hc2⟩
    have h2ga : 2 * g ∣ a := ⟨a' / 2, by
      have : a' = 2 * (a' / 2) := by omega
      calc a = g * a' := ha_eq.symm
        _ = g * (2 * (a' / 2)) := by rw [← this]
        _ = 2 * g * (a' / 2) := by ring⟩
    have h2gb : 2 * g ∣ b := ⟨b' / 2, by
      have : b' = 2 * (b' / 2) := by omega
      calc b = g * b' := hb_eq.symm
        _ = g * (2 * (b' / 2)) := by rw [← this]
        _ = 2 * g * (b' / 2) := by ring⟩
    have h2gc : 2 * g ∣ c := ⟨c' / 2, by
      have : c' = 2 * (c' / 2) := by omega
      calc c = g * c' := hc_eq.symm
        _ = g * (2 * (c' / 2)) := by rw [← this]
        _ = 2 * g * (c' / 2) := by ring⟩
    have h2g : 2 * g ∣ g := Nat.dvd_gcd h2ga (Nat.dvd_gcd h2gb h2gc)
    have hle := Nat.le_of_dvd hg_pos h2g
    omega
  -- Solve for `(a', b', c')`
  have hprim : ∃ t' : ℝ, (1 : ℝ) / 4 ≤ dist1 (t' * (a' : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t' * (b' : ℝ)) ∧
      (1 : ℝ) / 4 ≤ dist1 (t' * (c' : ℝ)) := by
    rcases Nat.mod_two_eq_zero_or_one a' with ha0 | ha1 <;>
    rcases Nat.mod_two_eq_zero_or_one b' with hb0 | hb1 <;>
    rcases Nat.mod_two_eq_zero_or_one c' with hc0 | hc1
    · exact absurd ⟨ha0, hb0, hc0⟩ hnot_all_even
    · obtain ⟨t', htc, hta, htb⟩ := lrc3_one_odd_two_even hc' ha' hb' hc1 ha0 hb0
      exact ⟨t', hta, htb, htc⟩
    · obtain ⟨t', htb, hta, htc⟩ := lrc3_one_odd_two_even hb' ha' hc' hb1 ha0 hc0
      exact ⟨t', hta, htb, htc⟩
    · obtain ⟨t', htb, htc, hta⟩ := lrc3_two_odd_one_even hb1 hc1 ha' ha0
      exact ⟨t', hta, htb, htc⟩
    · exact lrc3_one_odd_two_even ha' hb' hc' ha1 hb0 hc0
    · obtain ⟨t', hta, htc, htb⟩ := lrc3_two_odd_one_even ha1 hc1 hb' hb0
      exact ⟨t', hta, htb, htc⟩
    · exact lrc3_two_odd_one_even ha1 hb1 hc' hc0
    · refine ⟨1 / 2, ?_, ?_, ?_⟩
      · rw [one_div_mul_eq_div]; linarith [dist1_div_two_of_odd ha1]
      · rw [one_div_mul_eq_div]; linarith [dist1_div_two_of_odd hb1]
      · rw [one_div_mul_eq_div]; linarith [dist1_div_two_of_odd hc1]
  -- Scale back by `1 / g`
  obtain ⟨t', hta', htb', htc'⟩ := hprim
  have hgr : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
  have h4 : (1 : ℝ) / ((3 : ℕ) + 1) = 1 / 4 := by norm_num
  refine ⟨t' / (g : ℝ), fun x hx => ?_⟩
  rw [h4]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hxa | hxb | hxc
  · rw [hxa]
    have e : t' / (g : ℝ) * (a : ℝ) = t' * (a' : ℝ) := by
      rw [← ha_eq]; push_cast; field_simp
    rw [e]; exact hta'
  · rw [hxb]
    have e : t' / (g : ℝ) * (b : ℝ) = t' * (b' : ℝ) := by
      rw [← hb_eq]; push_cast; field_simp
    rw [e]; exact htb'
  · rw [hxc]
    have e : t' / (g : ℝ) * (c : ℝ) = t' * (c' : ℝ) := by
      rw [← hc_eq]; push_cast; field_simp
    rw [e]; exact htc'

/-! ### `HypH 4` and reduction to `4 ≤ m < K` -/

/-- `HypH 4`: `LRC m` holds unconditionally for all `m < 4`. -/
theorem hypH_four : HypH 4 := by
  intro m hm
  interval_cases m
  · exact lrc_zero
  · exact lrc_one
  · exact lrc_two
  · exact lrc_three

/-- Reduces `HypH K` to the prior-work range `4 ≤ m < K`. -/
theorem hypH_of_ge4 {K : ℕ} (h : ∀ m, 4 ≤ m → m < K → LRC m) : HypH K := by
  intro m hm
  by_cases h4 : m < 4
  · exact hypH_four m h4
  · exact h m (not_lt.mp h4) hm

end LonelyRunner
