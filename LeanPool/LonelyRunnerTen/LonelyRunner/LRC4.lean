/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Glue
public import LeanPool.LonelyRunnerTen.LonelyRunner.Shift
public import LeanPool.LonelyRunnerTen.LonelyRunner.SmallLRC
public import LeanPool.LonelyRunnerTen.LonelyRunner.ForcedDivisors

/-!
# Unconditional Proof of `LRC 4` (5 Runners) and `HypH 5`

Proves `lrc_four : LRC 4`, `hypH_five : HypH 5`, and `hypH_of_ge5` unconditionally from
`hypH_four : HypH 4` (`SmallLRC.lean`), `weighted_shift` (`Shift.lean`), and
`exists_dvd_of_counterexample` (`ForcedDivisors.lean`), with zero external hypotheses.

## Proof outline

Suppose `v : Fin 4 → ℕ` is a primitive counterexample (`IsCounterexample v`, `IsPrimitive v`).
Using `hypH_four`:
1. `v` has pairwise distinct positive coordinates (`injective_of_counterexample`).
2. By `exists_dvd_of_counterexample` at `d = 5` and `sum_cost_ge_of_counterexample` at `d = 5`
   (`cost 4 5 u = 2` for `5 ∤ u`), **exactly one** coordinate `v i₀` is divisible by `5`,
   while the other three coordinates are not divisible by `5`.
3. Let `k_max` maximize `v`.
   * **Case 1 (`k_max = i₀`, so `5 ∣ v_max`):**
     The remaining three coordinates have nonzero residues in `{1, 2, 3, 4}` mod `5`, so at least
     one residue `r ∈ {1, 2, 3, 4}` is missed. Choosing `t = j/5 ± 1/(5 * v i₀)` (for `(j, ±)`
     paired to `r`) satisfies `dist1 (t * v k) ≥ 1/5` for all `k`.
   * **Case 2 (`k_max ≠ i₀`, so `5 ∤ M := v k_max` and `v i₀ < M`):**
     For any `0 < x < M` with `5 ∤ x` and `x ≠ M - v i₀`, an elementary modular-inverse /
     ceiling-division lemma (`exists_bad_k_good_v0`) produces `k < M` such that
     `1/5 ≤ dist1 (k * v i₀ / M)` and `dist1 (k * x / M) < 1/5`.
     Among the shifts `t_j = k/M + j/5` (`j ∈ {1, 2, 3, 4}`), `v i₀` and `M` are always good;
     `x` has `j = 0` bad so at most `1` bad shift in `{1..4}` (`card_badShifts_le`); and the fourth
     speed `y` has at most `2` bad shifts in `{1..4}`. Since `1 + 2 < 4`, some `t_j` works.
-/

@[expose] public section

namespace LonelyRunner

/-! ### §1  Elementary modular and `dist1` helpers -/

private theorem dist1_div_five_of_not_dvd {a j : ℕ} (ha : ¬ 5 ∣ a) (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    (1 : ℝ) / 5 ≤ dist1 (((j * a : ℕ) : ℝ) / 5) := by
  have hnd : ¬ 5 ∣ j * a := by
    intro hdvd
    have hp : Nat.Prime 5 := by decide
    rcases hp.dvd_mul.mp hdvd with hj | ha'
    · omega
    · exact ha ha'
  have hmod_ne : (j * a) % 5 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hmod_lt : (j * a) % 5 < 5 := Nat.mod_lt _ (by decide)
  have hdiv : j * a = 5 * ((j * a) / 5) + (j * a) % 5 := (Nat.div_add_mod (j * a) 5).symm
  have hcast : ((j * a : ℕ) : ℝ) / 5 =
      (((j * a) % 5 : ℕ) : ℝ) / 5 + ((((j * a) / 5 : ℕ) : ℤ) : ℝ) := by
    have hc : ((j * a : ℕ) : ℝ) = 5 * (((j * a) / 5 : ℕ) : ℝ) + (((j * a) % 5 : ℕ) : ℝ) := by
      exact_mod_cast hdiv
    rw [hc, Int.cast_natCast]
    ring
  rw [hcast, dist1_add_int]
  have h1 : (1 : ℝ) / 5 ≤ (((j * a) % 5 : ℕ) : ℝ) / 5 := by
    have : (1 : ℝ) ≤ (((j * a) % 5 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ (j * a) % 5)
    linarith
  have h2 : (((j * a) % 5 : ℕ) : ℝ) / 5 ≤ 1 - (1 : ℝ) / 5 := by
    have : (((j * a) % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast (by omega : (j * a) % 5 ≤ 4)
    linarith
  exact dist1_ge_of_mem_Icc (by norm_num) h1 h2

private theorem dist1_mul_div_mod_eq {k a M : ℕ} (hM : 0 < M) :
    dist1 ((k : ℝ) * (a : ℝ) / (M : ℝ)) = dist1 (((k % M : ℕ) : ℝ) * (a : ℝ) / (M : ℝ)) := by
  have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hdiv : k = M * (k / M) + k % M := (Nat.div_add_mod k M).symm
  have hcast : (k : ℝ) = (M : ℝ) * ((k / M : ℕ) : ℝ) + ((k % M : ℕ) : ℝ) := by exact_mod_cast hdiv
  have heq : (k : ℝ) * (a : ℝ) / (M : ℝ) =
      ((k % M : ℕ) : ℝ) * (a : ℝ) / (M : ℝ) + ((((k / M) * a : ℕ) : ℤ) : ℝ) := by
    rw [hcast, Int.cast_natCast]
    push_cast
    field_simp [hMne]
    ring
  rw [heq, dist1_add_int]

private theorem dist1_div_eq_sub_mod {d s r : ℕ} (hd : 0 < d) (hs : s ≤ d) :
    dist1 ((r : ℝ) * ((d - s : ℕ) : ℝ) / (d : ℝ)) = dist1 ((r : ℝ) * (s : ℝ) / (d : ℝ)) := by
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  have heq : (r : ℝ) * ((d - s : ℕ) : ℝ) / (d : ℝ) =
      -((r : ℝ) * (s : ℝ) / (d : ℝ)) + ((r : ℤ) : ℝ) := by
    rw [Nat.cast_sub hs, Int.cast_natCast]
    field_simp [hdne]
    ring
  rw [heq, dist1_add_int, dist1_neg]

private theorem dist1_ge_fifth_of_nat_bounds {num den : ℕ} (hden : 0 < den)
    (h1 : den ≤ 5 * num) (h2 : 5 * num ≤ 4 * den) :
    (1 : ℝ) / 5 ≤ dist1 ((num : ℝ) / (den : ℝ)) := by
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  have h1R : (den : ℝ) ≤ 5 * (num : ℝ) := by exact_mod_cast h1
  have h2R : 5 * (num : ℝ) ≤ 4 * (den : ℝ) := by exact_mod_cast h2
  apply dist1_ge_of_mem_Icc (by norm_num)
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 5) hdenR]; linarith
  · have h15 : (1 : ℝ) - 1 / 5 = 4 / 5 := by norm_num
    rw [h15, div_le_div_iff₀ hdenR (by norm_num : (0 : ℝ) < 5)]; linarith

private theorem dvd_of_forall_dist1_div_lt_fifth {d a : ℕ} (hd : 0 < d)
    (h : ∀ r : ℕ, dist1 ((r : ℝ) * (a : ℝ) / (d : ℝ)) < 1 / 5) : d ∣ a := by
  by_contra hnd
  have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  set s : ℕ := a % d
  have hs_pos : 0 < s := Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)
  have hs_lt : s < d := Nat.mod_lt a hd
  have hs_dist : ∀ r : ℕ, dist1 ((r : ℝ) * (s : ℝ) / (d : ℝ)) =
      dist1 ((r : ℝ) * (a : ℝ) / (d : ℝ)) := by
    intro r
    have hdiv : a = d * (a / d) + s := (Nat.div_add_mod a d).symm
    have hcast : (a : ℝ) = (d : ℝ) * ((a / d : ℕ) : ℝ) + (s : ℝ) := by exact_mod_cast hdiv
    have heq : (r : ℝ) * (a : ℝ) / (d : ℝ) =
        (r : ℝ) * (s : ℝ) / (d : ℝ) + ((((r * (a / d) : ℕ)) : ℤ) : ℝ) := by
      rw [hcast, Int.cast_natCast]
      push_cast
      field_simp [hdne]
      ring
    rw [heq, dist1_add_int]
  set s₀ : ℕ := min s (d - s)
  have hs₀_pos : 0 < s₀ := by omega
  have hs₀_le : 2 * s₀ ≤ d := by omega
  have hs₀_lt : ∀ r : ℕ, dist1 ((r : ℝ) * (s₀ : ℝ) / (d : ℝ)) < 1 / 5 := by
    intro r
    dsimp only [s₀]
    by_cases hmin : s ≤ d - s
    · rw [min_eq_left hmin, hs_dist]; exact h r
    · rw [min_eq_right (le_of_not_ge hmin), dist1_div_eq_sub_mod hd hs_lt.le, hs_dist]; exact h r
  by_cases hle5 : d ≤ 5 * s₀
  · have hge := dist1_ge_fifth_of_nat_bounds hd hle5 (by omega : 5 * s₀ ≤ 4 * d)
    have h1 := hs₀_lt 1
    rw [Nat.cast_one, one_mul] at h1
    linarith
  · have hlt5 : 5 * s₀ < d := not_le.mp hle5
    set r : ℕ := ceilDiv d (5 * s₀)
    have hlo : d ≤ 5 * s₀ * r := le_mul_ceilDiv d (5 * s₀) (by omega)
    have hhi : 5 * s₀ * r < d + 5 * s₀ := mul_ceilDiv_lt d (5 * s₀) (by omega)
    have hlo' : d ≤ 5 * (r * s₀) := by
      rw [show 5 * (r * s₀) = 5 * s₀ * r by ring]; exact hlo
    have hhi' : 5 * (r * s₀) ≤ 4 * d := by
      have hcomm : 5 * (r * s₀) = 5 * s₀ * r := by ring
      omega
    have hge := dist1_ge_fifth_of_nat_bounds hd hlo' hhi'
    have hr_lt := hs₀_lt r
    rw [← Nat.cast_mul] at hr_lt
    linarith

private theorem exists_mul_mod_eq_one_lrc4 {x N : ℕ} (hcop : Nat.Coprime x N) (hN : 1 < N) :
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

/-! ### §2  Key modular lemma for Case 2 (`v_max` not divisible by `5`) -/

/-- The folded distances cannot all be ordered this way for two distinct residue classes. -/
private theorem coprime_ratio_bad_times_contra {M' v0' x' : ℕ}
    (hM'_ge6 : 6 ≤ M') (hM'_pos : 0 < M')
    (hv0'_pos : 0 < v0') (hv0'_lt : v0' < M') (hv0'_5 : 5 ∣ v0')
    (hx'_pos : 0 < x') (hx'_lt : x' < M') (hx'5 : ¬ 5 ∣ x')
    (hcop : Nat.Coprime x' M') (hsum_ne : v0' + x' ≠ M')
    (hbad_red : ∀ k : ℕ, dist1 ((k : ℝ) * (x' : ℝ) / (M' : ℝ)) < 1 / 5 →
      dist1 ((k : ℝ) * (v0' : ℝ) / (M' : ℝ)) < 1 / 5) : False := by
  -- Invert `x'` modulo `M'`
  obtain ⟨y, hy⟩ := exists_mul_mod_eq_one_lrc4 hcop (by omega : 1 < M')
  have hy_cop : Nat.Coprime y M' := by
    rw [Nat.coprime_comm]
    apply Nat.coprime_of_dvd
    intro p hp hpM hpy
    have h1 : p ∣ x' * y := dvd_mul_of_dvd_right hpy x'
    have hdiv : x' * y = M' * (x' * y / M') + (x' * y) % M' := (Nat.div_add_mod _ _).symm
    rw [hy] at hdiv
    have h2 : p ∣ M' * (x' * y / M') + 1 := by rwa [← hdiv]
    have h3 : p ∣ M' * (x' * y / M') := dvd_mul_of_dvd_left hpM _
    have h4 := (Nat.dvd_add_right h3).mp h2
    exact hp.not_dvd_one h4
  set c := (v0' * y) % M'
  have hc_lt : c < M' := Nat.mod_lt _ hM'_pos
  have hc_pos : 0 < c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    have hM'dvd : M' ∣ v0' * y := Nat.dvd_of_mod_eq_zero hc0
    have hM'v0 : M' ∣ v0' := hy_cop.symm.dvd_of_dvd_mul_right hM'dvd
    have := Nat.le_of_dvd hv0'_pos hM'v0
    omega
  set c₀ := min c (M' - c)
  have hc₀_pos : 0 < c₀ := by omega
  have hc₀_le : 2 * c₀ ≤ M' := by omega
  have hdist_mod : ∀ a b : ℕ,
      dist1 ((a : ℝ) * (b : ℝ) / (M' : ℝ)) = dist1 ((((a * b) % M' : ℕ) : ℝ) / (M' : ℝ)) := by
    intro a b
    have hdiv : a * b = M' * ((a * b) / M') + (a * b) % M' := (Nat.div_add_mod _ _).symm
    have hM'ne : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'_pos.ne'
    have heq : (a : ℝ) * (b : ℝ) / (M' : ℝ) =
        ((((a * b) % M' : ℕ) : ℝ) / (M' : ℝ)) + ((((a * b) / M' : ℕ) : ℤ) : ℝ) := by
      have hc : ((a * b : ℕ) : ℝ) =
          (M' : ℝ) * (((a * b) / M' : ℕ) : ℝ) + (((a * b) % M' : ℕ) : ℝ) := by
        exact_mod_cast hdiv
      rw [← Nat.cast_mul, hc, Int.cast_natCast]
      field_simp [hM'ne]
      ring
    rw [heq, dist1_add_int]
  have hM'R : (0 : ℝ) < (M' : ℝ) := by exact_mod_cast hM'_pos
  have hyx_lt : dist1 ((y : ℝ) * (x' : ℝ) / (M' : ℝ)) < 1 / 5 := by
    rw [hdist_mod y x', mul_comm y x', hy, Nat.cast_one]
    have hle : dist1 (1 / (M' : ℝ)) ≤ |1 / (M' : ℝ) - ((0 : ℤ) : ℝ)| := dist1_le_abs_sub_int _ 0
    simp only [Int.cast_zero, sub_zero] at hle
    rw [abs_of_pos (div_pos one_pos hM'R)] at hle
    have h5lt : (5 : ℝ) < (M' : ℝ) := by exact_mod_cast (by omega : 5 < M')
    have h15 : 1 / (M' : ℝ) < 1 / 5 := by
      rw [div_lt_div_iff₀ hM'R (by norm_num : (0 : ℝ) < 5)]; linarith
    linarith
  have hyv0_lt := hbad_red y hyx_lt
  have hy_c₀_eq : ∀ r : ℕ, dist1 (((r * y : ℕ) : ℝ) * (v0' : ℝ) / (M' : ℝ)) =
      dist1 ((r : ℝ) * (c₀ : ℝ) / (M' : ℝ)) := by
    intro r
    have hmod_r : ((r * y * v0') % M' : ℕ) = (r * c) % M' := by
      have h1 : r * y * v0' = r * (v0' * y) := by ring
      rw [h1, Nat.mul_mod, Nat.mul_mod r c, show (v0' * y) % M' = c from rfl, Nat.mod_mod]
    rw [hdist_mod (r * y) v0', hmod_r, ← hdist_mod r c]
    dsimp only [c₀]
    by_cases hmin : c ≤ M' - c
    · rw [min_eq_left hmin]
    · rw [min_eq_right (le_of_not_ge hmin), dist1_div_eq_sub_mod hM'_pos hc_lt.le]
  have hc₀_5 : 5 * c₀ < M' := by
    by_contra hge
    have hge' : M' ≤ 5 * c₀ := not_lt.mp hge
    have h1 := hy_c₀_eq 1
    rw [one_mul, Nat.cast_one, one_mul] at h1
    have hdist_ge := dist1_ge_fifth_of_nat_bounds hM'_pos hge' (by omega : 5 * c₀ ≤ 4 * M')
    linarith [hyv0_lt, h1, hdist_ge]
  by_cases hc₀_ge2 : 2 ≤ c₀
  · set r : ℕ := ceilDiv M' (5 * c₀)
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      have hlo := le_mul_ceilDiv M' (5 * c₀) (by omega)
      change M' ≤ 5 * c₀ * r at hlo
      rw [hr0, mul_zero] at hlo
      omega
    have hlo : M' ≤ 5 * c₀ * r := le_mul_ceilDiv M' (5 * c₀) (by omega)
    have hhi : 5 * c₀ * r < M' + 5 * c₀ := mul_ceilDiv_lt M' (5 * c₀) (by omega)
    have hr5 : 5 * r < M' := by
      have h1 : 10 * r ≤ 5 * c₀ * r := by nlinarith only [hc₀_ge2]
      omega
    have hkx_lt : dist1 (((r * y : ℕ) : ℝ) * (x' : ℝ) / (M' : ℝ)) < 1 / 5 := by
      have hmod : (r * y * x') % M' = r := by
        have h1 : r * y * x' = r * (x' * y) := by ring
        rw [h1, Nat.mul_mod, hy, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]
      rw [hdist_mod (r * y) x', hmod]
      have hle : dist1 ((r : ℝ) / (M' : ℝ)) ≤ |(r : ℝ) / (M' : ℝ) - ((0 : ℤ) : ℝ)| :=
        dist1_le_abs_sub_int _ 0
      simp only [Int.cast_zero, sub_zero] at hle
      rw [abs_of_pos (div_pos (by exact_mod_cast hr_pos) hM'R)] at hle
      have hr5R : 5 * (r : ℝ) < (M' : ℝ) := by exact_mod_cast hr5
      have hr_lt : (r : ℝ) / (M' : ℝ) < 1 / 5 := by
        rw [div_lt_div_iff₀ hM'R (by norm_num : (0 : ℝ) < 5)]; linarith
      linarith
    have hkv0_lt := hbad_red (r * y) hkx_lt
    rw [hy_c₀_eq r] at hkv0_lt
    have hlo' : M' ≤ 5 * (r * c₀) := by
      rw [show 5 * (r * c₀) = 5 * c₀ * r by ring]; exact hlo
    have hhi' : 5 * (r * c₀) ≤ 4 * M' := by
      have h1 : 5 * (r * c₀) = 5 * c₀ * r := by ring
      linarith only [h1, hhi, hc₀_5]
    have hkv0_ge := dist1_ge_fifth_of_nat_bounds hM'_pos hlo' hhi'
    rw [← Nat.cast_mul] at hkv0_lt
    linarith
  · have hc₀_eq1 : c₀ = 1 := by omega
    have hc_cases : c = 1 ∨ c = M' - 1 := by omega
    rcases hc_cases with hc1 | hcm1
    · -- `v0' * y ≡ 1 ≡ x' * y (mod M')` implies `v0' = x'`
      have hdvd_diff : (M' : ℤ) ∣ ((v0' : ℤ) - (x' : ℤ)) * (y : ℤ) := by
        have h1 : ((v0' * y : ℕ) : ℤ) % (M' : ℤ) = 1 := by
          have : (v0' * y) % M' = 1 := hc1
          exact_mod_cast this
        have h2 : ((x' * y : ℕ) : ℤ) % (M' : ℤ) = 1 := by
          exact_mod_cast hy
        have hmod0 : (((v0' : ℤ) - (x' : ℤ)) * (y : ℤ)) % (M' : ℤ) = 0 := by
          have heq : ((v0' : ℤ) - (x' : ℤ)) * (y : ℤ) =
              ((v0' * y : ℕ) : ℤ) - ((x' * y : ℕ) : ℤ) := by push_cast; ring
          rw [heq, Int.sub_emod, h1, h2, sub_self, Int.zero_emod]
        exact Int.dvd_of_emod_eq_zero hmod0
      have hy_iscop : IsCoprime (M' : ℤ) (y : ℤ) := (Nat.isCoprime_iff_coprime.mpr hy_cop).symm
      have hdvd_sub : (M' : ℤ) ∣ (v0' : ℤ) - (x' : ℤ) := hy_iscop.dvd_of_dvd_mul_right hdvd_diff
      have heqZ : (v0' : ℤ) = (x' : ℤ) := by
        obtain ⟨q, hq⟩ := hdvd_sub
        have hq0 : q = 0 := by nlinarith only [hq, hv0'_pos, hv0'_lt, hx'_pos, hx'_lt]
        rw [hq0, mul_zero] at hq
        omega
      have heq : v0' = x' := by exact_mod_cast heqZ
      rw [← heq] at hx'5
      exact hx'5 hv0'_5
    · -- `v0' * y ≡ M' - 1` and `x' * y ≡ 1` implies `M' ∣ v0' + x'`
      have hdvd_sum : M' ∣ (v0' + x') * y := by
        have hmod0 : ((v0' + x') * y) % M' = 0 := by
          have heq : (v0' + x') * y = v0' * y + x' * y := by ring
          rw [heq, Nat.add_mod, show (v0' * y) % M' = c from rfl, hcm1, hy,
            show M' - 1 + 1 = M' by omega, Nat.mod_self]
        exact Nat.dvd_of_mod_eq_zero hmod0
      have hdvd_vx : M' ∣ v0' + x' := hy_cop.symm.dvd_of_dvd_mul_right hdvd_sum
      obtain ⟨q, hq⟩ := hdvd_vx
      have hq1 : q = 1 := by nlinarith only [hq, hv0'_pos, hv0'_lt, hx'_pos, hx'_lt]
      have hsum' : v0' + x' = M' := by nlinarith only [hq, hq1]
      exact hsum_ne hsum'

private theorem exists_bad_k_good_v0 {M v0 x : ℕ}
    (hM : 6 ≤ M) (hM5 : ¬ 5 ∣ M)
    (hv0_pos : 0 < v0) (hv0_lt : v0 < M) (hv0_5 : 5 ∣ v0)
    (hx_pos : 0 < x) (hx_lt : x < M) (hx_5 : ¬ 5 ∣ x)
    (hne : x ≠ M - v0) :
    ∃ k : ℕ, k < M ∧
      (1 : ℝ) / 5 ≤ dist1 ((k : ℝ) * (v0 : ℝ) / (M : ℝ)) ∧
      dist1 ((k : ℝ) * (x : ℝ) / (M : ℝ)) < 1 / 5 := by
  by_contra hcon
  push Not at hcon
  have hMpos : 0 < M := by omega
  have hbad_all : ∀ k : ℕ, dist1 ((k : ℝ) * (x : ℝ) / (M : ℝ)) < 1 / 5 →
      dist1 ((k : ℝ) * (v0 : ℝ) / (M : ℝ)) < 1 / 5 := by
    intro k hk
    rw [dist1_mul_div_mod_eq hMpos] at hk ⊢
    by_contra hge
    have hge' : (1 : ℝ) / 5 ≤ dist1 (((k % M : ℕ) : ℝ) * (v0 : ℝ) / (M : ℝ)) := not_lt.mp hge
    have hk' := hcon (k % M) (Nat.mod_lt k hMpos) hge'
    linarith
  -- Factor out `d = gcd(x, M)`
  set d := Nat.gcd x M
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left M hx_pos
  have hdx : d ∣ x := Nat.gcd_dvd_left x M
  have hdM : d ∣ M := Nat.gcd_dvd_right x M
  set M' := M / d
  set x' := x / d
  have hdM_eq : d * M' = M := Nat.mul_div_cancel' hdM
  have hdx_eq : d * x' = x := Nat.mul_div_cancel' hdx
  have hM'_pos : 0 < M' := by
    rcases Nat.eq_zero_or_pos M' with h | h
    · rw [h, mul_zero] at hdM_eq; omega
    · exact h
  have hx'_pos : 0 < x' := by
    rcases Nat.eq_zero_or_pos x' with h | h
    · rw [h, mul_zero] at hdx_eq; omega
    · exact h
  have hx'_lt : x' < M' := by
    by_contra hge
    have : x ≥ M := by
      calc x = d * x' := hdx_eq.symm
        _ ≥ d * M' := Nat.mul_le_mul_left d (le_of_not_gt hge)
        _ = M := hdM_eq
    omega
  have hcop : Nat.Coprime x' M' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hd5 : ¬ 5 ∣ d := fun h => hM5 (dvd_trans h hdM)
  have hM'5 : ¬ 5 ∣ M' := fun h => hM5 (dvd_trans h (Nat.div_dvd_of_dvd hdM))
  have hx'5 : ¬ 5 ∣ x' := fun h => hx_5 (dvd_trans h (Nat.div_dvd_of_dvd hdx))
  -- Show `d ∣ v0` using multiples `k = r * M'`
  have hdv0 : d ∣ v0 := by
    apply dvd_of_forall_dist1_div_lt_fifth hd_pos
    intro r
    have hkx : dist1 (((r * M' : ℕ) : ℝ) * (x : ℝ) / (M : ℝ)) = 0 := by
      have heq : ((r * M' : ℕ) : ℝ) * (x : ℝ) / (M : ℝ) =
          (0 : ℝ) + (((r * x' : ℕ) : ℤ) : ℝ) := by
        rw [← hdM_eq, ← hdx_eq, Int.cast_natCast]
        push_cast
        have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have hM'ne : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'_pos.ne'
        field_simp [hdne, hM'ne]
        ring
      rw [heq, dist1_add_int]
      unfold dist1
      simp
    have hk := hbad_all (r * M') (by rw [hkx]; norm_num)
    have hkv : ((r * M' : ℕ) : ℝ) * (v0 : ℝ) / (M : ℝ) = (r : ℝ) * (v0 : ℝ) / (d : ℝ) := by
      rw [← hdM_eq]
      push_cast
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hM'ne : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'_pos.ne'
      field_simp [hdne, hM'ne]
    rwa [← hkv]
  set v0' := v0 / d
  have hdv0_eq : d * v0' = v0 := Nat.mul_div_cancel' hdv0
  have hv0'_pos : 0 < v0' := by
    rcases Nat.eq_zero_or_pos v0' with h | h
    · rw [h, mul_zero] at hdv0_eq; omega
    · exact h
  have hv0'_lt : v0' < M' := by
    by_contra hge
    have : v0 ≥ M := by
      calc v0 = d * v0' := hdv0_eq.symm
        _ ≥ d * M' := Nat.mul_le_mul_left d (le_of_not_gt hge)
        _ = M := hdM_eq
    omega
  have hv0'_5 : 5 ∣ v0' := by
    have hp : Nat.Prime 5 := by decide
    have h5mul : 5 ∣ d * v0' := by rwa [hdv0_eq]
    rcases hp.dvd_mul.mp h5mul with h | h
    · exact absurd h hd5
    · exact h
  -- Since `0 < v0'`, `5 ∣ v0'`, `v0' < M'`, `¬ 5 ∣ M'`, automatically `6 ≤ M'`!
  have hv0'_ge5 : 5 ≤ v0' := Nat.le_of_dvd hv0'_pos hv0'_5
  have hM'_ge6 : 6 ≤ M' := by
    by_contra hlt6
    have hM'eq : M' = 5 := by omega
    rw [hM'eq] at hM'5
    exact hM'5 (dvd_refl 5)
  have hbad_red : ∀ k : ℕ, dist1 ((k : ℝ) * (x' : ℝ) / (M' : ℝ)) < 1 / 5 →
      dist1 ((k : ℝ) * (v0' : ℝ) / (M' : ℝ)) < 1 / 5 := by
    intro k hk
    have h1 : (k : ℝ) * (x : ℝ) / (M : ℝ) = (k : ℝ) * (x' : ℝ) / (M' : ℝ) := by
      rw [← hdM_eq, ← hdx_eq]; push_cast
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hM'ne : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'_pos.ne'
      field_simp [hdne, hM'ne]
    have h2 : (k : ℝ) * (v0 : ℝ) / (M : ℝ) = (k : ℝ) * (v0' : ℝ) / (M' : ℝ) := by
      rw [← hdM_eq, ← hdv0_eq]; push_cast
      have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
      have hM'ne : (M' : ℝ) ≠ 0 := by exact_mod_cast hM'_pos.ne'
      field_simp [hdne, hM'ne]
    have hk' := hbad_all k (by rwa [h1])
    rwa [h2] at hk'
  refine coprime_ratio_bad_times_contra hM'_ge6 hM'_pos hv0'_pos hv0'_lt hv0'_5
    hx'_pos hx'_lt hx'5 hcop ?_ hbad_red
  intro hsum'
  have hx_eq : x = M - v0 := by
    have hsum : v0 + x = M := by
      calc v0 + x = d * v0' + d * x' := by rw [hdv0_eq, hdx_eq]
        _ = d * (v0' + x') := (mul_add _ _ _).symm
        _ = d * M' := by rw [hsum']
        _ = M := hdM_eq
    omega
  exact hne hx_eq
/-! ### §3  Case 1 (`5 ∣ v_max`) witnesses -/

private theorem lrc4_case1_add {v : Fin 4 → ℕ} (hv_pos : ∀ i, 0 < v i)
    {i₀ : Fin 4} (hv0_5 : 5 ∣ v i₀) (hmax : ∀ j, j ≠ i₀ → v j < v i₀)
    (num : ℕ)
    (hmod : ∀ j, j ≠ i₀ → 1 ≤ (num * v j) % 5 ∧ (num * v j) % 5 ≤ 3) :
    HasLR v := by
  set v0 := v i₀
  have hv0_pos : (0 : ℝ) < (v0 : ℝ) := by exact_mod_cast hv_pos i₀
  refine ⟨(num : ℝ) / 5 + 1 / (5 * (v0 : ℝ)), fun j => ?_⟩
  rw [show (1 : ℝ) / ((4 : ℕ) + 1) = 1 / 5 by norm_num]
  by_cases hj : j = i₀
  · subst hj
    obtain ⟨q, hq⟩ := hv0_5
    have hprod : ((num : ℝ) / 5 + 1 / (5 * (v0 : ℝ))) * (v0 : ℝ) =
        1 / 5 + (((num * q : ℕ) : ℤ) : ℝ) := by
      have hv0eq : v0 = 5 * q := hq
      have hne : (v0 : ℝ) ≠ 0 := hv0_pos.ne'
      calc ((num : ℝ) / 5 + 1 / (5 * (v0 : ℝ))) * (v0 : ℝ)
          = (num : ℝ) * (v0 : ℝ) / 5 + 1 / 5 := by field_simp [hne]
        _ = (num : ℝ) * (5 * (q : ℝ)) / 5 + 1 / 5 := by rw [hv0eq]; push_cast; rfl
        _ = 1 / 5 + (((num * q : ℕ) : ℤ) : ℝ) := by push_cast; ring
    rw [hprod, dist1_add_int]
    exact dist1_ge_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)
  · have hlt : v j < v0 := hmax j hj
    have hbounds := hmod j hj
    have hdiv : num * v j = 5 * ((num * v j) / 5) + (num * v j) % 5 :=
      (Nat.div_add_mod (num * v j) 5).symm
    have hcast : ((num * v j : ℕ) : ℝ) =
        5 * (((num * v j) / 5 : ℕ) : ℝ) + (((num * v j) % 5 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hprod : ((num : ℝ) / 5 + 1 / (5 * (v0 : ℝ))) * (v j : ℝ) =
        ((((num * v j) % 5 : ℕ) : ℝ) / 5 + (v j : ℝ) / (5 * (v0 : ℝ))) +
          ((((num * v j) / 5 : ℕ) : ℤ) : ℝ) := by
      have h1 : (num : ℝ) / 5 * (v j : ℝ) = ((num * v j : ℕ) : ℝ) / 5 := by
        push_cast; ring
      calc ((num : ℝ) / 5 + 1 / (5 * (v0 : ℝ))) * (v j : ℝ)
          = ((num * v j : ℕ) : ℝ) / 5 + (v j : ℝ) / (5 * (v0 : ℝ)) := by
              rw [add_mul, h1]; ring
        _ = (5 * (((num * v j) / 5 : ℕ) : ℝ) + (((num * v j) % 5 : ℕ) : ℝ)) / 5 +
              (v j : ℝ) / (5 * (v0 : ℝ)) := by rw [hcast]
        _ = ((((num * v j) % 5 : ℕ) : ℝ) / 5 + (v j : ℝ) / (5 * (v0 : ℝ))) +
              ((((num * v j) / 5 : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]; ring
    rw [hprod, dist1_add_int]
    have hm1 : (1 : ℝ) / 5 ≤ (((num * v j) % 5 : ℕ) : ℝ) / 5 := by
      have : (1 : ℝ) ≤ (((num * v j) % 5 : ℕ) : ℝ) := by exact_mod_cast hbounds.1
      linarith
    have hm2 : (((num * v j) % 5 : ℕ) : ℝ) / 5 ≤ 3 / 5 := by
      have : (((num * v j) % 5 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hbounds.2
      linarith
    have heps_pos : 0 < (v j : ℝ) / (5 * (v0 : ℝ)) := by
      have : (0 : ℝ) < (v j : ℝ) := by exact_mod_cast hv_pos j
      positivity
    have heps_le : (v j : ℝ) / (5 * (v0 : ℝ)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (v0 : ℝ)) (by norm_num : (0 : ℝ) < 5)]
      have : (v j : ℝ) ≤ (v0 : ℝ) := by exact_mod_cast hlt.le
      linarith
    exact dist1_ge_of_mem_Icc (by norm_num) (by linarith) (by linarith)

private theorem lrc4_case1_sub {v : Fin 4 → ℕ} (hv_pos : ∀ i, 0 < v i)
    {i₀ : Fin 4} (hv0_5 : 5 ∣ v i₀) (hmax : ∀ j, j ≠ i₀ → v j < v i₀)
    (num : ℕ)
    (hmod : ∀ j, j ≠ i₀ → 2 ≤ (num * v j) % 5 ∧ (num * v j) % 5 ≤ 4) :
    HasLR v := by
  set v0 := v i₀
  have hv0_pos : (0 : ℝ) < (v0 : ℝ) := by exact_mod_cast hv_pos i₀
  refine ⟨(num : ℝ) / 5 - 1 / (5 * (v0 : ℝ)), fun j => ?_⟩
  rw [show (1 : ℝ) / ((4 : ℕ) + 1) = 1 / 5 by norm_num]
  by_cases hj : j = i₀
  · subst hj
    obtain ⟨q, hq⟩ := hv0_5
    have hprod : ((num : ℝ) / 5 - 1 / (5 * (v0 : ℝ))) * (v0 : ℝ) =
        4 / 5 + ((((num * q : ℤ) - 1) : ℤ) : ℝ) := by
      have hv0eq : v0 = 5 * q := hq
      have hne : (v0 : ℝ) ≠ 0 := hv0_pos.ne'
      calc ((num : ℝ) / 5 - 1 / (5 * (v0 : ℝ))) * (v0 : ℝ)
          = (num : ℝ) * (v0 : ℝ) / 5 - 1 / 5 := by field_simp [hne]
        _ = (num : ℝ) * (5 * (q : ℝ)) / 5 - 1 / 5 := by rw [hv0eq]; push_cast; rfl
        _ = 4 / 5 + ((((num * q : ℤ) - 1) : ℤ) : ℝ) := by push_cast; ring
    rw [hprod, dist1_add_int]
    exact dist1_ge_of_mem_Icc (by norm_num) (by norm_num) (by norm_num)
  · have hlt : v j < v0 := hmax j hj
    have hbounds := hmod j hj
    have hdiv : num * v j = 5 * ((num * v j) / 5) + (num * v j) % 5 :=
      (Nat.div_add_mod (num * v j) 5).symm
    have hcast : ((num * v j : ℕ) : ℝ) =
        5 * (((num * v j) / 5 : ℕ) : ℝ) + (((num * v j) % 5 : ℕ) : ℝ) := by exact_mod_cast hdiv
    have hprod : ((num : ℝ) / 5 - 1 / (5 * (v0 : ℝ))) * (v j : ℝ) =
        ((((num * v j) % 5 : ℕ) : ℝ) / 5 - (v j : ℝ) / (5 * (v0 : ℝ))) +
          ((((num * v j) / 5 : ℕ) : ℤ) : ℝ) := by
      have h1 : (num : ℝ) / 5 * (v j : ℝ) = ((num * v j : ℕ) : ℝ) / 5 := by
        push_cast; ring
      calc ((num : ℝ) / 5 - 1 / (5 * (v0 : ℝ))) * (v j : ℝ)
          = ((num * v j : ℕ) : ℝ) / 5 - (v j : ℝ) / (5 * (v0 : ℝ)) := by
              rw [sub_mul, h1]; ring
        _ = (5 * (((num * v j) / 5 : ℕ) : ℝ) + (((num * v j) % 5 : ℕ) : ℝ)) / 5 -
              (v j : ℝ) / (5 * (v0 : ℝ)) := by rw [hcast]
        _ = ((((num * v j) % 5 : ℕ) : ℝ) / 5 - (v j : ℝ) / (5 * (v0 : ℝ))) +
              ((((num * v j) / 5 : ℕ) : ℤ) : ℝ) := by rw [Int.cast_natCast]; ring
    rw [hprod, dist1_add_int]
    have hm1 : (2 : ℝ) / 5 ≤ (((num * v j) % 5 : ℕ) : ℝ) / 5 := by
      have : (2 : ℝ) ≤ (((num * v j) % 5 : ℕ) : ℝ) := by exact_mod_cast hbounds.1
      linarith
    have hm2 : (((num * v j) % 5 : ℕ) : ℝ) / 5 ≤ 4 / 5 := by
      have : (((num * v j) % 5 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast hbounds.2
      linarith
    have heps_pos : 0 < (v j : ℝ) / (5 * (v0 : ℝ)) := by
      have : (0 : ℝ) < (v j : ℝ) := by exact_mod_cast hv_pos j
      positivity
    have heps_le : (v j : ℝ) / (5 * (v0 : ℝ)) ≤ 1 / 5 := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 5 * (v0 : ℝ)) (by norm_num : (0 : ℝ) < 5)]
      have : (v j : ℝ) ≤ (v0 : ℝ) := by exact_mod_cast hlt.le
      linarith
    exact dist1_ge_of_mem_Icc (by norm_num) (by linarith) (by linarith)

/-! ### §4  Main Theorem: `LRC 4`, `HypH 5`, and `hypH_of_ge5` -/

/-- If the unique speed divisible by five is strictly largest, a missing residue gives a witness. -/
private theorem lrc_four_largest_divisible {v : Fin 4 → ℕ} {i₀ : Fin 4}
    (hv : IsCounterexample v) (hi₀_5 : 5 ∣ v i₀)
    (hlt_v0 : ∀ j, j ≠ i₀ → v j < v i₀)
    (hnot5 : ∀ j, j ≠ i₀ → ¬ 5 ∣ v j) : False := by
  set S := (Finset.univ.erase i₀).image (fun j => v j % 5)
  have hS_card : S.card ≤ 3 := by
    calc S.card ≤ (Finset.univ.erase i₀ : Finset (Fin 4)).card := Finset.card_image_le
      _ = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
  have hmiss : (Finset.Icc 1 4 \ S).Nonempty := by
    rw [Finset.sdiff_nonempty]
    intro hsub
    have h1 := Finset.card_le_card hsub
    rw [show (Finset.Icc 1 4 : Finset ℕ).card = 4 by decide] at h1
    omega
  obtain ⟨r, hr⟩ := hmiss
  rw [Finset.mem_sdiff, Finset.mem_Icc] at hr
  obtain ⟨⟨hr1, hr4⟩, hrS⟩ := hr
  have hne_r : ∀ j, j ≠ i₀ → v j % 5 ≠ r := by
    intro j hj hEq
    exact hrS (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩, hEq⟩)
  have hnz : ∀ j, j ≠ i₀ → 1 ≤ v j % 5 ∧ v j % 5 ≤ 4 := by
    intro j hj
    have hnd := hnot5 j hj
    have hne0 : v j % 5 ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
    have hlt5 : v j % 5 < 5 := Nat.mod_lt _ (by decide)
    omega
  apply hv.2
  interval_cases r
  · -- `r = 1` missing -> `t = 1/5 - 1/(5*v0)`
    refine lrc4_case1_sub hv.1 hi₀_5 hlt_v0 1 fun j hj => ?_
    have hb := hnz j hj
    have hnr := hne_r j hj
    rw [one_mul]
    omega
  · -- `r = 2` missing -> `t = 2/5 + 1/(5*v0)`
    refine lrc4_case1_add hv.1 hi₀_5 hlt_v0 2 fun j hj => ?_
    have hb := hnz j hj
    have hnr := hne_r j hj
    rw [Nat.mul_mod, show 2 % 5 = 2 by decide]
    have hmod5 : v j % 5 = 1 ∨ v j % 5 = 3 ∨ v j % 5 = 4 := by omega
    rcases hmod5 with h | h | h <;> rw [h] <;> decide
  · -- `r = 3` missing -> `t = 2/5 - 1/(5*v0)`
    refine lrc4_case1_sub hv.1 hi₀_5 hlt_v0 2 fun j hj => ?_
    have hb := hnz j hj
    have hnr := hne_r j hj
    rw [Nat.mul_mod, show 2 % 5 = 2 by decide]
    have hmod5 : v j % 5 = 1 ∨ v j % 5 = 2 ∨ v j % 5 = 4 := by omega
    rcases hmod5 with h | h | h <;> rw [h] <;> decide
  · -- `r = 4` missing -> `t = 1/5 + 1/(5*v0)`
    refine lrc4_case1_add hv.1 hi₀_5 hlt_v0 1 fun j hj => ?_
    have hb := hnz j hj
    have hnr := hne_r j hj
    rw [one_mul]
    omega

/-- **`LRC 4` (5 runners):** every 4 distinct positive integer speeds satisfy the Lonely Runner
property with gap `≥ 1 / 5`, proved unconditionally from `hypH_four`. -/
theorem lrc_four : LRC 4 := by
  apply lrc_of_no_primitive_counterexample 4
  intro v hv hprim
  have hinj : Function.Injective v := injective_of_counterexample hypH_four hv
  -- Step 1: By `d = 5`, at least one coordinate is divisible by 5 (`exists_dvd_of_counterexample`),
  -- The cost bound gives three speeds coprime to 5, so exactly one is divisible by 5.
  obtain ⟨i₀, hi₀_5⟩ :=
    exists_dvd_of_counterexample hv (by decide : 2 ≤ 5) (by decide : 5 ≤ 4 + 1)
  have hcost5 := sum_cost_ge_of_counterexample hypH_four hv hprim (by decide : 2 ≤ 5)
  have hcost_eq2 : ∀ i ∈ Finset.univ.filter (fun i : Fin 4 => ¬ 5 ∣ v i), cost 4 5 (v i) = 2 := by
    intro i hi
    have hnd : ¬ 5 ∣ v i := (Finset.mem_filter.mp hi).2
    have hcop : Nat.gcd (v i) 5 = 1 :=
      ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd).symm
    unfold cost ceilDiv
    rw [hcop]
  rw [Finset.sum_congr rfl hcost_eq2, Finset.sum_const, smul_eq_mul] at hcost5
  have hnot5_card : 3 ≤ (Finset.univ.filter (fun i : Fin 4 => ¬ 5 ∣ v i)).card := by omega
  have hnot5 : ∀ j : Fin 4, j ≠ i₀ → ¬ 5 ∣ v j := by
    intro j hj h5j
    have hsub : Finset.univ.filter (fun i : Fin 4 => ¬ 5 ∣ v i) ⊆
        (Finset.univ.erase i₀).erase j := by
      intro i hi
      have hnd := (Finset.mem_filter.mp hi).2
      refine Finset.mem_erase.mpr ⟨fun hij => hnd (hij ▸ h5j),
        Finset.mem_erase.mpr ⟨fun hii0 => hnd (hii0 ▸ hi₀_5), Finset.mem_univ i⟩⟩
    have hle := Finset.card_le_card hsub
    have hcard_er : ((Finset.univ.erase i₀).erase j : Finset (Fin 4)).card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    omega
  -- Step 2: Pick maximal speed `k_max`
  obtain ⟨k_max, _, hk_max⟩ :=
    (Finset.univ : Finset (Fin 4)).exists_max_image v ⟨i₀, Finset.mem_univ i₀⟩
  have hle_max : ∀ j : Fin 4, v j ≤ v k_max := fun j => hk_max j (Finset.mem_univ j)
  by_cases hcase : k_max = i₀
  · -- Case 1: `v i₀` is the maximum speed (`5 ∣ v_max`).
    have hlt_v0 : ∀ j, j ≠ i₀ → v j < v i₀ := by
      intro j hj
      have hle : v j ≤ v i₀ := hcase ▸ hle_max j
      have hne : v j ≠ v i₀ := fun h => hj (hinj h)
      omega
    exact lrc_four_largest_divisible hv hi₀_5 hlt_v0 hnot5
  · -- Case 2: `k_max ≠ i₀`, so `M := v k_max` is not divisible by 5 and `v i₀ < M`.
    set M := v k_max
    have hM5 : ¬ 5 ∣ M := hnot5 k_max hcase
    have hv0_lt_M : v i₀ < M := by
      have hle : v i₀ ≤ M := hle_max i₀
      have hne : v i₀ ≠ M := fun h => hcase (hinj h).symm
      omega
    have hv0_ge5 : 5 ≤ v i₀ := Nat.le_of_dvd (hv.1 i₀) hi₀_5
    have hM_ge6 : 6 ≤ M := by omega
    -- Extract the remaining two indices `i₁, i₂`
    set rest := (Finset.univ.erase i₀).erase k_max
    have hrest_card : rest.card = 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hcase, Finset.mem_univ k_max⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    obtain ⟨i₁, i₂, hi12, hrest_eq⟩ := Finset.card_eq_two.mp hrest_card
    have hi1_mem : i₁ ∈ rest := hrest_eq ▸ Finset.mem_insert_self i₁ {i₂}
    have hi2_mem : i₂ ∈ rest := hrest_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    have hmem_props : ∀ i ∈ rest, i ≠ i₀ ∧ i ≠ k_max := by
      intro i hi
      rw [Finset.mem_erase, Finset.mem_erase] at hi
      exact ⟨hi.2.1, hi.1⟩
    have hi1_ne0 : i₁ ≠ i₀ := (hmem_props i₁ hi1_mem).1
    have hi1_neM : i₁ ≠ k_max := (hmem_props i₁ hi1_mem).2
    have hi2_ne0 : i₂ ≠ i₀ := (hmem_props i₂ hi2_mem).1
    have hi2_neM : i₂ ≠ k_max := (hmem_props i₂ hi2_mem).2
    have hcover : ∀ i : Fin 4, i = i₀ ∨ i = k_max ∨ i = i₁ ∨ i = i₂ := by
      intro i
      by_cases h0 : i = i₀
      · exact Or.inl h0
      · by_cases hM : i = k_max
        · exact Or.inr (Or.inl hM)
        · have hirest : i ∈ rest :=
            Finset.mem_erase.mpr ⟨hM, Finset.mem_erase.mpr ⟨h0, Finset.mem_univ i⟩⟩
          rw [hrest_eq, Finset.mem_insert, Finset.mem_singleton] at hirest
          rcases hirest with rfl | rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr rfl))
    -- Pick `ix ∈ {i₁, i₂}` with `v ix ≠ M - v i₀`
    have hdiff_ne : v i₁ ≠ M - v i₀ ∨ v i₂ ≠ M - v i₀ := by
      by_contra hboth
      push Not at hboth
      exact hi12 (hinj (hboth.1.trans hboth.2.symm))
    have hex_pair : ∃ ix iy : Fin 4,
        ix ≠ i₀ ∧ ix ≠ k_max ∧ iy ≠ i₀ ∧ iy ≠ k_max ∧ v ix ≠ M - v i₀ ∧
        (∀ i : Fin 4, i = i₀ ∨ i = k_max ∨ i = ix ∨ i = iy) := by
      rcases hdiff_ne with h1 | h2
      · exact ⟨i₁, i₂, hi1_ne0, hi1_neM, hi2_ne0, hi2_neM, h1, hcover⟩
      · refine ⟨i₂, i₁, hi2_ne0, hi2_neM, hi1_ne0, hi1_neM, h2, fun i => ?_⟩
        rcases hcover i with hi | hi | hi | hi <;> simp [hi]
    obtain ⟨ix, iy, hix0, hixM, hiy0, hiyM, hix_ne, hcover_xy⟩ := hex_pair
    have hix_lt : v ix < M := by
      have hle := hle_max ix
      have hne : v ix ≠ M := fun h => hixM (hinj h)
      omega
    obtain ⟨k, _, hk_v0, hk_x⟩ :=
      exists_bad_k_good_v0 hM_ge6 hM5 (hv.1 i₀) hv0_lt_M hi₀_5 (hv.1 ix) hix_lt
        (hnot5 ix hix0) hix_ne
    -- Count bad shifts among `{1, 2, 3, 4}` for `v ix` and `v iy`
    set αx : ℝ := (k : ℝ) * (v ix : ℝ) / (M : ℝ)
    set αy : ℝ := (k : ℝ) * (v iy : ℝ) / (M : ℝ)
    set Bx := (badShifts 4 5 αx (v ix)).erase 0
    set By := badShifts 4 5 αy (v iy)
    have h0_mem_Bx : 0 ∈ badShifts 4 5 αx (v ix) := by
      rw [mem_badShifts]
      refine ⟨by decide, ?_⟩
      have h41 : (1 : ℝ) / (((4 : ℕ) : ℝ) + 1) = 1 / 5 := by norm_num
      rw [h41]
      simpa [αx] using hk_x
    have hcost_x : cost 4 5 (v ix) = 2 := by
      have hcop : Nat.gcd (v ix) 5 = 1 :=
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (hnot5 ix hix0)).symm
      unfold cost ceilDiv; rw [hcop]
    have hcost_y : cost 4 5 (v iy) = 2 := by
      have hcop : Nat.gcd (v iy) 5 = 1 :=
        ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (hnot5 iy hiy0)).symm
      unfold cost ceilDiv; rw [hcop]
    have hBx_card : Bx.card ≤ 1 := by
      have hle : (badShifts 4 5 αx (v ix)).card ≤ 2 :=
        (card_badShifts_le 4 5 (v ix) (by decide) αx).trans hcost_x.le
      dsimp only [Bx]
      rw [Finset.card_erase_of_mem h0_mem_Bx]
      omega
    have hBy_card : By.card ≤ 2 :=
      (card_badShifts_le 4 5 (v iy) (by decide) αy).trans hcost_y.le
    have hgood_shift : ∃ j ∈ Finset.Icc 1 4, j ∉ Bx ∧ j ∉ By := by
      have hne : (Finset.Icc 1 4 \ (Bx ∪ By)).Nonempty := by
        rw [Finset.sdiff_nonempty]
        intro hsub
        have h1 := Finset.card_le_card hsub
        have h2 : (Bx ∪ By).card ≤ Bx.card + By.card := Finset.card_union_le Bx By
        rw [show (Finset.Icc 1 4 : Finset ℕ).card = 4 by decide] at h1
        omega
      obtain ⟨j, hj⟩ := hne
      rw [Finset.mem_sdiff, Finset.mem_union] at hj
      exact ⟨j, hj.1, fun h => hj.2 (Or.inl h), fun h => hj.2 (Or.inr h)⟩
    obtain ⟨j, hj14, hjBx, hjBy⟩ := hgood_shift
    rw [Finset.mem_Icc] at hj14
    have hj_ne0 : j ≠ 0 := by omega
    have hj_lt5 : j < 5 := by omega
    have hj_not_x : j ∉ badShifts 4 5 αx (v ix) := fun h =>
      hjBx (Finset.mem_erase.mpr ⟨hj_ne0, h⟩)
    -- `t = k / M + j / 5` works for all 4 coordinates!
    apply hv.2
    refine ⟨(k : ℝ) / (M : ℝ) + (j : ℝ) / 5, fun i => ?_⟩
    rw [show (1 : ℝ) / ((4 : ℕ) + 1) = 1 / 5 by norm_num]
    rcases hcover_xy i with hi | hi | hi | hi
    · rw [hi]
      obtain ⟨q, hq⟩ := hi₀_5
      have heq : ((k : ℝ) / (M : ℝ) + (j : ℝ) / 5) * (v i₀ : ℝ) =
          (k : ℝ) * (v i₀ : ℝ) / (M : ℝ) + (((j * q : ℕ) : ℤ) : ℝ) := by
        have hv0eq : v i₀ = 5 * q := hq
        calc ((k : ℝ) / (M : ℝ) + (j : ℝ) / 5) * (v i₀ : ℝ)
            = (k : ℝ) * (v i₀ : ℝ) / (M : ℝ) + (j : ℝ) * (v i₀ : ℝ) / 5 := by ring
          _ = (k : ℝ) * (v i₀ : ℝ) / (M : ℝ) + (j : ℝ) * (5 * (q : ℝ)) / 5 := by
                rw [hv0eq]; push_cast; rfl
          _ = (k : ℝ) * (v i₀ : ℝ) / (M : ℝ) + (((j * q : ℕ) : ℤ) : ℝ) := by
                push_cast; ring
      rw [heq, dist1_add_int]
      exact hk_v0
    · rw [hi]
      have hMne : (M : ℝ) ≠ 0 := by exact_mod_cast (by omega : M ≠ 0)
      have heq : ((k : ℝ) / (M : ℝ) + (j : ℝ) / 5) * (M : ℝ) =
          ((j * M : ℕ) : ℝ) / 5 + ((k : ℤ) : ℝ) := by
        calc ((k : ℝ) / (M : ℝ) + (j : ℝ) / 5) * (M : ℝ)
            = (k : ℝ) / (M : ℝ) * (M : ℝ) + (j : ℝ) * (M : ℝ) / 5 := by ring
          _ = ((j * M : ℕ) : ℝ) / 5 + ((k : ℤ) : ℝ) := by
                rw [div_mul_cancel₀ _ hMne]; push_cast; ring
      rw [heq, dist1_add_int]
      exact dist1_div_five_of_not_dvd hM5 hj14.1 hj14.2
    · rw [hi]
      have hge : ¬ dist1 (αx + (j : ℝ) * (v ix : ℝ) / ((5 : ℕ) : ℝ)) < 1 / ((4 : ℝ) + 1) :=
        fun h => hj_not_x (mem_badShifts.mpr ⟨hj_lt5, h⟩)
      have hge' : (1 : ℝ) / 5 ≤ dist1 (αx + (j : ℝ) * (v ix : ℝ) / 5) := by
        have h41 : (1 : ℝ) / ((4 : ℝ) + 1) = 1 / 5 := by norm_num
        have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
        rw [h41, h5] at hge
        exact not_lt.mp hge
      have heq : ((k : ℝ) / (M : ℝ) + (j : ℝ) / 5) * (v ix : ℝ) =
          αx + (j : ℝ) * (v ix : ℝ) / 5 := by
        dsimp only [αx]; ring
      rwa [heq]
    · rw [hi]
      have hge : ¬ dist1 (αy + (j : ℝ) * (v iy : ℝ) / ((5 : ℕ) : ℝ)) < 1 / ((4 : ℝ) + 1) :=
        fun h => hjBy (mem_badShifts.mpr ⟨hj_lt5, h⟩)
      have hge' : (1 : ℝ) / 5 ≤ dist1 (αy + (j : ℝ) * (v iy : ℝ) / 5) := by
        have h41 : (1 : ℝ) / ((4 : ℝ) + 1) = 1 / 5 := by norm_num
        have h5 : ((5 : ℕ) : ℝ) = 5 := by norm_num
        rw [h41, h5] at hge
        exact not_lt.mp hge
      have heq : ((k : ℝ) / (M : ℝ) + (j : ℝ) / 5) * (v iy : ℝ) =
          αy + (j : ℝ) * (v iy : ℝ) / 5 := by
        dsimp only [αy]; ring
      rwa [heq]

/-- **`HypH 5`:** `LRC m` holds unconditionally for all `m < 5` (`m = 0, 1, 2, 3, 4`). -/
theorem hypH_five : HypH 5 := by
  intro m hm
  interval_cases m
  · exact lrc_zero
  · exact lrc_one
  · exact lrc_two
  · exact lrc_three
  · exact lrc_four

/-- Reduces `HypH K` to `5 ≤ m < K`. -/
theorem hypH_of_ge5 {K : ℕ} (h : ∀ m, 5 ≤ m → m < K → LRC m) : HypH K := by
  intro m hm
  by_cases h5 : m < 5
  · exact hypH_five m h5
  · exact h m (not_lt.mp h5) hm

end LonelyRunner
