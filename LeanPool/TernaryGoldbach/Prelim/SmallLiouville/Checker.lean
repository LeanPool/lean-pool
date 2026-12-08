/-
Copyright (c) 2026 Charlie Reams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Charlie Reams
-/
-- Modified for the Lean Pool port of calr3/ternary-goldbach.
module

public import LeanPool.TernaryGoldbach.Prelim.SmallPsi
public import LeanPool.TernaryGoldbach.Prelim.Liouville

/-!
# `|∑_{n ≤ k} λ(n)/n| log(k + 1) ≤ 0.99` for `1 ≤ k ≤ 10⁵`, checked by the kernel

`λ(n) = (−1)^{Ω(n)}`, with `Ω(n)` computed by trial division (`omTD`, proved correct). The kernel
  walks
`n = 1, …, 10⁵` keeping `P(k) = ∑_{n ≤ k, λ(n) = 1} ⌊10¹²/n⌋` and `Q(k)` (the same for `λ(n) = −1`),
so that `|10¹² ∑_{n ≤ k} λ(n)/n − (P(k) − Q(k))| ≤ k`, and checks
`100 (|P(k) − Q(k)| + k) u ≤ 99·10¹⁸` at every `k`, where `log(k + 1) < u/10⁶` on the chunk
  (`chkStep`).
The state `(P, Q)` is certified at the 105 chunk boundaries.
-/

@[expose] public section

open Finset ArithmeticFunction

namespace TernaryGoldbach.Prelim.SmallLiou

open TernaryGoldbach.Prelim (lam)
open TernaryGoldbach.Prelim.Small (chkStep log_lt_of_chk)

/-! ### `Ω` by trial division -/

/-- `Ω(m)` by trial division from `d` (`d = 2` or odd), or `none` when out of fuel. -/
def omTD : ℕ → ℕ → ℕ → Option ℕ
  | 0, _, _ => none
  | f + 1, m, d =>
    if m < 2 then some 0
    else if m < d * d then some 1
    else if m % d = 0 then (omTD f (m / d) d).map (· + 1)
    else omTD f m (if d = 2 then 3 else d + 2)

theorem omTD_spec : ∀ (f m d k : ℕ), 2 ≤ d → (d = 2 ∨ d % 2 = 1) →
    (∀ p, p.Prime → p ∣ m → d ≤ p) → omTD f m d = some k → cardFactors m = k := by
  intro f
  induction f with
  | zero => intro m d k _ _ _ h; simp [omTD] at h
  | succ f ih =>
    intro m d k hd hodd hinv h
    rw [omTD] at h
    split_ifs at h with h1 h2 h3 h4
    · cases h
      interval_cases m <;> simp
    · cases h
      have hm2 : 2 ≤ m := by omega
      have hp : m.Prime := by
        by_contra hnp
        have hmf := Nat.minFac_prime (show m ≠ 1 by omega)
        have hle := hinv _ hmf (Nat.minFac_dvd m)
        have hsq := Nat.minFac_sq_le_self (by omega) hnp
        have : d * d ≤ m.minFac ^ 2 := by rw [sq]; exact Nat.mul_le_mul hle hle
        omega
      exact cardFactors_apply_prime hp
    · obtain ⟨k', hk', rfl⟩ := Option.map_eq_some_iff.1 h
      have hdm : d ∣ m := Nat.dvd_of_mod_eq_zero h3
      have hdp : d.Prime := by
        rw [Nat.prime_def_minFac]
        refine ⟨hd, ?_⟩
        have hmf := Nat.minFac_prime (show d ≠ 1 by omega)
        have h1' := hinv _ hmf ((Nat.minFac_dvd d).trans hdm)
        have h2' := Nat.minFac_le (show 0 < d by omega)
        omega
      have hq : m / d ≠ 0 := by
        have := Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega : 0 < d); omega
      have ih' := ih (m / d) d k' hd hodd (fun p hp hpd => hinv p hp (hpd.trans (Nat.div_dvd_of_dvd
        hdm))) hk'
      rw [← Nat.mul_div_cancel' hdm, cardFactors_mul (by omega) hq, cardFactors_apply_prime hdp,
        ih']
      ring
    · refine ih m 3 k (by norm_num) (by norm_num) ?_ h
      intro p hp hpm
      have hdp := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      omega
    · have h5 : d % 2 = 1 := by
        rcases hodd with h5 | h5
        · exact absurd h5 h4
        · exact h5
      refine ih m (d + 2) k (by omega) (Or.inr (by omega)) ?_ h
      intro p hp hpm
      have hdp := hinv p hp hpm
      have hne : p ≠ d := fun e => h3 (Nat.mod_eq_zero_of_dvd (e ▸ hpm))
      by_contra hlt
      have hp1 : p = d + 1 := by omega
      have hev : 2 ∣ p := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).1 hev
      omega

/-- `λ(n) = 1` (`true`) or `−1` (`false`), by trial division. -/
def lamB (n : ℕ) : Option Bool := (omTD (n + 1) n 2).map (fun k => k % 2 == 0)

theorem lamB_spec {n : ℕ} (hn : 1 ≤ n) {b : Bool} (h : lamB n = some b) :
    lam n = if b then 1 else -1 := by
  obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
  have hΩ := omTD_spec _ n 2 k le_rfl (Or.inl rfl) (fun p hp _ => hp.two_le) hk
  have e : lam n = ((-1 : ℤ) ^ k : ℤ) := by
    rw [lam, intCoe_apply, liouville_apply (by omega), hΩ]
  rw [e]
  rcases Nat.even_or_odd k with he | ho
  · have : k % 2 = 0 := Nat.even_iff.1 he
    simp [this, he.neg_one_pow]
  · have : k % 2 = 1 := Nat.odd_iff.1 ho
    simp [this, ho.neg_one_pow]

theorem lam_eq_or {n : ℕ} (hn : 1 ≤ n) : lam n = 1 ∨ lam n = -1 := by
  rw [lam, intCoe_apply, liouville_apply (by omega)]
  rcases neg_one_pow_eq_or ℤ (cardFactors n) with h | h <;> simp [h]

/-! ### The walk -/

/-- `P(k) = ∑_{n ≤ k, λ(n) = 1} ⌊10¹²/n⌋`. -/
noncomputable def Pt (k : ℕ) : ℕ := ∑ m ∈ Icc 1 k, if lam m = 1 then 1000000000000 / m else 0

/-- `Q(k) = ∑_{n ≤ k, λ(n) ≠ 1} ⌊10¹²/n⌋`. -/
noncomputable def Qt (k : ℕ) : ℕ := ∑ m ∈ Icc 1 k, if lam m = 1 then 0 else 1000000000000 / m

theorem Pt_succ (k : ℕ) : Pt (k + 1) = Pt k + if lam (k + 1) = 1 then 1000000000000 / (k + 1) else 0
  := by
  rw [Pt, Pt, sum_Icc_succ_top (by omega)]

theorem Qt_succ (k : ℕ) : Qt (k + 1) = Qt k + if lam (k + 1) = 1 then 0 else 1000000000000 / (k + 1)
  := by
  rw [Qt, Qt, sum_Icc_succ_top (by omega)]

/-- Processes `n + 1, …, n + len` from the state `(P, Q)` at `n`, checking each `k`. -/
def walk (u : ℕ) : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ)
  | _, P, Q, 0 => some (P, Q)
  | n, P, Q, len + 1 =>
    match lamB (n + 1) with
    | none => none
    | some b =>
      if 100 * (((if b then P + 1000000000000 / (n + 1) else P) - (if b then Q else Q +
        1000000000000 / (n + 1))) +
          ((if b then Q else Q + 1000000000000 / (n + 1)) - (if b then P + 1000000000000 / (n + 1)
            else P)) +
          (n + 1)) * u ≤ 99 * 10 ^ 18 then
        walk u (n + 1) (if b then P + 1000000000000 / (n + 1) else P)
          (if b then Q else Q + 1000000000000 / (n + 1)) len
      else none

theorem walk_spec (u : ℕ) : ∀ (len n : ℕ) (r : ℕ × ℕ), walk u n (Pt n) (Qt n) len = some r →
    r = (Pt (n + len), Qt (n + len)) ∧ ∀ k, n < k → k ≤ n + len →
      100 * ((Pt k - Qt k) + (Qt k - Pt k) + k) * u ≤ 99 * 10 ^ 18 := by
  intro len
  induction len with
  | zero => intro n r h; simp only [walk, Option.some.injEq] at h; exact ⟨h.symm, fun k h1 h2 => by
    omega⟩
  | succ len ih =>
    intro n r h
    rw [walk] at h
    rcases hb : lamB (n + 1) with _ | b
    · rw [hb] at h; simp at h
    rw [hb] at h
    simp only at h
    have hl := lamB_spec (by omega) hb
    have hP : Pt (n + 1) = if b then Pt n + 1000000000000 / (n + 1) else Pt n := by
      rw [Pt_succ]; cases b
      · norm_num [hl]
      · simp [hl]
    have hQ : Qt (n + 1) = if b then Qt n else Qt n + 1000000000000 / (n + 1) := by
      rw [Qt_succ]; cases b
      · norm_num [hl]
      · simp [hl]
    rw [← hP, ← hQ] at h
    split_ifs at h with hc
    obtain ⟨h1, h2⟩ := ih (n + 1) r h
    refine ⟨by rw [h1, show n + 1 + len = n + (len + 1) by omega], fun k hk1 hk2 => ?_⟩
    rcases Nat.eq_or_lt_of_le (show n + 1 ≤ k by omega) with e | e
    · rw [← e]; exact hc
    · exact h2 k e (by omega)

/-- `|10¹² ∑_{n ≤ k} λ(n)/n − (P(k) − Q(k))| ≤ k`. -/
theorem sum_approx (k : ℕ) :
    |1000000000000 * ∑ n ∈ Icc 1 k, lam n / n - ((Pt k : ℝ) - Qt k)| ≤ (k : ℝ) := by
  induction k with
  | zero => simp [Pt, Qt]
  | succ k ih =>
    rw [sum_Icc_succ_top (by omega), Pt_succ, Qt_succ]
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hf1 : (((1000000000000 / (k + 1) : ℕ) : ℝ)) ≤ 1000000000000 / ((k : ℝ) + 1) := by
      have := Nat.cast_div_le (α := ℝ) (m := 1000000000000) (n := k + 1)
      push_cast at this; exact this
    have hf2 : 1000000000000 / ((k : ℝ) + 1) < (((1000000000000 / (k + 1) : ℕ) : ℝ)) + 1 := by
      rw [div_lt_iff₀ hk]
      have h2 := Nat.lt_mul_div_succ 1000000000000 (show 0 < k + 1 by omega)
      have := (Nat.cast_lt (α := ℝ)).2 h2
      push_cast at this
      linarith
    rcases lam_eq_or (show 1 ≤ k + 1 by omega) with hl | hl
    · rw [hl, ite_eq_left rfl, ite_eq_left rfl]
      rw [abs_le] at ih ⊢
      push_cast
      have e : (1000000000000 : ℝ) * (1 / ((k : ℝ) + 1)) = 1000000000000 / ((k : ℝ) + 1) := by ring
      constructor <;> linarith [ih.1, ih.2]
    · rw [hl, ite_eq_right (by norm_num), ite_eq_right (by norm_num)]
      rw [abs_le] at ih ⊢
      push_cast
      have e : (1000000000000 : ℝ) * (-1 / ((k : ℝ) + 1)) = -(1000000000000 / ((k : ℝ) + 1)) := by
        ring
      constructor <;> linarith [ih.1, ih.2]

theorem natAbs_cast (a b : ℕ) : (((a - b) + (b - a) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (by
      have : (a : ℝ) ≤ b := by exact_mod_cast h
      linarith)]; ring
  · rw [Nat.sub_eq_zero_of_le h, add_zero, Nat.cast_sub h, abs_of_nonneg (by
      have : (b : ℝ) ≤ a := by exact_mod_cast h
      linarith)]

/-- The bound at `k` from the check at `k`. -/
theorem bound_of_chk {k u B : ℕ} (hk : 1 ≤ k) (hkB : k + 1 ≤ B)
    (hc : 100 * ((Pt k - Qt k) + (Qt k - Pt k) + k) * u ≤ 99 * 10 ^ 18)
    (hu : chkStep u (10 ^ 6) 1 B = true) :
    |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  have hlB := log_lt_of_chk (by norm_num) (by omega) hu
  push_cast at hlB
  have hl : Real.log ((k : ℝ) + 1) ≤ Real.log B :=
    Real.log_le_log (by positivity) (by exact_mod_cast hkB)
  have hl0 : 0 ≤ Real.log ((k : ℝ) + 1) := by
    have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    exact Real.log_nonneg (by linarith)
  have ha := sum_approx k
  have hc' : (100 : ℝ) * ((((Pt k - Qt k) + (Qt k - Pt k) : ℕ) : ℝ) + k) * u ≤ 99 * 10 ^ 18 := by
    exact_mod_cast hc
  rw [natAbs_cast] at hc'
  set S := ∑ n ∈ Icc 1 k, lam n / n
  have hS : |S| * 10 ^ 12 ≤ |(Pt k : ℝ) - Qt k| + k := by
    have := abs_sub_abs_le_abs_sub (1000000000000 * S) ((Pt k : ℝ) - Qt k)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1000000000000)] at this
    linarith
  have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg u
  have h1 : |S| * Real.log ((k : ℝ) + 1) ≤ |S| * ((u : ℝ) / 10 ^ 6) :=
    mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have h2 : |S| * ((u : ℝ) / 10 ^ 6) ≤ (|(Pt k : ℝ) - Qt k| + k) / 10 ^ 12 * ((u : ℝ) / 10 ^ 6) :=
    by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ (by norm_num)]; exact hS
  have h3 : (|(Pt k : ℝ) - Qt k| + k) / 10 ^ 12 * ((u : ℝ) / 10 ^ 6) ≤ 0.99 := by
    have e : (|(Pt k : ℝ) - Qt k| + k) / 10 ^ 12 * ((u : ℝ) / 10 ^ 6) =
        100 * (|(Pt k : ℝ) - Qt k| + k) * u / (100 * 10 ^ 18) := by ring
    rw [e, div_le_iff₀ (by norm_num)]; linarith
  linarith

/-- One chunk: from the state at `n₀` to the state at `n₁`, with the check on `(n₀, n₁]`. -/
theorem chunk_ok {n₀ n₁ P₀ Q₀ P₁ Q₁ u : ℕ} (hw : walk u n₀ P₀ Q₀ (n₁ - n₀) = some (P₁, Q₁))
    (hu : chkStep u (10 ^ 6) 1 (n₁ + 1) = true) (h01 : n₀ ≤ n₁) (hs : Pt n₀ = P₀ ∧ Qt n₀ = Q₀) :
    (Pt n₁ = P₁ ∧ Qt n₁ = Q₁) ∧ ∀ k, n₀ < k → k ≤ n₁ →
      |∑ n ∈ Icc 1 k, lam n / n| * Real.log (k + 1) ≤ 0.99 := by
  rw [← hs.1, ← hs.2] at hw
  obtain ⟨h1, h2⟩ := walk_spec u _ _ _ hw
  rw [show n₀ + (n₁ - n₀) = n₁ by omega] at h1 h2
  simp only [Prod.mk.injEq] at h1
  exact ⟨⟨h1.1.symm, h1.2.symm⟩, fun k hk1 hk2 =>
    bound_of_chk (by omega) (by omega) (h2 k hk1 hk2) hu⟩

end TernaryGoldbach.Prelim.SmallLiou
