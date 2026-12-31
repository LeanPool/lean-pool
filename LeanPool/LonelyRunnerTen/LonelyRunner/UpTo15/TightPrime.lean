/-
Copyright (c) 2026 David H. Silver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David H. Silver
-/

module

public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
public import Mathlib.Tactic.Ring
public import LeanPool.LonelyRunnerTen.LonelyRunner.Defs
public import LeanPool.LonelyRunnerTen.LonelyRunner.Criterion
public import LeanPool.LonelyRunnerTen.LonelyRunner.Tight

public import LeanPool.LonelyRunnerTen.LonelyRunner.PrimePolynomial

/-!
# General Polynomial Tight-Orbit Theorem (`Tight K (K ^ 2 + 1)`) for Prime `K + 1`

Generalizes `LonelyRunner.Lemma11` and `LonelyRunner.Tight.tight16_of_lemma11` from `K = 16`
(`K + 1 = 17`) to **every** `K ≥ 1` such that `K + 1` is prime.

In the uniform Option B (`sbdd4` + prime-sieve) certification ladder for `LRC(K)` across
`K ≤ 17`, the prime-`K + 1` cases are:
* `K = 2` (`K + 1 = 3`, `Q0 = 5`),
* `K = 4` (`K + 1 = 5`, `Q0 = 17`),
* `K = 6` (`K + 1 = 7`, `Q0 = 37`),
* `K = 10` (`K + 1 = 11`, `Q0 = 101`),
* `K = 12` (`K + 1 = 13`, `Q0 = 145`),
* `K = 16` (`K + 1 = 17`, `Q0 = 257`).

Every theorem in this module compiles with zero `sorry`, zero `axiom`, and zero `native_decide`.
-/

@[expose] public section

namespace LonelyRunner

section GeneralPrimeTight

/-- Ceiling-quotient helper `⌈m / N⌉` on `ℤ` for `N > 0`, giving `0 ≤ N * r - m ≤ N - 1`. -/
private theorem exists_ceil_quot_int (m : ℤ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ r : ℤ, 0 ≤ (N : ℤ) * r - m ∧ (N : ℤ) * r - m ≤ (N : ℤ) - 1 := by
  have hNZ : (0 : ℤ) < (N : ℤ) := by exact_mod_cast hN
  set q₀ := m / (N : ℤ)
  set rem := m % (N : ℤ)
  have hdiv : (N : ℤ) * q₀ + rem = m := Int.mul_ediv_add_emod m (N : ℤ)
  have hrem0 : 0 ≤ rem := Int.emod_nonneg m hNZ.ne'
  have hremN : rem < (N : ℤ) := Int.emod_lt_of_pos m hNZ
  by_cases h0 : rem = 0
  · refine ⟨q₀, ?_, ?_⟩ <;> omega
  · refine ⟨q₀ + 1, ?_, ?_⟩
    · have : (N : ℤ) * (q₀ + 1) - m = (N : ℤ) - rem := by linarith
      omega
    · have : (N : ℤ) * (q₀ + 1) - m = (N : ℤ) - rem := by linarith
      omega

/-- Helper: `(z : ZMod (K + 1)) ∉ {0, -1}` implies `1 ≤ z % (K + 1) ≤ K - 1` (for `K ≥ 1`). -/
private theorem emod_succ_bounds_of_zmod_ne {K : ℕ} {z : ℤ}
    (h0 : (z : ZMod (K + 1)) ≠ 0) (hm1 : (z : ZMod (K + 1)) ≠ -1) :
    1 ≤ z % ((K + 1 : ℕ) : ℤ) ∧ z % ((K + 1 : ℕ) : ℤ) ≤ (K : ℤ) - 1 := by
  set N : ℤ := ((K + 1 : ℕ) : ℤ)
  have hNpos : 0 < N := by dsimp only [N]; omega
  have hge0 : 0 ≤ z % N := Int.emod_nonneg z hNpos.ne'
  have hltN : z % N < N := Int.emod_lt_of_pos z hNpos
  have hdiv : N * (z / N) + z % N = z := Int.mul_ediv_add_emod z N
  have hne0 : z % N ≠ 0 := by
    intro h
    apply h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd z (K + 1)).mpr (Int.dvd_of_emod_eq_zero h)
  have hneK : z % N ≠ (K : ℤ) := by
    intro h
    apply hm1
    have hdvd : ((K + 1 : ℕ) : ℤ) ∣ z + 1 := by
      refine ⟨z / N + 1, ?_⟩
      have hNK : N = (K : ℤ) + 1 := by dsimp only [N]; push_cast; ring
      linarith
    have hzero : ((z + 1 : ℤ) : ZMod (K + 1)) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd (z + 1) (K + 1)).mpr hdvd
    push_cast at hzero
    exact eq_neg_of_add_eq_zero_left hzero
  have hNK : N = (K : ℤ) + 1 := by dsimp only [N]; push_cast; ring
  omega

/-- General Lemma 10 residue-to-witness construction for any `K ≥ 2` and `Q ≥ K ^ 2 + 1`. -/
theorem lemma10_of_residues_gen {K Q : ℕ} (hK : 2 ≤ K) (hQ : K ^ 2 + 1 ≤ Q) {x : Fin K → ℤ}
    (hx : ∀ i : Fin K, x i ≡ ((i : ℕ) : ℤ) + 1 [ZMOD (Q : ℤ)]) (s n : ℤ)
    (hC : ∀ i : Fin K,
      1 ≤ (s * x i + n * (((i : ℕ) : ℤ) + 1)) % ((K + 1 : ℕ) : ℤ) ∧
      (s * x i + n * (((i : ℕ) : ℤ) + 1)) % ((K + 1 : ℕ) : ℤ) ≤ (K : ℤ) - 1) :
    ∃ t : ℝ, ∀ i : Fin K, 1 / ((K : ℝ) + 1) ≤ dist1 (t * (x i : ℝ)) := by
  set N : ℕ := K + 1
  obtain ⟨r, hr0, hr1⟩ := exists_ceil_quot_int (n * (Q : ℤ)) (N := N) (by omega)
  set δ : ℤ := (N : ℤ) * r - n * (Q : ℤ)
  have hδ0 : 0 ≤ δ := hr0
  have hδK : δ ≤ (K : ℤ) := by
    have hNK : (N : ℤ) - 1 = (K : ℤ) := by dsimp only [N]; push_cast; ring
    linarith
  set ρ : ℤ := (K : ℤ) * δ
  have hρ0 : 0 ≤ ρ := mul_nonneg (by omega) hδ0
  have hρQ : ρ ≤ (Q : ℤ) := by
    have hρK2 : ρ ≤ (K : ℤ) ^ 2 := by
      dsimp only [ρ]
      calc (K : ℤ) * δ ≤ (K : ℤ) * (K : ℤ) := mul_le_mul_of_nonneg_left hδK (by omega)
        _ = (K : ℤ) ^ 2 := (sq (K : ℤ)).symm
    have hQK2 : (K : ℤ) ^ 2 + 1 ≤ (Q : ℤ) := by exact_mod_cast hQ
    linarith
  refine ⟨((s * (Q : ℤ) + (N : ℤ) * r : ℤ) : ℝ) / ((N : ℝ) * (Q : ℝ)), fun i => ?_⟩
  set ii : ℤ := ((i : ℕ) : ℤ) + 1
  have hii1 : (1 : ℤ) ≤ ii := by dsimp only [ii]; omega
  have hiiK : ii ≤ (K : ℤ) := by
    have hi_lt : (i : ℕ) < K := i.isLt
    dsimp only [ii]; omega
  obtain ⟨a, ha⟩ := Int.modEq_iff_dvd.mp (hx i).symm
  have hxi : x i = ii + (Q : ℤ) * a := by linarith
  obtain ⟨hc1, hcK1⟩ := hC i
  set c : ℤ := (s * x i + n * ii) % (N : ℤ)
  set q_div : ℤ := (s * x i + n * ii) / (N : ℤ)
  have hdiv : s * x i + n * ii = (N : ℤ) * q_div + c := (Int.mul_ediv_add_emod _ (N : ℤ)).symm
  have hKR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hNR : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
  have hQR : (0 : ℝ) < (Q : ℝ) := by
    have : 0 < K ^ 2 + 1 := by positivity
    exact_mod_cast lt_of_lt_of_le this hQ
  have hiρ0 : 0 ≤ ii * ρ := mul_nonneg (by omega) hρ0
  have hiρ1 : ii * ρ ≤ (K : ℤ) * (Q : ℤ) := by nlinarith
  have hiρ0R : (0 : ℝ) ≤ (ii : ℝ) * (ρ : ℝ) := by exact_mod_cast hiρ0
  have hiρ1R : (ii : ℝ) * (ρ : ℝ) ≤ (K : ℝ) * (Q : ℝ) := by exact_mod_cast hiρ1
  have hf0 : (0 : ℝ) ≤ (ii : ℝ) * (ρ : ℝ) / ((K : ℝ) * (N : ℝ) * (Q : ℝ)) := by positivity
  have hf1 : (ii : ℝ) * (ρ : ℝ) / ((K : ℝ) * (N : ℝ) * (Q : ℝ)) ≤ 1 / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hNR]
    nlinarith
  have hcR : (c : ℝ) =
      (s : ℝ) * ((ii : ℝ) + (Q : ℝ) * (a : ℝ)) + (n : ℝ) * (ii : ℝ) - (N : ℝ) * (q_div : ℝ) := by
    have : ((s * x i + n * ii : ℤ) : ℝ) = (((N : ℤ) * q_div + c : ℤ) : ℝ) := by rw [hdiv]
    rw [hxi] at this
    push_cast at this
    linarith
  have hρR : (ρ : ℝ) = (K : ℝ) * ((N : ℝ) * (r : ℝ) - (n : ℝ) * (Q : ℝ)) := by
    dsimp only [ρ, δ]; push_cast; ring
  have he : ((s * (Q : ℤ) + (N : ℤ) * r : ℤ) : ℝ) / ((N : ℝ) * (Q : ℝ)) * (x i : ℝ) =
      ((q_div + r * a : ℤ) : ℝ) +
        ((c : ℝ) / (N : ℝ) + (ii : ℝ) * (ρ : ℝ) / ((K : ℝ) * (N : ℝ) * (Q : ℝ))) := by
    rw [hcR, hρR, hxi]
    push_cast
    field_simp
    ring
  rw [he]
  have hc1R : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc1
  have hcKR : (c : ℝ) ≤ (K : ℝ) - 1 := by exact_mod_cast hcK1
  have hNR_eq : (N : ℝ) = (K : ℝ) + 1 := by dsimp only [N]; push_cast; ring
  apply le_dist1_of_mem (q_div + r * a)
  · have h1 : 1 / (N : ℝ) ≤ (c : ℝ) / (N : ℝ) := div_le_div_of_nonneg_right hc1R hNR.le
    rw [← hNR_eq]
    linarith
  · have h2 : (c : ℝ) / (N : ℝ) ≤ ((K : ℝ) - 1) / (N : ℝ) :=
      div_le_div_of_nonneg_right hcKR hNR.le
    have hsum_top : ((K : ℝ) - 1) / (N : ℝ) + 1 / (N : ℝ) = 1 - 1 / ((K : ℝ) + 1) := by
      rw [hNR_eq]
      field_simp
      ring
    linarith

/-- **Master Prime-`K + 1` Tight Theorem (`tight_of_succ_prime`).**
For every `K ≥ 1` such that `K + 1` is prime, `Tight K (K ^ 2 + 1)` holds unconditionally
(with zero hypotheses). -/
theorem tight_of_succ_prime {K : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime (K + 1)) :
    Tight K (K ^ 2 + 1) := by
  have : Fact (Nat.Prime (K + 1)) := ⟨hp⟩
  intro Q hQ _ x hx hnd
  by_cases hz : ∃ i : Fin K, ((K + 1 : ℕ) : ℤ) ∣ x i
  · have hK2 : 2 ≤ K := by
      by_contra hlt2
      have hK1 : K = 1 := by omega
      subst hK1
      obtain ⟨i₀, hi₀⟩ := hz
      apply hnd
      intro j
      have hj : j = i₀ := Subsingleton.elim j i₀
      rwa [hj]
    set u : Fin K → ZMod (K + 1) := fun i => (x i : ZMod (K + 1))
    have hu0 : ∃ i : Fin K, u i = 0 := by
      obtain ⟨i, hi⟩ := hz
      exact ⟨i, (ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (K + 1)).mpr hi⟩
    have hunz : ∃ i : Fin K, u i ≠ 0 := by
      have : ∃ i : Fin K, ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := by
        by_contra h; push Not at h; exact hnd h
      obtain ⟨i, hi⟩ := this
      exact ⟨i, fun h => hi ((ZMod.intCast_zmod_eq_zero_iff_dvd (x i) (K + 1)).mp h)⟩
    obtain ⟨s, n, -, -, hsn⟩ := lemma11_zmod_prime hK u hu0 hunz
    refine lemma10_of_residues_gen hK2 hQ hx (s.val : ℤ) (n.val : ℤ) fun i => ?_
    obtain ⟨h0, hm1⟩ := hsn i
    have hcast : (((s.val : ℤ) * x i + (n.val : ℤ) * (((i : ℕ) : ℤ) + 1) : ℤ) : ZMod (K + 1)) =
        s * u i + n * (((i : ℕ) + 1 : ℕ) : ZMod (K + 1)) := by
      dsimp only [u]
      push_cast
      simp only [ZMod.natCast_zmod_val]
    exact emod_succ_bounds_of_zmod_ne (by rwa [hcast]) (by rwa [hcast])
  · refine ⟨1 / ((K : ℝ) + 1), fun i => ?_⟩
    have hnd_i : ¬ ((K + 1 : ℕ) : ℤ) ∣ x i := fun h => hz ⟨i, h⟩
    have h1 := le_dist1_div_of_not_dvd (Nat.succ_pos K) hnd_i
    have hN : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    rwa [hN] at h1

/-- Monotonicity wrapper: `Tight K Q0` holds unconditionally whenever `1 ≤ K`, `(K + 1).Prime`,
and `K ^ 2 + 1 ≤ Q0`. -/
theorem tight_of_succ_prime_ge {K Q0 : ℕ} (hK : 1 ≤ K) (hp : Nat.Prime (K + 1))
    (hQ0 : K ^ 2 + 1 ≤ Q0) : Tight K Q0 :=
  fun Q hQ => tight_of_succ_prime hK hp Q (le_trans hQ0 hQ)

end GeneralPrimeTight

/-! ### Unconditional `Tight` instances for every prime `K + 1` in `K ≤ 16` -/

/-- `Tight 2 5` (`K = 2, K + 1 = 3` prime). -/
theorem tight_2_5 : Tight 2 5 :=
  tight_of_succ_prime (by decide) (by norm_num)

/-- `Tight 4 17` (`K = 4, K + 1 = 5` prime). -/
theorem tight_4_17 : Tight 4 17 :=
  tight_of_succ_prime (by decide) (by norm_num)

/-- `Tight 6 37` (`K = 6, K + 1 = 7` prime). -/
theorem tight_6_37 : Tight 6 37 :=
  tight_of_succ_prime (by decide) (by norm_num)

/-- `Tight 10 101` (`K = 10, K + 1 = 11` prime). -/
theorem tight_10_101 : Tight 10 101 :=
  tight_of_succ_prime (by decide) (by norm_num)

/-- `Tight 12 145` (`K = 12, K + 1 = 13` prime). -/
theorem tight_12_145 : Tight 12 145 :=
  tight_of_succ_prime (by decide) (by norm_num)

/-- `Tight 16 257` recovered as an immediate instance of `tight_of_succ_prime`. -/
theorem tight_16_257_from_gen : Tight 16 257 :=
  tight_of_succ_prime (by decide) (by norm_num)

end LonelyRunner
