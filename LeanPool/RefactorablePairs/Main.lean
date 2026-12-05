/-
Copyright (c) 2026 The Colton Refactorable Pairs Lean Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nakamoto Umaru
-/

/-
Modified by Lean Pool for module paths, lint, and proof compilation.
-/

module

public import LeanPool.RefactorablePairs.Defs
public import LeanPool.RefactorablePairs.SquarefreeSieve
public import LeanPool.RefactorablePairs.OmegaBound
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Proof of Colton's Conjecture 2 (1999): Infinitely Many Consecutive Refactorable Numbers

This module assembles the CRT construction, the simultaneous squarefree sieve for the three linear
forms $L_0, L_1, L_2$, and the elementary $\omega$-bound to prove:

1. `RefactorableNumber.exists_consecutive_refactorable_gt`: For every $r \in \mathbb{N}$, there
   exists $n > r$ such that both $n$ and $n + 1$ are refactorable.
2. `RefactorableNumber.infinitely_many_consecutive_refactorable_pairs`:
   `{n : ℕ | n.IsRefactorable ∧ (n + 1).IsRefactorable}.Infinite`,
   resolving Colton's Conjecture 2 (1999) verbatim as stated in
   `FormalConjectures/Wikipedia/RefactorableNumber.lean`.
-/

@[expose] public section

namespace RefactorablePairs

/-- Elementary exponential growth bound: $5(B + 1) \le 2^B$ for all $B \ge 40$. -/
lemma five_mul_add_one_le_two_pow {B : ℕ} (hB : 40 ≤ B) : 5 * (B + 1) ≤ 2 ^ B := by
  induction B, hB using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    omega

/-- Existence of the CRT base residue $c_0 \in [1, 3 \cdot 2^{A+1})$ satisfying
$c_0 \equiv 1 \pmod 3$ and $3^e c_0 \equiv 1 + 2^A \pmod{2^{A+1}}$. -/
lemma exists_crt_c0 (e A : ℕ) :
    ∃ c₀ : ℕ, 1 ≤ c₀ ∧ c₀ < 3 * 2 ^ (A + 1) ∧ c₀ % 3 = 1 ∧
      3 ^ e * c₀ ≡ 1 + 2 ^ A [MOD 2 ^ (A + 1)] := by
  let M : ℕ := 2 ^ (A + 1)
  have hM_pos : 0 < M := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
  have : NeZero M := ⟨Nat.ne_of_gt hM_pos⟩
  have hcop3M : Nat.Coprime 3 M := (by decide : Nat.Coprime 3 2).pow_right (A + 1)
  have hcop3eM : Nat.Coprime (3 ^ e) M := hcop3M.pow_left e
  let u : (ZMod M)ˣ := ZMod.unitOfCoprime (3 ^ e) hcop3eM
  let u₀ : ℕ := (((u⁻¹ : (ZMod M)ˣ) : ZMod M) * ((1 + 2 ^ A : ℕ) : ZMod M)).val
  have hu₀_mod : 3 ^ e * u₀ ≡ 1 + 2 ^ A [MOD M] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hu_cast : ((3 ^ e : ℕ) : ZMod M) = (u : ZMod M) := by
      simp [u, ZMod.coe_unitOfCoprime]
    rw [hu_cast, ← mul_assoc, Units.mul_inv, one_mul]
  let crt := Nat.chineseRemainder hcop3M 1 u₀
  let c₀ : ℕ := crt.val % (3 * M)
  have h3M_pos : 0 < 3 * M := Nat.mul_pos (by decide) hM_pos
  have hc₀_lt : c₀ < 3 * M := Nat.mod_lt crt.val h3M_pos
  have hc₀_mod_3M : c₀ ≡ crt.val [MOD 3 * M] := Nat.mod_modEq crt.val (3 * M)
  have hc₀_mod_3 : c₀ ≡ 1 [MOD 3] :=
    (Nat.ModEq.of_mul_right M hc₀_mod_3M).trans crt.property.1
  have hc₀_mod_M : c₀ ≡ u₀ [MOD M] :=
    (Nat.ModEq.of_mul_left 3 hc₀_mod_3M).trans crt.property.2
  have hc₀_rem3 : c₀ % 3 = 1 := by
    simpa [Nat.ModEq] using hc₀_mod_3
  have hc₀_ge1 : 1 ≤ c₀ := by omega
  have h3ec₀ : 3 ^ e * c₀ ≡ 1 + 2 ^ A [MOD M] :=
    (hc₀_mod_M.mul_left (3 ^ e)).trans hu₀_mod
  exact ⟨c₀, hc₀_ge1, hc₀_lt, hc₀_rem3, h3ec₀⟩

/-- Positive odd coefficients obtained from the CRT residue for the three linear forms. -/
private theorem exists_crt_coefficients (e A : ℕ) (he_ge1 : 1 ≤ e) (hA_ge6 : 6 ≤ A) :
    ∃ c₀ k₁ k₂ : ℕ,
      c₀ < 3 * 2 ^ (A + 1) ∧ c₀ % 3 = 1 ∧ c₀ % 2 = 1 ∧
      k₁ < 2 * 3 ^ (e + 1) ∧ k₂ < 2 ^ A * 3 ^ (e + 1) ∧
      k₁ % 2 = 1 ∧ k₂ % 2 = 1 ∧
      2 ^ A * k₁ + 1 = 3 ^ e * c₀ ∧ 2 * k₂ = 3 ^ e * c₀ + 1 := by
  rcases exists_crt_c0 e A with ⟨c₀, hc₀_ge1, hc₀_lt, hc₀_mod3, h3ec₀_mod⟩
  let q : ℕ := (3 ^ e * c₀) / 2 ^ (A + 1)
  have h2Ap1_eq : 2 ^ (A + 1) = 2 ^ A * 2 := pow_succ 2 A
  have h2A_eq : 2 ^ A = 2 * 2 ^ (A - 1) := by
    have : A = (A - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have h2A_ge2 : 2 ≤ 2 ^ A := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ A := Nat.pow_le_pow_right (by decide) (by omega)
  have hrem_eq : (3 ^ e * c₀) % 2 ^ (A + 1) = 1 + 2 ^ A := by
    have hlt : 1 + 2 ^ A < 2 ^ (A + 1) := by omega
    change (3 ^ e * c₀) % 2 ^ (A + 1) = (1 + 2 ^ A) % 2 ^ (A + 1) at h3ec₀_mod
    rw [h3ec₀_mod, Nat.mod_eq_of_lt hlt]
  have h3ec₀_decomp : 3 ^ e * c₀ = 2 ^ (A + 1) * q + (1 + 2 ^ A) := by
    have hdiv := Nat.div_add_mod (3 ^ e * c₀) (2 ^ (A + 1))
    rw [hrem_eq] at hdiv
    simpa [q] using hdiv.symm
  let k₁ : ℕ := 2 * q + 1
  let k₂ : ℕ := 2 ^ A * q + 2 ^ (A - 1) + 1
  have hk₁_id : 2 ^ A * k₁ + 1 = 3 ^ e * c₀ := by
    dsimp only [k₁]
    rw [h3ec₀_decomp, h2Ap1_eq]
    ring
  have hk₂_id : 2 * k₂ = 3 ^ e * c₀ + 1 := by
    dsimp only [k₂]
    rw [h3ec₀_decomp, h2Ap1_eq]
    have : 2 * 2 ^ (A - 1) = 2 ^ A := h2A_eq.symm
    linarith
  have hc₀_odd : c₀ % 2 = 1 := by
    have h3e_odd : 3 ^ e % 2 = 1 := by
      rcases Odd.pow (a := 3) (n := e) ⟨1, rfl⟩ with ⟨u, hu⟩
      omega
    have hprod_odd : (3 ^ e * c₀) % 2 = 1 := by
      have hdecomp : 3 ^ e * c₀ = 1 + 2 * (2 ^ A * q + 2 ^ (A - 1)) := by
        rw [h3ec₀_decomp, h2Ap1_eq, h2A_eq]; ring
      rw [hdecomp, Nat.add_mul_mod_self_left]
    rw [Nat.mul_mod, h3e_odd] at hprod_odd
    omega
  have hk₁_odd : k₁ % 2 = 1 := by dsimp only [k₁]; omega
  have hk₂_odd : k₂ % 2 = 1 := by
    have h2_dvd_2A : 2 ∣ 2 ^ A := dvd_pow_self 2 (by omega)
    have h2_dvd_2Am1 : 2 ∣ 2 ^ (A - 1) := dvd_pow_self 2 (by omega)
    rcases h2_dvd_2A with ⟨u, hu⟩
    rcases h2_dvd_2Am1 with ⟨v, hv⟩
    have hdecomp : k₂ = 1 + 2 * (u * q + v) := by
      dsimp only [k₂]; rw [hu, hv]; ring
    rw [hdecomp, Nat.add_mul_mod_self_left]
  have hk₁_lt : k₁ < 2 * 3 ^ (e + 1) := by
    have h2A_pos : 0 < 2 ^ A := Nat.pos_of_ne_zero (pow_ne_zero A (by decide))
    have hmul : 2 ^ A * k₁ < 2 ^ A * (2 * 3 ^ (e + 1)) := by
      calc
        2 ^ A * k₁ < 2 ^ A * k₁ + 1 := Nat.lt_succ_self _
        _ = 3 ^ e * c₀ := hk₁_id
        _ < 3 ^ e * (3 * 2 ^ (A + 1)) :=
          Nat.mul_lt_mul_of_pos_left hc₀_lt (Nat.pos_of_ne_zero (pow_ne_zero e (by decide)))
        _ = 2 ^ A * (2 * 3 ^ (e + 1)) := by rw [h2Ap1_eq, pow_succ]; ring
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hk₂_lt : k₂ < 2 ^ A * 3 ^ (e + 1) := by
    have h3e_ge3 : 3 ≤ 3 ^ e := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ e := Nat.pow_le_pow_right (by decide) he_ge1
    have hmul : 2 * k₂ < 2 * (2 ^ A * 3 ^ (e + 1)) := by
      have hc₀_le : c₀ + 1 ≤ 3 * 2 ^ (A + 1) := hc₀_lt
      have h1 : 3 ^ e * c₀ + 3 ^ e ≤ 3 ^ e * (3 * 2 ^ (A + 1)) := by
        calc
          3 ^ e * c₀ + 3 ^ e = 3 ^ e * (c₀ + 1) := by ring
          _ ≤ 3 ^ e * (3 * 2 ^ (A + 1)) := Nat.mul_le_mul_left (3 ^ e) hc₀_le
      have h2 : 3 ^ e * (3 * 2 ^ (A + 1)) = 2 * (2 ^ A * 3 ^ (e + 1)) := by
        rw [h2Ap1_eq, pow_succ]
        ring
      omega
    omega
  exact ⟨c₀, k₁, k₂, hc₀_lt, hc₀_mod3, hc₀_odd, hk₁_lt, hk₂_lt, hk₁_odd, hk₂_odd,
    hk₁_id, hk₂_id⟩

/-- A simultaneous squarefree sieve supplies factors for a pair of consecutive integers. -/
private theorem exists_squarefree_factors (B e : ℕ) (hB40 : 40 ≤ B) (he_ge1 : 1 ≤ e)
    (h3ep1_lt : 3 ^ (e + 1) < 2 ^ (2 ^ B)) :
    ∃ x y z : ℕ, Squarefree x ∧ Squarefree y ∧ Squarefree z ∧
      x < 2 ^ (6 * 2 ^ B) ∧ y < 2 ^ (6 * 2 ^ B) ∧ z < 2 ^ (6 * 2 ^ B) ∧
      ¬ 3 ∣ x ∧ ¬ 2 ∣ y ∧ ¬ 2 ∣ z ∧ y.Coprime z ∧
      2 ^ (2 ^ B - 1) * y * z + 1 = 3 ^ (2 * e) * x ^ 2 := by
  have h2B_ge8 : 8 ≤ 2 ^ B := (by norm_num : 8 ≤ 2 ^ 40).trans
    (Nat.pow_le_pow_right (by decide) hB40)
  let A : ℕ := 2 ^ B - 2
  have hA_ge6 : 6 ≤ A := by omega
  have hA_add_1 : A + 1 = 2 ^ B - 1 := by omega
  have h2Ap1_eq : 2 ^ (A + 1) = 2 ^ A * 2 := pow_succ 2 A
  have h2A_eq : 2 ^ A = 2 ^ (A - 1) * 2 := by
    conv_lhs => rw [show A = (A - 1) + 1 by omega, pow_succ]
  obtain ⟨c₀, k₁, k₂, hc₀_lt, hc₀_mod3, hc₀_odd, hk₁_lt, hk₂_lt, hk₁_odd, hk₂_odd,
    hk₁_id, hk₂_id⟩ := exists_crt_coefficients e A he_ge1 hA_ge6
  let T : ℕ := 2 ^ (4 * 2 ^ B)
  let Q : ℕ := 2 ^ (3 * 2 ^ B)
  let b₀ : ℕ := 3 * 2 ^ (A + 1)
  let b₁ : ℕ := 2 * 3 ^ (e + 1)
  let b₂ : ℕ := 2 ^ A * 3 ^ (e + 1)
  let L₀ : ℕ → ℕ := fun t => c₀ + b₀ * t
  let L₁ : ℕ → ℕ := fun t => k₁ + b₁ * t
  let L₂ : ℕ → ℕ := fun t => k₂ + b₂ * t
  let m : ℕ → ℕ := fun t => 3 ^ e * L₀ t
  have hm_sub : ∀ t, m t = 2 ^ A * L₁ t + 1 := by
    intro t
    dsimp only [m, L₀, L₁, b₀, b₁]
    calc
      3 ^ e * (c₀ + 3 * 2 ^ (A + 1) * t)
        = 3 ^ e * c₀ + 2 ^ A * (2 * 3 ^ (e + 1) * t) := by rw [h2Ap1_eq, pow_succ]; ring
      _ = (2 ^ A * k₁ + 1) + 2 ^ A * (2 * 3 ^ (e + 1) * t) := by rw [← hk₁_id]
      _ = 2 ^ A * (k₁ + 2 * 3 ^ (e + 1) * t) + 1 := by ring
  have hm_add : ∀ t, m t + 1 = 2 * L₂ t := by
    intro t
    dsimp only [m, L₀, L₂, b₀, b₂]
    calc
      3 ^ e * (c₀ + 3 * 2 ^ (A + 1) * t) + 1
        = (3 ^ e * c₀ + 1) + 2 * (2 ^ A * 3 ^ (e + 1) * t) := by rw [h2Ap1_eq, pow_succ]; ring
      _ = 2 * k₂ + 2 * (2 ^ A * 3 ^ (e + 1) * t) := by rw [← hk₂_id]
      _ = 2 * (k₂ + 2 ^ A * 3 ^ (e + 1) * t) := by ring
  have hL₂_rel : ∀ t, L₂ t = 2 ^ (A - 1) * L₁ t + 1 := by
    intro t
    have h1 := hm_sub t
    have h2 := hm_add t
    have h3 : 2 * L₂ t = 2 * (2 ^ (A - 1) * L₁ t + 1) := by
      calc
        2 * L₂ t = m t + 1 := h2.symm
        _ = (2 ^ A * L₁ t + 1) + 1 := by rw [h1]
        _ = 2 * (2 ^ (A - 1) * L₁ t + 1) := by rw [h2A_eq]; ring
    omega
  have hpair_id : ∀ t, 2 ^ (2 ^ B - 1) * L₁ t * L₂ t + 1 = 3 ^ (2 * e) * (L₀ t) ^ 2 := by
    intro t
    have h1 := hm_sub t
    have h2 := hL₂_rel t
    have hsq : (m t) ^ 2 = 3 ^ (2 * e) * (L₀ t) ^ 2 := by
      dsimp only [m]
      rw [mul_pow, ← pow_mul, mul_comm e 2]
    rw [← hsq, h1, h2, ← hA_add_1, h2Ap1_eq, h2A_eq]
    ring
  have h2_not_L₀ : ∀ t ∈ Finset.Icc 1 T, ¬ 2 ∣ L₀ t := by
    intro t _ hdvd
    have hterm : 2 ∣ b₀ * t :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self 2 (by omega)) 3) t
    have h2c : 2 ∣ c₀ := (Nat.dvd_add_left hterm).mp hdvd
    omega
  have h2_not_L₁ : ∀ t ∈ Finset.Icc 1 T, ¬ 2 ∣ L₁ t := by
    intro t _ hdvd
    have hterm : 2 ∣ b₁ * t := dvd_mul_of_dvd_left (dvd_mul_right 2 (3 ^ (e + 1))) t
    have h2k : 2 ∣ k₁ := (Nat.dvd_add_left hterm).mp hdvd
    omega
  have h2_not_L₂ : ∀ t ∈ Finset.Icc 1 T, ¬ 2 ∣ L₂ t := by
    intro t _ hdvd
    have hterm : 2 ∣ b₂ * t :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) _) t
    have h2k : 2 ∣ k₂ := (Nat.dvd_add_left hterm).mp hdvd
    omega
  have h3_not_L₀ : ∀ t ∈ Finset.Icc 1 T, ¬ 3 ∣ L₀ t := by
    intro t _ hdvd
    have hterm : 3 ∣ b₀ * t := dvd_mul_of_dvd_left (dvd_mul_right 3 (2 ^ (A + 1))) t
    have h3c : 3 ∣ c₀ := (Nat.dvd_add_left hterm).mp hdvd
    omega
  have h3_not_L₁ : ∀ t ∈ Finset.Icc 1 T, ¬ 3 ∣ L₁ t := by
    intro t _ h3dvd
    have h3e : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
    have h3m : 3 ∣ m t := dvd_mul_of_dvd_left h3e (L₀ t)
    have h3term : 3 ∣ 2 ^ A * L₁ t := dvd_mul_of_dvd_right h3dvd (2 ^ A)
    have h1 := hm_sub t
    rw [h1] at h3m
    have h3one : 3 ∣ 1 := (Nat.dvd_add_right h3term).mp h3m
    omega
  have h3_not_L₂ : ∀ t ∈ Finset.Icc 1 T, ¬ 3 ∣ L₂ t := by
    intro t _ h3dvd
    have h3e : 3 ∣ 3 ^ e := dvd_pow_self 3 (by omega)
    have h3m : 3 ∣ m t := dvd_mul_of_dvd_left h3e (L₀ t)
    have h3term : 3 ∣ 2 * L₂ t := dvd_mul_of_dvd_right h3dvd 2
    have h2 := hm_add t
    rw [← h2] at h3term
    have h3one : 3 ∣ 1 := (Nat.dvd_add_right h3m).mp h3term
    omega
  have hcop_b : ∀ q : ℕ, q.Prime → 5 ≤ q →
      b₀.Coprime q ∧ b₁.Coprime q ∧ b₂.Coprime q := by
    intro q hq hq5
    have h2q : Nat.Coprime 2 q := (hq.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by decide) h; omega).symm
    have h3q : Nat.Coprime 3 q := (hq.coprime_iff_not_dvd.mpr fun h => by
      have := Nat.le_of_dvd (by decide) h; omega).symm
    refine ⟨?_, ?_, ?_⟩
    · exact h3q.mul_left (h2q.pow_left (A + 1))
    · exact h2q.mul_left (h3q.pow_left (e + 1))
    · exact (h2q.pow_left A).mul_left (h3q.pow_left (e + 1))
  -- Size upper bounds < Q^2 = 2^(6 * 2^B)
  have hQsq : Q ^ 2 = 2 ^ (6 * 2 ^ B) := by
    dsimp only [Q]
    rw [← pow_mul]
    congr 1
    ring
  have hT_ge1 : 1 ≤ T := Nat.one_le_pow _ 2 (by decide)
  have hTQ : 24 * Q ≤ T := by
    dsimp only [T, Q]
    calc
      24 * 2 ^ (3 * 2 ^ B) ≤ 2 ^ 5 * 2 ^ (3 * 2 ^ B) :=
        Nat.mul_le_mul_right _ (by norm_num)
      _ = 2 ^ (5 + 3 * 2 ^ B) := (pow_add 2 5 (3 * 2 ^ B)).symm
      _ ≤ 2 ^ (4 * 2 ^ B) := Nat.pow_le_pow_right (by decide) (by omega)
  have hb₀ : b₀ ≤ 2 ^ (2 ^ B + 1) := by
    dsimp only [b₀]
    have h : A + 1 + 2 = 2 ^ B + 1 := by omega
    calc
      3 * 2 ^ (A + 1) ≤ 4 * 2 ^ (A + 1) := Nat.mul_le_mul_right _ (by decide)
      _ = 2 ^ (2 ^ B + 1) := by rw [← h, pow_add (2 : ℕ) (A + 1) 2, mul_comm]; rfl
  have hb₁ : b₁ ≤ 2 ^ (2 ^ B + 1) := by
    dsimp only [b₁]
    rw [pow_succ, mul_comm 2]
    exact Nat.mul_le_mul_right _ h3ep1_lt.le
  have hb₂ : b₂ ≤ 2 ^ (2 * 2 ^ B - 2) := by
    dsimp only [b₂]
    have hsum : A + 2 ^ B = 2 * 2 ^ B - 2 := by omega
    rw [← hsum, pow_add (2 : ℕ) A (2 ^ B)]
    exact Nat.mul_le_mul_left _ h3ep1_lt.le
  have hbound {a b : ℕ} (ha : a < b) (hb : b ≤ 2 ^ (2 * 2 ^ B - 2)) :
      ∀ t ∈ Finset.Icc 1 T, a + b * t < Q ^ 2 := by
    intro t ht
    have htT := (Finset.mem_Icc.mp ht).2
    have ht1 : 1 + t ≤ 2 * T := by omega
    rw [hQsq]
    calc
      a + b * t < b * (1 + t) := by
        rw [mul_add, mul_one]
        exact Nat.add_lt_add_right ha _
      _ ≤ 2 ^ (2 * 2 ^ B - 2) * (2 * T) := Nat.mul_le_mul hb ht1
      _ = 2 ^ (2 * 2 ^ B - 2 + (1 + 4 * 2 ^ B)) := by
        dsimp only [T]
        rw [pow_add, pow_add, pow_one]
      _ ≤ 2 ^ (6 * 2 ^ B) := Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall : 2 ^ (2 ^ B + 1) ≤ 2 ^ (2 * 2 ^ B - 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hlt₀ : ∀ t ∈ Finset.Icc 1 T, L₀ t < Q ^ 2 := hbound hc₀_lt (hb₀.trans hsmall)
  have hlt₁ : ∀ t ∈ Finset.Icc 1 T, L₁ t < Q ^ 2 := hbound hk₁_lt (hb₁.trans hsmall)
  have hlt₂ : ∀ t ∈ Finset.Icc 1 T, L₂ t < Q ^ 2 := hbound hk₂_lt hb₂
  -- Step 4: Obtain t ∈ [1, T] with L₀(t), L₁(t), L₂(t) simultaneously squarefree
  rcases exists_simultaneous_squarefree c₀ b₀ k₁ b₁ k₂ b₂ T Q hT_ge1 hTQ
      hlt₀ hlt₁ hlt₂ h2_not_L₀ h2_not_L₁ h2_not_L₂ h3_not_L₀ h3_not_L₁ h3_not_L₂
      (fun q hq h5 => (hcop_b q hq h5).1)
      (fun q hq h5 => (hcop_b q hq h5).2.1)
      (fun q hq h5 => (hcop_b q hq h5).2.2) with
    ⟨t, htI, hsq₀, hsq₁, hsq₂⟩
  have hcop12 : (L₁ t).Coprime (L₂ t) := by
    rw [hL₂_rel t]
    exact (Nat.coprime_mul_right_add_right (L₁ t) 1 (2 ^ (A - 1))).mpr
      (Nat.coprime_one_right (L₁ t))
  exact ⟨L₀ t, L₁ t, L₂ t, hsq₀, hsq₁, hsq₂, hQsq ▸ hlt₀ t htI, hQsq ▸ hlt₁ t htI,
    hQsq ▸ hlt₂ t htI, h3_not_L₀ t htI, h2_not_L₁ t htI, h2_not_L₂ t htI, hcop12, hpair_id t⟩

/-- Core effective construction: for every integer $r \ge 25$, there exists $n > r$ such that
both $n$ and $n + 1$ are refactorable. -/
theorem exists_consecutive_refactorable_of_ge_25 (r : ℕ) (hr : 25 ≤ r) :
    ∃ n : ℕ, r < n ∧ n.IsRefactorable ∧ (n + 1).IsRefactorable := by
  -- Step 1: Parameters B, e, A
  let B : ℕ := Nat.log 2 (3 ^ r) + 1
  have h3r_ne : 3 ^ r ≠ 0 := pow_ne_zero r (by decide)
  have hpow_le : 2 ^ (B - 1) ≤ 3 ^ r := by
    simpa [B] using Nat.pow_log_le_self 2 h3r_ne
  have h3r_lt : 3 ^ r < 2 ^ B := by
    simpa [B] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 ^ r)
  have hB40 : 40 ≤ B := by
    have h2_39_lt : 2 ^ 39 < 3 ^ 25 := by norm_num
    have h3_25_le : 3 ^ 25 ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) hr
    have hlt : 2 ^ 39 < 2 ^ B := lt_of_lt_of_le h2_39_lt (le_trans h3_25_le (le_of_lt h3r_lt))
    have h39_lt_B : 39 < B := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
    omega
  have hr_lt_B : r < B := by
    have h2r_lt_3r : 2 ^ r < 3 ^ r := Nat.pow_lt_pow_left (by decide) (by omega)
    have hlt : 2 ^ r < 2 ^ B := lt_trans h2r_lt_3r h3r_lt
    exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
  have h3r_odd : 3 ^ r % 2 = 1 := by
    have hodd : Odd (3 ^ r) := Odd.pow ⟨1, rfl⟩
    rcases hodd with ⟨k, hk⟩
    omega
  have h2Bm1_lt : 2 ^ (B - 1) < 3 ^ r := by
    have hne : 2 ^ (B - 1) ≠ 3 ^ r := by
      intro heq
      have h2dvd : 2 ∣ 2 ^ (B - 1) := dvd_pow_self 2 (by omega)
      rw [heq] at h2dvd
      omega
    omega
  let e : ℕ := (3 ^ r - 1) / 2
  have h2e_add_one : 2 * e + 1 = 3 ^ r := by
    have h3r_pos : 1 ≤ 3 ^ r := Nat.one_le_pow r 3 (by decide)
    omega
  have he_ge1 : 1 ≤ e := by
    have : 3 ≤ 3 ^ r := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ r := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2Bm1_le_2e : 2 ^ (B - 1) ≤ 2 * e := by omega
  have h2B_eq : 2 ^ B = 2 * 2 ^ (B - 1) := by
    have : B = (B - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  have he1_le : e + 1 ≤ 2 ^ (B - 1) := by omega
  have h3ep1_lt : 3 ^ (e + 1) < 2 ^ (2 ^ B) := by
    have h2Bm1_pos : 1 ≤ 2 ^ (B - 1) := Nat.one_le_pow _ 2 (by decide)
    calc
      3 ^ (e + 1) ≤ 3 ^ (2 ^ (B - 1)) := Nat.pow_le_pow_right (by decide) he1_le
      _ < 4 ^ (2 ^ (B - 1)) := Nat.pow_lt_pow_left (by decide) (by omega)
      _ = (2 ^ 2) ^ (2 ^ (B - 1)) := by norm_num
      _ = 2 ^ (2 * 2 ^ (B - 1)) := by rw [← pow_mul]
      _ = 2 ^ (2 ^ B) := by rw [← h2B_eq]
  have h2B_ge40 : 2 ^ 40 ≤ 2 ^ B := Nat.pow_le_pow_right (by decide) hB40
  obtain ⟨x, y, z, hsq₀, hsq₁, hsq₂, hL₀_lt, hL₁_lt, hL₂_lt,
    h3_not_L₀, h2_not_L₁, h2_not_L₂, hcop12, hpair_id⟩ :=
    exists_squarefree_factors B e hB40 he_ge1 h3ep1_lt
  let n : ℕ := 2 ^ (2 ^ B - 1) * y * z
  have hL₀_ge1 : 1 ≤ x := Nat.pos_of_ne_zero hsq₀.ne_zero
  have hL₁_ge1 : 1 ≤ y := Nat.pos_of_ne_zero hsq₁.ne_zero
  have hL₂_ge1 : 1 ≤ z := Nat.pos_of_ne_zero hsq₂.ne_zero
  have hω₀ : x.primeFactors.card ≤ 2 ^ 30 + 2 ^ B / 5 := omega_bound hL₀_ge1 hL₀_lt
  have hω₁ : y.primeFactors.card ≤ 2 ^ 30 + 2 ^ B / 5 := omega_bound hL₁_ge1 hL₁_lt
  have hω₂ : z.primeFactors.card ≤ 2 ^ 30 + 2 ^ B / 5 := omega_bound hL₂_ge1 hL₂_lt
  have h5B : 5 * (B + 1) ≤ 2 ^ B := five_mul_add_one_le_two_pow hB40
  have h10_30 : 10 * 2 ^ 30 ≤ 2 ^ B := le_trans (by norm_num) h2B_ge40
  -- r < n
  have hr_lt_n : r < n := by
    have h1 : 2 ^ (2 ^ B - 1) ≤ n := by
      dsimp only [n]
      calc
        2 ^ (2 ^ B - 1) = 2 ^ (2 ^ B - 1) * 1 * 1 := by ring
        _ ≤ 2 ^ (2 ^ B - 1) * y * z :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ hL₁_ge1) hL₂_ge1
    have h2 : B ≤ 2 ^ B - 1 := by
      have := Nat.lt_two_pow_self (n := B)
      omega
    have h3 : 2 ^ B - 1 < 2 ^ (2 ^ B - 1) := Nat.lt_two_pow_self
    omega
  have hcop3_L₀ := Nat.prime_three.coprime_iff_not_dvd.mpr h3_not_L₀
  have hcop2_L₁ := Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_L₁
  have hcop2_L₂ := Nat.prime_two.coprime_iff_not_dvd.mpr h2_not_L₂
  -- n is refactorable
  have hn_ref : n.IsRefactorable := by
    refine ⟨by omega, ?_⟩
    have hdiv_card :
        n.divisors.card = 2 ^ (B + (y.primeFactors.card + z.primeFactors.card)) := by
      dsimp only [n]
      rw [card_divisors_two_pow_mul_mul hsq₁ hsq₂ hcop2_L₁ hcop2_L₂ hcop12,
        Nat.sub_add_cancel (by omega), ← pow_add]
    rw [hdiv_card]
    have hexp : B + (y.primeFactors.card + z.primeFactors.card) ≤ 2 ^ B - 1 := by
      omega
    exact dvd_trans (Nat.pow_dvd_pow 2 hexp)
      (dvd_mul_of_dvd_left (dvd_mul_right (2 ^ (2 ^ B - 1)) y) z)
  -- n + 1 is refactorable
  have hnp1_ref : (n + 1).IsRefactorable := by
    refine ⟨by omega, ?_⟩
    have hnp1_eq : n + 1 = 3 ^ (2 * e) * x ^ 2 := hpair_id
    rw [hnp1_eq]
    have hdiv_card :
        (3 ^ (2 * e) * x ^ 2).divisors.card = 3 ^ (r + x.primeFactors.card) := by
      rw [card_divisors_three_pow_mul_sq hsq₀ hcop3_L₀, h2e_add_one, pow_add]
    rw [hdiv_card]
    have hexp : r + x.primeFactors.card ≤ 2 * e := by
      omega
    exact dvd_trans (Nat.pow_dvd_pow 3 hexp) (dvd_mul_right (3 ^ (2 * e)) (x ^ 2))
  exact ⟨n, hr_lt_n, hn_ref, hnp1_ref⟩

end RefactorablePairs

namespace RefactorableNumber

/-- Sanity check: $1$ and $2$ form the smallest consecutive refactorable pair. -/
theorem isRefactorable_one_and_two : Nat.IsRefactorable 1 ∧ Nat.IsRefactorable 2 := by
  decide

/-- Sanity check: $8$ ($\tau(8) = 4 \mid 8$) and $9$ ($\tau(9) = 3 \mid 9$) are refactorable. -/
theorem isRefactorable_eight_and_nine : Nat.IsRefactorable 8 ∧ Nat.IsRefactorable 9 := by
  decide

/-- Sanity check: $1520 = 2^4 \cdot 5 \cdot 19$ ($\tau(1520) = 20 \mid 1520$) and
$1521 = 3^2 \cdot 13^2$ ($\tau(1521) = 9 \mid 1521$) are refactorable. -/
theorem isRefactorable_1520_and_1521 : Nat.IsRefactorable 1520 ∧ Nat.IsRefactorable 1521 := by
  constructor
  · refine ⟨by decide, ?_⟩
    have h1520 : (1520 : ℕ) = 2 ^ 4 * (5 ^ 1 * 19 ^ 1) := by norm_num
    rw [h1520,
      Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (2 ^ 4) (5 ^ 1 * 19 ^ 1)),
      Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (5 ^ 1) (19 ^ 1)),
      Nat.divisors_prime_pow Nat.prime_two,
      Nat.divisors_prime_pow (by decide : Nat.Prime 5),
      Nat.divisors_prime_pow (by decide : Nat.Prime 19)]
    simp only [Finset.card_map, Finset.card_range]
    decide
  · refine ⟨by decide, ?_⟩
    have h1521 : (1521 : ℕ) = 3 ^ 2 * 13 ^ 2 := by norm_num
    rw [h1521,
      Nat.Coprime.card_divisors_mul (by decide : Nat.Coprime (3 ^ 2) (13 ^ 2)),
      Nat.divisors_prime_pow Nat.prime_three,
      Nat.divisors_prime_pow (by decide : Nat.Prime 13)]
    simp only [Finset.card_map, Finset.card_range]
    decide

/-- **Effective Quantitative Consecutive Refactorable Pairs Theorem:**
For every natural number $r$, there exists $n > r$ such that both $n$ and $n + 1$ are
refactorable. -/
theorem exists_consecutive_refactorable_gt (r : ℕ) :
    ∃ n : ℕ, r < n ∧ n.IsRefactorable ∧ (n + 1).IsRefactorable := by
  obtain ⟨n, hgt, hn, hnp1⟩ :=
    RefactorablePairs.exists_consecutive_refactorable_of_ge_25 (max r 25) (le_max_right r 25)
  exact ⟨n, lt_of_le_of_lt (le_max_left r 25) hgt, hn, hnp1⟩

/-- **Colton's Conjecture (1999, Conjecture 2):** Infinitely many positive integers $n$ satisfy
both $n$ and $n + 1$ refactorable. -/
theorem infinitely_many_consecutive_refactorable_pairs :
    {n : ℕ | n.IsRefactorable ∧ (n + 1).IsRefactorable}.Infinite :=
  Set.infinite_of_forall_exists_gt fun r => by
    obtain ⟨n, hgt, hn, hnp1⟩ := exists_consecutive_refactorable_gt r
    exact ⟨n, ⟨hn, hnp1⟩, hgt⟩

end RefactorableNumber
