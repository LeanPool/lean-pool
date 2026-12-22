/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200CarryTail
public import LeanPool.ConservedThermalRegister.C200MaximalInner

/-! # Quantitative tradeoffs for carry-aware packing and the outer code -/

@[expose] public section

namespace C200.Coding
open Real Filter Finset U3
open scoped Topology ENNReal
noncomputable section

/-- Each square carry window in a fixed number of read coordinates takes only
a logarithmic exponent budget in the specimen size. -/
theorem carry_logs (K d : ℕ) :
    (2 * K : ℕ) * Real.log (4 * (d : ℝ) ^ 2 + 1) ≤ 8 * K * Real.log ((d : ℝ) + 1) :=
  by
  have h : 4 * (d : ℝ) ^ 2 + 1 ≤ ((d : ℝ) + 1) ^ 4 := by
    nlinarith [sq_nonneg (d : ℝ), pow_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) 3,
      pow_nonneg (Nat.cast_nonneg d : 0 ≤ (d : ℝ)) 4, Nat.cast_nonneg (α := ℝ) d]
  have b := Real.log_le_log (by positivity : 0 < 4 * (d : ℝ) ^ 2 + 1) h
  rw [Real.log_pow] at b; norm_num at b
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg K : 0 ≤ (K : ℝ))]

/-- Logarithmic inner depth absorbs the d² true incoming-carry uncertainty
and deterministic list rounding, preserving exponential smallness of rival hits.
r,B are measured in nats/site, not bits/site. -/
theorem packing_exp (K L d m : ℕ) {r B τ : ℝ} (hB : 0 ≤ B) (hm : (m : ℝ) ≤ Real.exp (r * L))
    (hτ : r + B + 2 * τ ≤ Real.log 2) (hL : 8 * K * Real.log ((d : ℝ) + 1) ≤ τ * L) :
    2 * (2 * (m : ℝ) - 1) * (⌈Real.exp ((L : ℝ) * B)⌉₊ * (4 * (d ^ 2) + 1) ^ (2 * K) : ℕ) /
        (Fintype.card (G L) : ℝ) ≤
      8 * Real.exp (-τ * L) :=
  by
  let A := Real.exp ((L : ℝ) * B)
  let V := (4 * (d : ℝ) ^ 2 + 1)
  have Ap : 1 ≤ A := Real.one_le_exp (mul_nonneg (Nat.cast_nonneg L) hB)
  have ac : (⌈A⌉₊ : ℝ) ≤ 2 * A := by
    linarith [Nat.ceil_lt_add_one (Real.exp_nonneg ((L : ℝ) * B))]
  have vp : 0 < V := by dsimp [V]; positivity
  have ll := (carry_logs K d).trans hL
  have vol : V ^ (2 * K) ≤ Real.exp (τ * L) := by
    rw [← Real.exp_log (pow_pos vp _), Real.log_pow]; exact Real.exp_le_exp.mpr ll
  have denom : (Fintype.card (G L) : ℝ) = Real.exp ((L : ℝ) * Real.log 2) := by
    rw [Real.exp_natCast_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), ZMod.card]; push_cast; rfl
  rw [denom, div_le_iff₀ (Real.exp_pos _)]
  change 2 * (2 * (m : ℝ) - 1) * (⌈A⌉₊ * (4 * (d ^ 2) + 1) ^ (2 * K) : ℕ) ≤ _
  push_cast
  change 2 * (2 * (m : ℝ) - 1) * (↑⌈A⌉₊ * V ^ (2 * K)) ≤ _
  have term1 : 2 * (2 * (m : ℝ) - 1) ≤ 4 * Real.exp (r * L) := by linarith
  have term2 : (⌈A⌉₊ : ℝ) * V ^ (2 * K) ≤ (2 * A) * Real.exp (τ * L) :=
    mul_le_mul ac vol (pow_nonneg vp.le _) (by positivity)
  apply (mul_le_mul term1 term2 (by positivity) (by positivity)).trans
  calc
    4 * Real.exp (r * L) * (2 * A * Real.exp (τ * L)) = 8 * Real.exp ((r + B + τ) * L) := by
      dsimp [A];
      rw [show (r + B + τ) * (L : ℝ) = r * L + L * B + τ * L by ring, Real.exp_add,
        Real.exp_add];
      ring
    _ ≤ 8 * Real.exp (-τ * L) * Real.exp ((L : ℝ) * Real.log 2) :=
      by
      rw [mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact
        Real.exp_le_exp.mpr
          (by nlinarith [mul_le_mul_of_nonneg_right hτ (Nat.cast_nonneg L : 0 ≤ (L : ℝ))])

/-- A single strictly positive light/heavy decay slope works at every multiple
of the witness depth, including when one or both geometric bases vanish. -/
theorem common_slope {R k : ℕ} {u T : Fin R → ℝ} {blank : Fin R} {read : Fin (k + 1) → Fin R}
    {B : ℝ} (P : TypicalParams u T blank read B) :
    ∃ a : ℝ,
      0 < a ∧
        ∀ t : ℕ,
          rhoLeft P ^ t ≤ Real.exp (-a * (t * P.n)) ∧
            rhoRight P ^ t ≤ Real.exp (-a * (t * P.n)) :=
  by
  obtain ⟨lnn, lt₁, rnn, rt₁⟩ := rate_bases P
  let H := max (1 / 2 : ℝ) (max (rhoLeft P) (rhoRight P))
  have hp : 0 < H := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (le_max_left _ _)
  have hs : H < 1 := max_lt (by norm_num) (max_lt lt₁ rt₁)
  have nn : 0 < (P.n : ℝ) := by exact_mod_cast P.positive
  let a := -Real.log H / P.n
  refine ⟨a, div_pos (neg_pos.mpr (Real.log_neg hp hs)) nn, ?_⟩
  intro t
  have eq : Real.exp (-a * ((t : ℝ) * P.n)) = H ^ t := by
    rw [show -a * ((t : ℝ) * P.n) = t * Real.log H by dsimp [a]; field_simp, Real.exp_natCast_mul,
      Real.exp_log hp]
  rw [eq]
  exact
    ⟨pow_le_pow_left₀ lnn ((le_max_left _ _).trans (le_max_right _ _)) t,
      pow_le_pow_left₀ rnn ((le_max_right _ _).trans (le_max_right _ _)) t⟩

/-- The raw-event outer union bound gives exp(-c*d), not just exp(-c*d/log d):
the small per-inner-block probability is exp(-a*L), and a positive fraction of
the n blocks must fail. No independence between hard decoder decisions. -/
theorem outer_exponent {a γ : ℝ} (ha : 0 < a) (hγ : 0 < γ) (L n s d : ℕ)
    (hL : Real.log 2 ≤ a * γ * L / 2) (hs : γ * n ≤ (s : ℝ))
    (span : (d : ℝ) ≤ 2 * (L : ℝ) * n) :
    (2 : ℝ) ^ n * (Real.exp (-a * L)) ^ s ≤ Real.exp (-(a * γ / 4) * d) :=
  by
  rw [← Real.exp_natCast_mul, ← Real.exp_log (by norm_num : (0 : ℝ) < 2), ← Real.exp_natCast_mul, ←
    Real.exp_add]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg n : 0 ≤ (n : ℝ)),
    mul_le_mul_of_nonneg_right hs (mul_nonneg ha.le (Nat.cast_nonneg L)),
    mul_le_mul_of_nonneg_left span (mul_nonneg ha.le hγ.le)]

end
end C200.Coding
