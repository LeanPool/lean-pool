/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ColdInputHeight

/-! # Resource statement on the very Gaussian rows used by the native code
This connects the table's concrete cached integer implementation and operand-width
bounds to the original exponentially accurate digit certificate. No binary instruction
time for an arbitrary parameter oracle is asserted. -/

@[expose] public section

namespace C200.Coding.Resource
open Filter
/-- Bit bound on the four emitted rational endpoints of the parameter names. -/
def Box.Fits (B : Box) (H : ℕ) : Prop :=
  RFit B.low H ∧ RFit B.high H ∧ RFit B.cold H ∧ RFit B.hot H
/-- Largest partial index used by the fraction-free loop for any scalar weight at b bits. -/
def coldTerms (b : ℕ) : ℕ :=
  2 * (b + (b + 1) + 4) + 2
/-- Explicit common bit envelope for every fraction-free Taylor register when a native
box is supplied to b bits and its emitted rational names fit H magnitude bits. -/
def coldWidth (b H : ℕ) : ℕ :=
  let J := 2 * (H + b + 1) + (1 + H);
  let S := coldTerms b
  S * (J + (b + 1) + S) + (S + 1)
/-- Uniform bound for real calls to the two exponential kernels at every site.
The branch that does not call the Taylor loop uses constant numbers of fixed-grid
powers of two. No height for the derived exponents, no transcendental routine assumed. -/
theorem cold_machine_registers {B : Box} {b H : ℕ} (fit : B.Fits H) (lo : 0 < B.cold)
    (hi : 0 < B.hot) (i : Sites b) (x : ℚ)
    (endpoint : x = (addressed B (site i)).1 ∨ x = (addressed B (site i)).2)
    (active : x < (b : ℚ)) (j : ℕ) (inLoop : j ≤ coldTerms b) :
    let v := taylorRegs x.num.natAbs (x.den * 2 ^ (b + 1)) j
    v.ops = 8 * j ∧
      v.t ≤ 2 ^ (coldWidth b H) ∧
        v.d ≤ 2 ^ (coldWidth b H) ∧ v.s.natAbs ≤ 2 ^ (coldWidth b H) :=
  by
  obtain ⟨q1, q2, q3, q4⟩ := fit
  obtain ⟨one, two⟩ := addressed_height q1 q2 q3 q4 i
  have nonneg : 0 ≤ x := by
    rcases endpoint with e | e <;> rw [e] <;> dsimp [addressed] <;> positivity
  have h : x.den ≤ 2 ^ (2 * (H + b + 1) + (1 + H)) := by
    rcases endpoint with e | e <;> rw [e]
    · exact one.2
    · exact two.2
  exact rawExp_work nonneg active h inLoop
/-- Every native Gaussian row used in the frozen coding theorem equals the cached
machine's integer row at all sufficiently large original block lengths. Its denominator,
site alphabet, Taylor schedule and physical digit certificate have the same b=2ML scale. -/
theorem native_certified_cached_rows {R : ℕ} (u T : Fin R → ℝ) (tp : ∀ j, 0 < T j) (τ : ℝ)
    (B : Fin R → ℕ → Box) (valid : ∀ j b, (B j b).Valid (u j) (T j) ((1 / 2 : ℚ) ^ b)) :
    ∃ M : ℕ,
      0 < M ∧
        ∀ᶠ L : ℕ in atTop,
          let b := 2 * (M * L)
          ColdOK u T τ L B b ∧
            ∀ j i,
              (((buildColdRow (B j b) b).get i : ℕ) : ℚ) / (2 : ℚ) ^ b = coldRows B b j i :=
  by
  obtain ⟨M, mp, ck⟩ := native_linear_cold_certificate u T tp τ B valid
  have grow : Tendsto (fun n : ℕ => M * n) atTop atTop :=
    tendsto_atTop_mono (fun n => by change n ≤ M * n; exact Nat.le_mul_of_pos_left _ mp)
      tendsto_id
  have ok :=
    Filter.eventually_all.mpr
      (fun j : Fin R => (grow.eventually (two_precision_schedule (tp j) (B j) (valid j))))
  refine ⟨M, mp, ?_⟩
  filter_upwards [ck, ok] with L cert params
  let b := 2 * (M * L)
  refine ⟨cert, ?_⟩
  intro j i
  have lo : 0 < (B j b).cold := (params j).1
  have hi : 0 < (B j b).hot := by exact_mod_cast (tp j).trans_le (valid j b).upper
  rw [buildColdRow_eq lo hi]
  rfl
end C200.Coding.Resource
