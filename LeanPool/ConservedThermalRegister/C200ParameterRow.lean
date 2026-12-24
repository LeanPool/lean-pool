/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200ParameterCircuit

/-! # Entire signed Gaussian precomputation from raw parameter-name inputs
This is an original specimen-depth circuit bound, not a count of unit-cost Gaussian calls. -/

@[expose] public section

namespace C200.Coding.InnerBits
open C200.Coding.Resource C200.CloudOriginalWidth Finset
namespace Parameter
/-- Reading a computed word into a wider gate input needs no decode/re-encode algorithm:
the wires are identical up to high-order zero padding. -/
theorem rewire {w : ℕ} {a : List Bool} (hw : a.length ≤ w) :
    word w (value a) = padRight w a := by
  induction w generalizing a with
  | zero => have e : a = [] := List.length_eq_zero_iff.mp (by omega); simp [e, word, padRight]
  | succ w ih =>
    cases a with
    |
      nil =>
      simp only [value, word, Nat.zero_mod, Nat.zero_div, padRight, List.length_nil,
        Nat.sub_zero, List.nil_append, List.replicate_succ]
      congr 1
      simpa only [value, padRight, List.length_nil, Nat.sub_zero, List.nil_append] using
        ih (a := []) (by simp)
    | cons x xs =>
      have l : xs.length ≤ w := by simpa using hw
      have mo : (x.toNat + 2 * value xs) % 2 = x.toNat := by cases x <;> simp
      have di : (x.toNat + 2 * value xs) / 2 = value xs := by cases x <;> simp; omega
      simp only [word, value, mo, di, ih l, padRight, List.cons_append, List.length_cons,
        Nat.add_sub_add_right]
      cases x <;> rfl
/--
The input for the lower bound on the weight uses the farther endpoint and cold temperature;
the upper bound on the weight uses the nearer endpoint and hot temperature. -/
def boxCells (B : Box) (b H : ℕ) : Cells b :=
  SiteArray.build
    (fun i =>
      (endpoint B (site i) B.cold (H + b + 1) b true false,
        endpoint B (site i) B.hot (H + b + 1) b false true))
/-- Total fee of the actual full cache, including the end-to-end signed array normalization.
-/
def boxFee (H b : ℕ) : ℕ :=
  (2 * b + 1) * (endpointFee (H + b + 1) b true + endpointFee (H + b + 1) b false) +
    coldPostFee b
/-- The complete physical row consumes only a rational box for u,T and input bit heights. -/
theorem box_row {B : Box} {H b : ℕ} (fit : B.Fits H) (lo : 0 < B.cold) (hi : 0 < B.hot) :
    let out := rowCircuit (boxCells B b H)
    (∀ i, value (out.rows.get i) = filled (nativeCell B b b) (2 ^ b) i) ∧
      out.pay ≤ boxFee H b :=
  by
  have low (i : Sites b) := endpoint_ok lo (input_fit fit fit.2.2.1 i) b true false
  have high (i : Sites b) := endpoint_ok hi (input_fit fit fit.2.2.2 i) b false true
  have cv : Cells.Valid (boxCells B b H) (fixedCell B b) :=
    by
    constructor
    · intro i; rw [boxCells, SiteArray.get_build]; exact (low i).1
    · intro i; rw [boxCells, SiteArray.get_build]; exact (high i).1
    · intro i; rw [boxCells, SiteArray.get_build]; exact (low i).2.1
    · intro i; rw [boxCells, SiteArray.get_build]; exact (high i).2.1
    · exact fixedCell_size lo hi b
  obtain ⟨values, cost⟩ := rowCircuit_ok cv
  constructor
  · intro i; rw [← buildColdRow_eq lo hi]
    have eq : (SiteArray.build (fixedCell B b)).get = fixedCell B b := by
      funext j
      rw [SiteArray.get_build]
    simp only [buildColdRow, SiteArray.get_build, eq]; exact values i
  · apply cost.trans; apply Nat.add_le_add_right
    have c :
      (∑ i, (((boxCells B b H).get i).1.pay + ((boxCells B b H).get i).2.pay)) ≤
        ∑ _i : Sites b, (endpointFee (H + b + 1) b true + endpointFee (H + b + 1) b false) :=
      by
      apply sum_le_sum; intro i _; simp only [boxCells, SiteArray.get_build]
      exact Nat.add_le_add (low i).2.2 (high i).2.2
    have n : Fintype.card (Sites b) = 2 * b + 1 := by simp [Sites, Nat.mul_comm]
    simpa only [sum_const, card_univ, n, nsmul_eq_mul, Nat.cast_id] using c
/-- Elementary monotonicity of the fixed low/high circuits' displayed polynomial bounds. -/
theorem boxFee_mono {H H' b b' : ℕ} (hh : H ≤ H') (hb : b ≤ b') : boxFee H b ≤ boxFee H' b' :=
  by
  unfold boxFee endpointFee nativeExpFee kernelFee taylorWidth stepFee mulFee addFee
    projectFee squarePay coldPostFee cacheWidth divFee scanFee
  dsimp only [cacheWidth]
  gcongr
/--
At original logarithmic width, all signed Gaussian probability digits and the complete gate charges
are polynomial in original d at fixed parameter names and fixed rate constants. No assumptions are
placed on the height, computation, or conditioning of derived exponents or Gaussian cells. -/
theorem original_parameter_row {B : Box} {b H K M A E d : ℕ} (fit : B.Fits H)
    (lo : 0 < B.cold) (hi : 0 < B.hot) (precision : b ≤ K * (((d + 1).log2 + 1) * M))
    (name_bits : H ≤ A * (b + 1) ^ E) :
    let Q := (2 * (d + 1)) ^ (K * M);
    let out := rowCircuit (boxCells B b H)
    (∀ i, value (out.rows.get i) = filled (nativeCell B b b) (2 ^ b) i) ∧
      2 ^ b ≤ Q ∧ out.pay ≤ boxFee (A * (Q + 1) ^ E) Q :=
  by
  have q : 2 ^ b ≤ (2 * (d + 1)) ^ (K * M) := by
    simpa using packed_address_count_le 1 K M d b precision
  have w := Nat.lt_two_pow_self.le.trans q
  have n :=
    name_bits.trans (Nat.mul_le_mul_left A (Nat.pow_le_pow_left (Nat.add_le_add_right w 1) E))
  exact ⟨(box_row fit lo hi).1, q, (box_row fit lo hi).2.trans (boxFee_mono n w)⟩
end Parameter
end C200.Coding.InnerBits
