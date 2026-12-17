/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.Localization
public import LeanPool.ConservedThermalRegister.NativePulse
public import LeanPool.ConservedThermalRegister.PulseSpectrum
public import LeanPool.ConservedThermalRegister.U3.Address

/-! # The translated sign witnesses are actual group characters of the native charge -/

@[expose] public section

namespace C200.Entropy.Pulse
open Polynomial
open C200.Entropy

/-- The unit-circle character at phase t (phases are in turns). -/
noncomputable def circlePhase (t : ℝ) : ℂ := Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I)

@[simp] theorem circle_zero : circlePhase 0 = 1 := by simp [circlePhase]
@[simp] theorem circle_unit (t : ℝ) : ‖circlePhase t‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem circle_half : circlePhase (1 / 2) = -1 := by
  unfold circlePhase
  rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring]
  exact Complex.exp_pi_mul_I

theorem circle_add (x y : ℝ) : circlePhase (x + y) = circlePhase x * circlePhase y := by
  simp [circlePhase, mul_add, add_mul, Complex.exp_add]

@[simp] theorem circle_int (k : ℤ) : circlePhase k = 1 := by
  unfold circlePhase
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast; ring

theorem circle_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    circlePhase (∑ i ∈ s, f i) = ∏ i ∈ s, circlePhase (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => simp [hj, circle_add, ih]

/-- A pulse phase evaluated on every raw integer digit in its native order. -/
noncomputable def rawChar {d : ℕ} (f : ℕ → ℤ) (x : Fin d → ℤ) : ℂ :=
  circlePhase (∑ i : Fin d, phase f (i.val + 1) * (x i : ℝ))

/-- Character evaluation on raw lifts is independent of the lift of the native charge. -/
theorem rawChar_eq_of_Q_eq {d : ℕ} (f : ℕ → ℤ) {x y : Fin d → ℤ} (h : U3.Q x = U3.Q y) :
    rawChar f x = rawChar f y := by
  obtain ⟨v, hv⟩ := pairing_descends_to_charge f x y h
  unfold rawChar
  rw [show (∑ i : Fin d, phase f (i.val + 1) * (x i : ℝ)) =
          (∑ i : Fin d, phase f (i.val + 1) * (y i : ℝ)) + (v : ℝ) by linarith,
      circle_add, circle_int, mul_one]

/-- Unique binary digit address of an actual charge, in native (shallow-first) order. -/
noncomputable def addressEquiv (n : ℕ) : (Fin n → Bool) ≃ U3.G n :=
  Equiv.ofBijective (@U3.addr n) (U3.addr_bijective n)

/-- Genuine character on the stored native group, represented using the binary address. -/
noncomputable def groupChar {n : ℕ} (f : ℕ → ℤ) (g : U3.G n) : ℂ :=
  rawChar f (fun j => U3.bit ((addressEquiv n).symm g j))

/-- The true raw coordinates give exactly the same character as the stored charge. -/
theorem groupChar_Q {n : ℕ} (f : ℕ → ℤ) (x : Fin n → ℤ) :
    groupChar f (U3.Q x) = rawChar f x := by
  apply rawChar_eq_of_Q_eq
  exact (addressEquiv n).apply_symm_apply _

/-- The revealed prefix records exactly as many deepest bits as the current index. -/
theorem prefix_length {n : ℕ} (w : Word n) (i : Fin n) : (prefixAt w i).length = i.val := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rcases w with ⟨b, w⟩
    refine Fin.cases rfl (fun j => ?_) i
    change (b :: prefixAt w j).length = j.val + 1
    simp [ih]

/-- An already-revealed prefix bit is the actual bit at that position. -/
theorem prefix_bit {n : ℕ} (w : Word n) (i : Fin n) (j : ℕ) (hj : j < (prefixAt w i).length) :
    (prefixAt w i)[j] = bitAt w ⟨j, by rw [prefix_length] at hj; omega⟩ := by
  induction n generalizing j with
  | zero => exact i.elim0
  | succ n ih =>
    rcases w with ⟨b, w⟩
    refine Fin.cases (motive := fun i => ∀ h : j < (prefixAt (n := n + 1) (b, w) i).length,
      (prefixAt (n := n + 1) (b, w) i)[j] = bitAt (n := n + 1) (b, w) ⟨j, by
        have hh := prefix_length (n := n + 1) (b, w) i; omega⟩) ?_ ?_ i hj
    · simp [prefixAt]
    · intro a h
      change j < (b :: prefixAt w a).length at h
      cases j with
      | zero => rfl
      | succ j =>
        have ha : j < (prefixAt w a).length := by simpa using h
        change (prefixAt w a)[j]'ha = bitAt w ⟨j, _⟩
        exact ih w a _ _

/-- Integer site input corresponding to a canonical deepest-first binary word. -/
def nativeBits {n : ℕ} (w : Word n) (i : Fin n) : ℤ := U3.bit (bitAt w i.rev)

/-- Product over the earlier revealed sites, truncated just before the half phase. -/
noncomputable def pulseMatrix (p : Polynomial ℤ) (i j : ℕ) : ℂ :=
  circlePhase (phase p.coeff (i + 1 - j))

/-- The matrix is a genuine unit phase, not an estimate of one. -/
theorem pulseMatrix_norm (p : Polynomial ℤ) (i j : ℕ) : ‖pulseMatrix p i j‖ = 1 := circle_unit _

/-- The character factor for bit position `j` in row `i`. A zero or out-of-range bit contributes
one. -/
noncomputable def factorAt (p : Polynomial ℤ) {n : ℕ} (w : Word n) (i : Fin n) (j : ℕ) : ℂ :=
  if h : j < n then (if bitAt w ⟨j, h⟩ then pulseMatrix p i j else 1) else 1

/-- Writing the native raw character in deepest-first order makes the entire triangular matrix
explicit. -/
theorem native_product (p : Polynomial ℤ) {n : ℕ} (w : Word n) (i : Fin n) :
    rawChar (X ^ i.rev.val * p).coeff (nativeBits w) = ∏ j ∈ Finset.range n, factorAt p w i j := by
  unfold rawChar
  rw [circle_sum, ← Fin.prod_univ_eq_prod_range]
  let F : Fin n → ℂ := fun j => circlePhase (phase (X ^ i.rev.val * p).coeff (j.val + 1) *
    ((nativeBits w j : ℤ) : ℝ))
  change (∏ j : Fin n, F j) = _
  trans ∏ j : Fin n, F (Fin.revPerm j)
  · exact (Equiv.prod_comp (Fin.revPerm (n := n)) F).symm
  dsimp only [F]
  apply Finset.prod_congr rfl; intro j _
  simp only [Fin.revPerm_apply, nativeBits, Fin.rev_rev, shift_phase]
  have hn : j.rev.val + 1 - i.rev.val = i.val + 1 - j.val := by
    simp only [Fin.val_rev]; omega
  rw [hn]
  simp [U3.bit, factorAt, pulseMatrix, j.isLt]
  split <;> simp_all

private theorem factor_after (p : Polynomial ℤ) {n : ℕ} (w : Word n) (i : Fin n) (j : ℕ) (h :
  i.val < j) :
    factorAt p w i j = 1 := by
  simp [factorAt, pulseMatrix, Nat.sub_eq_zero_of_le (show i.val + 1 ≤ j by omega), phase]

private theorem factor_pivot (p : Polynomial ℤ) (one : p.coeff 0 = 1) {n : ℕ} (w : Word n) (i :
  Fin n) :
    factorAt p w i i.val = if bitAt w i then -1 else 1 := by
  simp only [factorAt, dite_eq_left i.isLt, Fin.eta, pulseMatrix, show i.val + 1 - i.val = 1 by
    omega, pivot _ one, circle_half]

private theorem factor_prefix (p : Polynomial ℤ) {n : ℕ} (w : Word n) (i : Fin n) :
    (∏ j ∈ Finset.range i.val, factorAt p w i j) = deeperPhase (pulseMatrix p) (prefixAt w i) := by
  unfold deeperPhase
  rw [← prefix_length w i, ← Fin.prod_univ_eq_prod_range]
  apply Finset.prod_congr rfl; intro j _
  have hj := (lt_of_lt_of_eq j.isLt (prefix_length w i))
  have hn : j.val < n := Nat.lt_trans hj i.isLt
  simp [factorAt, hn, prefix_bit, prefix_length]

/-- For every placement the actual charge character is precisely the triangular sign observable
whose squared mean the entropy proof bounded, not just an equal-norm surrogate. -/
theorem native_char_observable (p : Polynomial ℤ) (one : p.coeff 0 = 1) {n : ℕ} (w : Word n) (i :
  Fin n) :
    groupChar (X ^ i.rev.val * p).coeff (U3.Q (nativeBits w)) = pulseObs (fun _ => 1) (pulseMatrix
      p) w i := by
  rw [groupChar_Q, native_product]
  let k := n - (i.val + 1)
  have h : i.val + 1 + k = n := by dsimp [k]; omega
  have sep := Finset.prod_range_add (factorAt p w i) (i.val + 1) k
  rw [h] at sep; rw [sep, Finset.prod_range_succ, factor_prefix, factor_pivot _ one]
  have tail : (∏ j ∈ Finset.range k, factorAt p w i (i.val + 1 + j)) = 1 := by
    apply Finset.prod_eq_one; intro j _; exact factor_after _ _ _ _ (by omega)
  rw [tail, mul_one]; unfold pulseObs
  split <;> simp_all

end C200.Entropy.Pulse
