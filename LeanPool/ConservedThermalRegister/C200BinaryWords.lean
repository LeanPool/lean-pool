/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DenseQuot
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.PrimitiveElement

/-! # Polynomial-basis field words and metered binary arithmetic
The executable objects are vectors of ZMod 2 or sums of at most polynomially many bits.
AdjoinRoot is only their mathematical interpretation, never the implementation of a bit step. -/

@[expose] public section

namespace C200.Coding.Resource.Binary
open Finset Polynomial
/-- A binary coefficient with addition given by XOR. -/
abbrev Bit := ZMod 2
/-- A fixed-width vector of binary coefficients, ordered from the constant term upward. -/
abbrev Word (w : ℕ) := Vector Bit w
/-- Zero-extended lookup in a binary coefficient word. -/
def atBit {w : ℕ} (a : Word w) (j : ℕ) : Bit := if h : j < w then a[j] else 0
/-- Monic modulus including its implicit high bit. -/
noncomputable def modulus {w : ℕ} (g : Word w) : Bit[X] := X ^ w + vpoly g
private theorem deg_lt {w : ℕ} (g : Word w) : (vpoly g).degree < (w : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).mpr (fun _ h => coeff_poly_ge _ h)
theorem mod_monic {w : ℕ} (g : Word w) : (modulus g).Monic := monic_X_pow_add (deg_lt g)
theorem mod_degree {w : ℕ} (g : Word w) : (modulus g).degree = (w : WithBot ℕ) := by
  unfold modulus
  rw [degree_add_eq_left_of_degree_lt (by simpa using deg_lt g), degree_X_pow]
/-- Interpret a word in the genuine quotient; used only in the correctness argument. -/
noncomputable def val {w : ℕ} (g a : Word w) : AdjoinRoot (modulus g) := AdjoinRoot.mk _ (vpoly a)
/-- The polynomial-basis words represent the native quotient uniquely and exhaustively. -/
theorem word_bijective {w : ℕ} (g : Word w) : Function.Bijective (val g) := by
  have rem (v : Word w) : vpoly v %ₘ modulus g = vpoly v :=
    (modByMonic_eq_self_iff (mod_monic g)).mpr ((mod_degree g).symm ▸ deg_lt v)
  constructor
  · intro a b h
    have eq := congrArg (AdjoinRoot.modByMonicHom (mod_monic g)) h
    simp only [val, AdjoinRoot.modByMonicHom_mk, rem] at eq
    ext i h1
    have hi := congrArg (fun p : Bit[X] => p.coeff i) eq
    simpa [vector_coeff, h1] using hi
  · intro z
    let r := AdjoinRoot.modByMonicHom (mod_monic g) z
    refine ⟨Vector.ofFn (fun i : Fin w => r.coeff i.val), ?_⟩
    have dr : r.degree < (w : WithBot ℕ) := by
      obtain ⟨p, rfl⟩ := AdjoinRoot.mk_surjective z
      simpa [r, ←mod_degree g] using degree_modByMonic_lt p (mod_monic g)
    have hv : vpoly (Vector.ofFn (fun i : Fin w => r.coeff i.val)) = r := by
      ext j
      by_cases hj : j < w
      · simp [vector_coeff, hj]
      · simp [vector_coeff, hj, (degree_lt_iff_coeff_zero _ _).mp dr _ (not_lt.mp hj)]
    change AdjoinRoot.mk _ _ = z
    rw [hv]; exact AdjoinRoot.mk_leftInverse (mod_monic g) z
/-- Componentwise XOR. -/
def plus {w : ℕ} (a b : Word w) : Word w := Vector.ofFn fun i => a[i] + b[i]
theorem val_plus {w : ℕ} (g a b : Word w) : val g (plus a b) = val g a + val g b := by
  unfold val; rw [←map_add]
  congr 1; ext i; by_cases hi : i < w <;> simp [plus, vector_coeff, hi]
/-- Negation of a polynomial-basis bit vector. -/
def negate {w : ℕ} (a : Word w) : Word w :=
  Vector.ofFn fun i => -a[i]
/-- Preserve only the terminal remainder of the checked dense monic division. -/
def remain {w : ℕ} (g : Word w) : (n : ℕ) → Word (n + w) → Word w × ℕ
  | 0, v => (v.cast (by omega), 0)
  | n + 1, v => let (a, c) := remain g n (lowerRow g v); (a, c + 2 * w)
private theorem remain_spec {w : ℕ} (g : Word w) (n : ℕ) (v : Word (n + w)) :
    val g (remain g n v).1 = AdjoinRoot.mk _ (vpoly v) ∧ (remain g n v).2 = 2 * n * w := by
  induction n with
  | zero =>
    simp only [remain, val, Nat.mul_zero, Nat.zero_mul, and_true]
    congr 1; ext i; by_cases hi : i < w <;> simp [vector_coeff, hi]
  | succ n ih =>
    obtain ⟨h, c⟩ := ih (lowerRow g v)
    simp only [remain, h, c]
    constructor
    · rw [row_decomposition g v, map_add, map_mul, map_mul]
      change _ = _ + (_ * (AdjoinRoot.mk (modulus g) (modulus g))) * _
      simp
    · ring
/-- The direct convolution uses only binary multiply/add and word-index lookup.
Output is padded to width 2w; this uniformizes the empty-word boundary as well. -/
def productWide {w : ℕ} (a b : Word w) : Word (w + w) := Vector.ofFn fun n =>
  ∑ i ∈ range (n.val + 1), atBit a i * atBit b (n.val - i)
private theorem wide_spec {w : ℕ} (a b : Word w) : vpoly (productWide a b) = vpoly a * vpoly b := by
  ext n
  by_cases h : n < w + w
  · rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => (vpoly a).coeff i *
    (vpoly b).coeff j) n]
    simp [vector_coeff, h, productWide, atBit]
  · rw [vector_coeff, dite_eq_right h, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (vpoly a).coeff i * (vpoly b).coeff j) n]
    symm; apply sum_eq_zero; intro j _
    by_cases hj : j < w
    · have hh : ¬ n - j < w := by omega
      simp [vector_coeff, hh]
    · simp [vector_coeff, hj]
/-- Genuine binary-word polynomial multiplication and reduction. No abstract field operation
is invoked. Scanning convolution positions plus reducing costs at most 10w² bit arithmetic ops. -/
def multiply {w : ℕ} (g a b : Word w) : Word w × ℕ :=
  let (r, c) := remain g w (productWide a b)
  (r, (∑ i ∈ range (w + w), 2 * (i + 1)) + c)
theorem multiply_spec {w : ℕ} (g a b : Word w) :
    val g (multiply g a b).1 = val g a * val g b ∧ (multiply g a b).2 ≤ 10 * w * w := by
  obtain ⟨h, c⟩ := remain_spec g w (productWide a b)
  unfold multiply
  constructor
  · rw [h, wide_spec, map_mul]; rfl
  change (∑ i ∈ range (w + w), 2 * (i + 1)) + (remain g w (productWide a b)).2 ≤ 10 * w * w
  rw [c]
  have s : (∑ i ∈ range (w + w), 2 * (i + 1)) ≤ (w + w) * (2 * (w + w)) := by
    have q (i : ℕ) (hi : i∈range (w + w)) : 2 * (i + 1) ≤ 2 * (w + w) := by
      have := mem_range.mp hi; omega
    have := sum_le_sum q
    simpa using this
  nlinarith
end C200.Coding.Resource.Binary
