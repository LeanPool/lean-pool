/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200DenseSolve
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Tactic.Linarith

/-! # Executed Welch–Berlekamp recovery for the C200 outer code
The input is the received vector alone. The true error set is used only to prove
correctness. No decoding step branches on that inaccessible set. -/

@[expose] public section

namespace C200.Coding.Resource
open Polynomial Finset
variable {F : Type*} [Field F] [DecidableEq F]
/-- Dense coefficients, increasing in degree, interpreted as a polynomial. -/
noncomputable def poly {n : ℕ} (c : Fin n → F) : F[X] :=
  ∑ i, C (c i) * X ^ (i : ℕ)

omit [DecidableEq F] in
theorem eval_poly {n : ℕ} (c : Fin n → F) (x : F) :
    (poly c).eval x = ∑ i, c i * x ^ (i : ℕ) := by
  simp [poly, eval_finsetSum]

omit [DecidableEq F] in
theorem coeff_poly_ge {n : ℕ} (c : Fin n → F) {j : ℕ} (hj : n ≤ j) :
    (poly c).coeff j = 0 := by
  simp only [poly, finsetSum_coeff, coeff_C_mul, coeff_X_pow]
  apply Finset.sum_eq_zero
  intro i _
  have ne : j ≠ i.val := by have := i.isLt; omega
  simp [ne]

omit [DecidableEq F] in
theorem poly_degree {n : ℕ} (hn : 0 < n) (c : Fin n → F) : (poly c).natDegree < n := by
  have le : (poly c).natDegree ≤ n - 1 := natDegree_le_iff_coeff_eq_zero.mpr fun _ h =>
    coeff_poly_ge c (by omega)
  omega

omit [DecidableEq F] in
theorem poly_trunc {n : ℕ} (p : F[X]) (hp : p.natDegree < n) :
    poly (fun i : Fin n => p.coeff i) = p := by
  unfold poly
  exact (Fin.sum_univ_eq_sum_range _ _).trans (p.as_sum_range_C_mul_X_pow' hp).symm

/-- First k+t coefficients are the numerator. The last t are the low
coefficients of the locator; its coefficient of degree t is always one. -/
def numeratorCoeffs {a b : ℕ} (z : Vector F (a + b)) (i : Fin a) : F := z[i.castAdd b]
/-- Packed low coefficients of the monic locator. -/
def locatorCoeffs {a b : ℕ} (z : Vector F (a + b)) (i : Fin b) : F := z[i.natAdd a]

/-- Store the two coefficient blocks in one dense vector. -/
def pack {a b : ℕ} (f : Fin a → F) (g : Fin b → F) : Vector F (a + b) :=
  Vector.ofFn (Fin.addCases f g)

omit [Field F] [DecidableEq F] in
theorem pack_left {a b : ℕ} (f : Fin a → F) (g : Fin b → F) (i : Fin a) :
    (pack f g)[i.castAdd b] = f i := by
  simpa only [pack, Fin.getElem_fin, Vector.getElem_ofFn] using
    (Fin.addCases_left (motive := fun _ => F) (left := f) (right := g) i)
omit [Field F] [DecidableEq F] in
theorem pack_right {a b : ℕ} (f : Fin a → F) (g : Fin b → F) (i : Fin b) :
    (pack f g)[i.natAdd a] = g i := by
  simpa only [pack, Fin.getElem_fin, Vector.getElem_ofFn] using
    (Fin.addCases_right (motive := fun _ => F) (left := f) (right := g) i)

/-- Eagerly build one row of the affine Welch–Berlekamp matrix. -/
def wbRow (a b : ℕ) (w y : F) : Row F (a + b) :=
  ⟨pack (fun i : Fin a => w ^ i.val)
     (fun j : Fin b => -(y * w ^ j.val)), y * w ^ b⟩

omit [DecidableEq F] in
/-- Row satisfaction is exactly the polynomial error-locator equation. -/
theorem row_iff {a b : ℕ} (w y : F) (z : Vector F (a + b)) :
    dot (wbRow a b w y).coef z = (wbRow a b w y).rhs ↔
    (poly (numeratorCoeffs z)).eval w =
      y * ((X ^ b + poly (locatorCoeffs z) : F[X]).eval w) := by
  rw [dot, Fin.sum_univ_add, eval_poly, eval_add, eval_pow, eval_X, eval_poly]
  change (∑ i : Fin a, _ * numeratorCoeffs z i) + (∑ i : Fin b, _ * locatorCoeffs z i) = _ ↔ _
  simp only [wbRow, pack_left, pack_right, neg_mul, Finset.sum_neg_distrib, mul_assoc]
  have sn : (∑ i : Fin b, y * (w ^ (i : ℕ) * locatorCoeffs z i)) = y * ∑ i : Fin b,
    locatorCoeffs z i * w ^ (i : ℕ) := by
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  rw [sn]
  have sq : (∑ i : Fin a, w ^ (i : ℕ) * numeratorCoeffs z i) = ∑ i : Fin a,
    numeratorCoeffs z i * w ^ (i : ℕ) := by
    apply Finset.sum_congr rfl; intro i _; ring
  rw [sq]
  constructor <;> intro h <;> linear_combination h

omit [DecidableEq F] in
/-- Monic exact-degree locator exists even when fewer than t sites are spoiled:
zero roots padding to degree t may duplicate a symbol point, which is harmless. -/
theorem padded_witness {n k t : ℕ} (a y : Fin n → F) (p : F[X]) (hp : p.natDegree < k)
    (S : Finset (Fin n)) (hs : S.card ≤ t) (h : correctOutside a y p S) :
    ∃ E Q : F[X], E.Monic ∧ E.natDegree = t ∧ Q.natDegree < k + t ∧
      ∀ i, Q.eval (a i) = y i * E.eval (a i) := by
  let H : F[X] := ∏ i ∈ S, (X - C (a i))
  let E : F[X] := X ^ (t - S.card) * H
  have mon : H.Monic := monic_prod_X_sub_C a S
  have mh : E.Monic := (monic_X_pow _).mul mon
  have deg : E.natDegree = t := by
    dsimp [E]; rw [natDegree_mul (pow_ne_zero _ X_ne_zero) mon.ne_zero, natDegree_X_pow]
    have dh : H.natDegree = S.card := natDegree_finsetProd_X_sub_C_eq_card S a
    omega
  refine ⟨E, p * E, mh, deg, ?_, ?_⟩
  · have := natDegree_mul_le (p := p) (q := E); omega
  · intro i
    rw [eval_mul]
    by_cases hi : i ∈ S
    · have h0 : H.eval (a i) = 0 := by
        dsimp [H]; rw [eval_prod]; exact prod_eq_zero hi (by simp)
      simp [E, h0]
    · rw [h i hi]

omit [DecidableEq F] in
/-- Removing the monic top term produces the low coefficient form, including t=0. -/
theorem monic_split {t : ℕ} (E : F[X]) (hm : E.Monic) (hd : E.natDegree = t) :
    X ^ t + poly (fun j : Fin t => E.coeff j) = E := by
  have top : E.coeff t = 1 := hd ▸ hm.coeff_natDegree
  calc
    _ = (∑ j ∈ Finset.range t, C (E.coeff j) * X ^ j) + C (E.coeff t) * X ^ t := by
      rw [top, map_one, one_mul, add_comm]
      unfold poly
      rw [Fin.sum_univ_eq_sum_range (fun j => C (E.coeff j) * X ^ j) t]
    _ = E := by rw [← Finset.sum_range_succ]; exact (E.as_sum_range_C_mul_X_pow' (n := t + 1) (by
      omega)).symm

/-- Actual received equations only, without the error pattern. -/
def wbRows {n : ℕ} (k t : ℕ) (a y : Fin n → F) : List (Row F ((k + t) + t)) :=
  List.ofFn fun i => wbRow (k + t) t (a i) (y i)

/-- The obtained coefficient vector, computed by the dense solver. -/
def wbSolve {n : ℕ} (k t : ℕ) (a y : Fin n → F) := solve (wbRows k t a y)

omit [DecidableEq F] in
/-- The native finite-field matrix is consistent on all allowed error patterns. -/
theorem wb_consistent {n k t : ℕ} (a y : Fin n → F) (p : F[X]) (hp : p.natDegree < k)
    (S : Finset (Fin n)) (hs : S.card ≤ t) (h : correctOutside a y p S) :
    ∃ z, Solves (wbRows k t a y) z := by
  obtain ⟨E, Q, hm, hd, hq, eq⟩ := padded_witness a y p hp S hs h
  let z : Vector F ((k + t) + t) := pack (fun i : Fin (k + t) => Q.coeff i) (fun j : Fin t =>
    E.coeff j)
  refine ⟨z, ?_⟩
  intro r hr
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
  apply (row_iff _ _ _).mpr
  have q : numeratorCoeffs z = fun i : Fin (k + t) => Q.coeff (i : ℕ) := by
    funext i; exact pack_left _ _ i
  have e : locatorCoeffs z = fun i : Fin t => E.coeff (i : ℕ) := by
    funext i; exact pack_right _ _ i
  rw [q, e, poly_trunc Q hq, monic_split E hm hd]
  exact eq i

/-- On any allowed received word the computed numerator/locator divides to the
original message. The decoder does not enumerate words, error sets, or locators. -/
theorem wb_recovers {n k t : ℕ} (a y : Fin n → F) (inj : Function.Injective a)
    (p : F[X]) (hp : p.natDegree < k) (S : Finset (Fin n)) (hs : S.card ≤ t)
    (h : correctOutside a y p S) (radius : k + 2 * t ≤ n) :
    let z := wbSolve k t a y
    poly (numeratorCoeffs z) / (X ^ t + poly (locatorCoeffs z)) = p := by
  let z := wbSolve k t a y
  let E : F[X] := X ^ t + poly (locatorCoeffs z)
  let Q : F[X] := poly (numeratorCoeffs z)
  change Q / E = p
  have good := solve_spec (wbRows k t a y) (wb_consistent a y p hp S hs h)
  have et : E.coeff t = 1 := by simp [E, coeff_poly_ge (locatorCoeffs z) (le_refl t)]
  apply locator_div_recovers a y inj p hp S hs h radius
  constructor
  · intro is0; simp [is0] at et
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro N hN
    simp [E, coeff_poly_ge (locatorCoeffs z) hN.le, ne_of_gt hN]
  · exact poly_degree (by omega) _
  · intro i
    apply (row_iff _ _ z).mp
    exact good _ (List.mem_ofFn.mpr ⟨i, rfl⟩)

end C200.Coding.Resource
