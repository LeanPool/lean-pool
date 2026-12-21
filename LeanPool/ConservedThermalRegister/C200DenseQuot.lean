/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.ConservedThermalRegister.C200WB

/-! # Executed dense monic division for the native Welch--Berlekamp solver

No polynomial quotient, high-level polynomial operation, noncomputable oracle, or knowledge of
the bad positions is used by the output routine. Coefficients are materialized dense vectors. -/

@[expose] public section

namespace C200.Coding.Resource
open Finset Polynomial
variable {F : Type*} [Field F] [DecidableEq F]

/-- Dense vectors denote polynomials in ascending degree. -/
noncomputable def vpoly {n : ℕ} (v : Vector F n) := poly (fun i : Fin n => v[i])
omit [DecidableEq F] in
/-- Zero-extended coefficient of the represented dense polynomial. -/
theorem vector_coeff {n : ℕ} (v : Vector F n) (j : ℕ) :
    (vpoly v).coeff j = if h : j < n then v[j] else 0 := by
  split_ifs with h
  · let i : Fin n := ⟨j, h⟩
    simp only [vpoly, poly, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [sum_eq_single i]
    · simp [i]
    · intro b _ ne
      simp only [ite_eq_right_iff]
      intro eq
      exact (ne (Fin.ext eq.symm)).elim
    · simp
  · exact coeff_poly_ge _ (Nat.le_of_not_gt h)

/-- One reverse elimination step: materialize all surviving coefficients, subtracting
the leading coefficient times the locator's t low coefficients only where needed. -/
def lowerRow {k t : ℕ} (e : Vector F t) (v : Vector F ((k + 1) + t)) : Vector F (k + t) :=
  Vector.ofFn fun i =>
    if h : k ≤ i.val then v[i.val]'(by omega) - v[k + t]'(by omega) * e[i.val - k]'(by omega)
    else v[i.val]'(by omega)
/-- Put the recovered leading coefficient at the end, preserving the lower answers. -/
def appendLead {k : ℕ} (v : Vector F k) (x : F) : Vector F (k + 1) :=
  Vector.ofFn fun i => if h : i.val < k then v[i.val] else x

/-- Executed monic quotient; the meter counts field multiply/subtract primitives.
Row scans and vector copies are separately bounded by their displayed finite widths. -/
def denseQuot {t : ℕ} (e : Vector F t) : (k : ℕ) → Vector F (k + t) → Vector F k × ℕ
  | 0, _ => (#v[], 0)
  | k + 1, v =>
    let (a, n) := denseQuot e k (lowerRow e v)
    (appendLead a (v[k + t]'(by omega)), n + 2 * t)

/-- The high window of a row has exactly t entries (including t=0). -/
theorem high_window (k t : ℕ) : ((range (k + t)).filter (fun i => k ≤ i)).card = t := by
  have hs : ((range (k + t)).filter (fun i => k ≤ i)) = Ico k (k + t) := by
    ext i; simp [and_comm]
  rw [hs, Nat.card_Ico]; omega

omit [DecidableEq F] in
/-- All input values and all zero pivots have the same exact field-operation count. -/
theorem denseQuot_count {t : ℕ} (e : Vector F t) (k : ℕ) (v : Vector F (k + t)) :
    (denseQuot e k v).2 = 2 * k * t := by
  induction k with
  | zero => simp [denseQuot]
  | succ k ih => simp [denseQuot, ih]; ring

omit [DecidableEq F] in
/-- Exact polynomial decomposition of one monic reverse reduction step. -/
theorem row_decomposition {k t : ℕ} (e : Vector F t) (v : Vector F ((k + 1) + t)) :
    vpoly v = vpoly (lowerRow e v) +
       (C (v[k + t]'(by omega)) * (X ^ t + vpoly e)) * X ^ k := by
  ext i
  simp only [coeff_add, coeff_mul_X_pow', coeff_C_mul, coeff_X_pow, vector_coeff]
  by_cases l : i < k + t
  · have lv : i < k + 1 + t := by omega
    simp only [l, lv, dite_true, lowerRow, Vector.getElem_ofFn]
    by_cases h : k ≤ i
    · have p : i - k < t := by omega
      simp [h, p, ne_of_lt p]
    · simp [h]
  · by_cases eq : i = k + t
    · subst i
      simp [show k + t < k + 1 + t by omega]
    · have n : ¬ i < k + 1 + t := by omega
      have p : t < i - k := by omega
      simp [l, n, ne_of_gt p, not_lt.mpr p.le]

omit [DecidableEq F] in
private theorem append_poly {k : ℕ} (v : Vector F k) (x : F) :
    vpoly (appendLead v x) = vpoly v + C x * X ^ k := by
  ext i
  simp only [vector_coeff, coeff_add, coeff_C_mul_X_pow]
  by_cases h : i < k
  · simp [h, show i < k + 1 by omega, appendLead, ne_of_lt h]
  · by_cases eq : i = k
    · subst i; simp [appendLead]
    · simp [h, eq, show ¬ i < k + 1 by omega]

omit [DecidableEq F] in
/-- On every numerator, the concrete vector quotient denotes Euclidean division by the
same monic locator, even on a received word beyond the unique-decoding radius. -/
theorem denseQuot_exact {t : ℕ} (e : Vector F t) (k : ℕ) (v : Vector F (k + t)) :
    vpoly (denseQuot e k v).1 = vpoly v / (X ^ t + vpoly e) := by
  let E : F[X] := X ^ t + vpoly e
  have dl : (vpoly e).degree < (t : WithBot ℕ) := (degree_lt_iff_coeff_zero _ t).mpr (fun j hj =>
    coeff_poly_ge _ hj)
  have he : E.Monic := monic_X_pow_add dl
  change _ = vpoly v / E
  rw [←divByMonic_eq_div _ he]
  induction k with
  | zero =>
    have ed : E.degree = t := by
      dsimp [E]; rw [degree_add_eq_left_of_degree_lt (by simpa using dl), degree_X_pow]
    have small : (vpoly v).degree < E.degree := by
      rw [ed, degree_lt_iff_coeff_zero]; intro n h; exact coeff_poly_ge _ (by omega)
    rw [(divByMonic_eq_zero_iff he).mpr small]
    simp [denseQuot, vpoly, poly]
  | succ k ih =>
    simp only [denseQuot, append_poly, ih]
    have h := row_decomposition e v
    change vpoly v = _ + (C _ * E) * X ^ k at h
    rw [h, add_divByMonic, show (C (v[k + t]'(by omega)) * E) * X ^ k = E * (C (v[k + t]'(by
      omega)) * X ^ k) by ring,
        mul_divByMonic_cancel_left _ he]

omit [DecidableEq F] in
private theorem ofFn_poly {k : ℕ} (f : Fin k → F) : vpoly (Vector.ofFn f) = poly f := by
  unfold vpoly; congr 1; funext i; simp
/-- Return the actual decoded coefficient vector, without performing polynomial division
in an abstract field-polynomial object. Only the received word is supplied to the algorithm. -/
def wbMessage {n : ℕ} (k t : ℕ) (a y : Fin n → F) : Vector F k × ℕ :=
  let z := wbSolve k t a y
  denseQuot (Vector.ofFn (locatorCoeffs z)) k (Vector.ofFn (numeratorCoeffs z))

/-- The materialized dense quotient of the computed locator solution is exactly the
message polynomial in the original error model and costs 2kt field operations after the solve. -/
theorem wbMessage_recovers {n k t : ℕ} (a y : Fin n → F) (inj : Function.Injective a)
    (p : F[X]) (hp : p.natDegree < k) (S : Finset (Fin n)) (hs : S.card ≤ t)
    (h : correctOutside a y p S) (radius : k + 2 * t ≤ n) :
    vpoly (wbMessage k t a y).1 = p ∧ (wbMessage k t a y).2 = 2 * k * t := by
  constructor
  · unfold wbMessage
    rw [denseQuot_exact, ofFn_poly, ofFn_poly]
    exact wb_recovers a y inj p hp S hs h radius
  · exact denseQuot_count _ _ _
end C200.Coding.Resource
