/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module

public import LeanPool.WeightedClockIdentifiability.Compatible31PhysicalQx

/-!
# Actual local31 competitors satisfy the three initial quadratics

The only observation hypothesis is the accepted raw `Compatible31`, with
observed nonflatness. Five measured nonzero products justify the actual
coordinate divisions and the leading/constant coefficient guards. In
particular the Qq/Qz equations and the row relation are conclusions.

This is a necessary-identity sublemma for the source's finite connected simple
bidirected models. The accepted physical structure also permits labelled
channels; no broader local31 certificate or realizability claim is made here.
Fixed-weight reduction, eight-address coverage, matrix parametrization,
remainder sources, and the edge32 adapter are separate obligations.
-/

@[expose] public section

namespace C109DRE20.Compatible31PhysicalQuadratics

open Polynomial
open CXS6106n.ObservationSeparation CXS6106n.TwoPortForests
open CXS6106n.ActualTwoPort29 CXS6106n.ActualTwoPort29.PhysicalTwoPort
open C109DRE20.Compatible31PhysicalQx C109DRE20.PhysicalQx

noncomputable section

/-- The two ratios use only extracted observed principal minors. -/
def dataA (d : ObservationTable (Fin 5)) : ℝ :=
  extractedMinorB d 1 2 / extractedMinorB d 0 1

/-- The physical `B` data used in the quadratic reconstruction. -/
def dataB (d : ObservationTable (Fin 5)) : ℝ :=
  extractedMinorB d 0 2 / extractedMinorB d 0 1

/-- The literal q polynomial of DRE20 equation (20.7). -/
def Qq (d : ObservationTable (Fin 5)) : Polynomial ℝ :=
  C (dataB d * extractedProductB d 0 3) * X ^ 2 +
    C (extractedProductB d 2 3 - dataA d * extractedProductB d 0 3 -
      dataB d * extractedProductB d 1 3) * X +
    C (dataA d * extractedProductB d 1 3)

/-- The literal z polynomial of DRE20 equation (20.7). -/
def Qz (d : ObservationTable (Fin 5)) : Polynomial ℝ :=
  C (dataB d * extractedProductB d 0 4) * X ^ 2 +
    C (extractedProductB d 2 4 - dataA d * extractedProductB d 0 4 -
      dataB d * extractedProductB d 1 4) * X +
    C (dataA d * extractedProductB d 1 4)

private theorem transfer_minor01 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinor₂ (transfer r T) 0 1 = r.s1 * r.s2 * green12 T := by
  unfold principalMinor₂ green12
  simp only [Matrix.det_fin_two, Matrix.submatrix_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [transfer_apply, Fin.sum_univ_succ]
  simp [rateRows, incidence]
  ring

private theorem transfer_minor02 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinor₂ (transfer r T) 0 2 = r.s1 * r.k21 * green12 T := by
  rw [← beta02_factor]
  simp [principalMinor₂, beta02, block2, Matrix.det_fin_two, Matrix.submatrix]

private theorem transfer_minor12 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ) :
    principalMinor₂ (transfer r T) 1 2 = r.s2 * r.k12 * green12 T := by
  rw [← beta12_factor]
  simp [principalMinor₂, beta12, block2, Matrix.det_fin_two, Matrix.submatrix]

private theorem transfer_row2_weighted (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (j : Fin 5) :
    r.s1 * r.s2 * transfer r T 2 j =
      -(r.k12 * r.s2) * transfer r T 0 j +
        (r.k21 * r.s1) * transfer r T 1 j := by
  fin_cases j <;>
    simp only [transfer_apply, Fin.sum_univ_succ] <;>
    simp [rateRows, incidence] <;>
    ring

private theorem transfer_incidence2 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 5) :
    transfer r T i 2 = transfer r T i 1 - transfer r T i 0 := by
  fin_cases i <;>
    simp only [transfer_apply, Fin.sum_univ_succ] <;>
    simp [rateRows, incidence] <;>
    ring

private theorem transfer_incidence4 (r : Rates ℝ) (T : Matrix (Fin 3) (Fin 3) ℝ)
    (i : Fin 5) :
    transfer r T i 4 = transfer r T i 3 - transfer r T i 2 := by
  fin_cases i <;>
    simp only [transfer_apply, Fin.sum_univ_succ] <;>
    simp [rateRows, incidence] <;>
    ring

variable {n : ℕ} {E : Type*} [Fintype E] [DecidableEq E]

/-- Positive physical Green minors identify the data ratios with rate ratios,
and the actual transfer derives the weighted row and both incidence relations.
None of these identities is a field of raw compatibility. -/
theorem compatible31_transfer_relations (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized) :
    dataA D.normalized = m.rates.k12 / m.rates.s1 ∧
    dataB D.normalized = m.rates.k21 / m.rates.s2 ∧
    (∀ j, m.B 2 j = -dataA D.normalized * m.B 0 j + dataB D.normalized * m.B 1 j) ∧
    (∀ i, m.B i 2 = m.B i 1 - m.B i 0) ∧
    (∀ i, m.B i 4 = m.B i 3 - m.B i 2) := by
  have he := compatible31_extracts_invariants D m hc hflat
  have hm01 : extractedMinorB D.normalized 0 1 =
      m.rates.s1 * m.rates.s2 * green12 m.T := by
    rw [← (he.2 0 1 (by decide)).2.1, m.numerator_factor, transfer_minor01]
  have hm02 : extractedMinorB D.normalized 0 2 =
      m.rates.s1 * m.rates.k21 * green12 m.T := by
    rw [← (he.2 0 2 (by decide)).2.1, m.numerator_factor, transfer_minor02]
  have hm12 : extractedMinorB D.normalized 1 2 =
      m.rates.s2 * m.rates.k12 * green12 m.T := by
    rw [← (he.2 1 2 (by decide)).2.1, m.numerator_factor, transfer_minor12]
  have hp := m.transfer_positive
  have hs1ne := ne_of_gt hp.s1
  have hs2ne := ne_of_gt hp.s2
  have hgne := ne_of_gt hp.green12
  have ha : dataA D.normalized = m.rates.k12 / m.rates.s1 := by
    simp only [dataA, hm01, hm12]
    field_simp
  have hb : dataB D.normalized = m.rates.k21 / m.rates.s2 := by
    simp only [dataB, hm01, hm02]
    field_simp
  refine ⟨ha, hb, ?_, ?_, ?_⟩
  · intro j
    have hrow : m.rates.s1 * m.rates.s2 * m.B 2 j =
        -(m.rates.k12 * m.rates.s2) * m.B 0 j +
          (m.rates.k21 * m.rates.s1) * m.B 1 j := by
      rw [m.numerator_factor]
      exact transfer_row2_weighted m.rates m.T j
    rw [ha, hb]
    field_simp [hs1ne, hs2ne]
    linear_combination hrow
  · intro i
    rw [m.numerator_factor]
    exact transfer_incidence2 m.rates m.T i
  · intro i
    rw [m.numerator_factor]
    exact transfer_incidence4 m.rates m.T i

/-- A columnwise cleared identity uses products and the derived row/incidence
relations only; dividing by U is deferred until its guard is proved. -/
private theorem cleared_pair_identity (a b U W V Y : ℝ) :
    b * (U * V) * W ^ 2 +
      (((-a * U + b * W) * (Y - V)) - a * (U * V) - b * (W * Y)) * W * U +
      a * (W * Y) * U ^ 2 = 0 := by ring

private theorem pair_root (a b : ℝ) (B : Matrix (Fin 5) (Fin 5) ℝ)
    (t : Fin 5) (p0 p1 p2 : ℝ)
    (hrow : B 2 t = -a * B 0 t + b * B 1 t)
    (hinc : B t 2 = B t 1 - B t 0)
    (hp0 : B 0 t * B t 0 = p0) (hp1 : B 1 t * B t 1 = p1)
    (hp2 : B 2 t * B t 2 = p2) (hU : B 0 t ≠ 0) :
    b * p0 * (B 1 t / B 0 t) ^ 2 +
      (p2 - a * p0 - b * p1) * (B 1 t / B 0 t) + a * p1 = 0 := by
  have hclear : b * p0 * (B 1 t)^2 +
      (p2 - a * p0 - b * p1) * B 1 t * B 0 t + a * p1 * (B 0 t)^2 = 0 := by
    rw [← hp0, ← hp1, ← hp2, hrow, hinc]
    exact cleared_pair_identity a b (B 0 t) (B 1 t) (B t 0) (B t 1)
  field_simp [hU]
  linear_combination hclear

private theorem entries_ne_of_product (x y p : ℝ) (h : x * y = p) (hp : p ≠ 0) :
    x ≠ 0 ∧ y ≠ 0 := by
  exact mul_ne_zero_iff.mp (h ▸ hp)

/-- Every raw-compatible actual physical competitor satisfies the literal
Qq and Qz equations, with safe nonzero coordinates from measured products.
No rationality, q/z positivity, target equation, or root guess is assumed. -/
theorem compatible31_forces_Qq_Qz (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp03 : extractedProductB D.normalized 0 3 ≠ 0)
    (hp13 : extractedProductB D.normalized 1 3 ≠ 0)
    (hp04 : extractedProductB D.normalized 0 4 ≠ 0)
    (hp14 : extractedProductB D.normalized 1 4 ≠ 0) :
    m.B 0 3 ≠ 0 ∧ m.B 0 4 ≠ 0 ∧
    m.B 1 3 / m.B 0 3 ≠ 0 ∧ m.B 1 4 / m.B 0 4 ≠ 0 ∧
    m.B 0 4 = m.B 0 3 + (extractedDiagonalB D.normalized 0 - m.B 0 1) ∧
    (Qq D.normalized).eval (m.B 1 3 / m.B 0 3) = 0 ∧
    (Qz D.normalized).eval (m.B 1 4 / m.B 0 4) = 0 := by
  have he := compatible31_extracts_invariants D m hc hflat
  have hr := compatible31_transfer_relations D m hc hflat
  have h03 := (he.2 0 3 (by decide)).2.2.2
  have h13 := (he.2 1 3 (by decide)).2.2.2
  have h23 := (he.2 2 3 (by decide)).2.2.2
  have h04 := (he.2 0 4 (by decide)).2.2.2
  have h14 := (he.2 1 4 (by decide)).2.2.2
  have h24 := (he.2 2 4 (by decide)).2.2.2
  have hu := (entries_ne_of_product _ _ _ h03 hp03).1
  have hv := (entries_ne_of_product _ _ _ h04 hp04).1
  have hw := (entries_ne_of_product _ _ _ h13 hp13).1
  have hy := (entries_ne_of_product _ _ _ h14 hp14).1
  refine ⟨hu, hv, div_ne_zero hw hu, div_ne_zero hy hv, ?_, ?_, ?_⟩
  · rw [hr.2.2.2.2 0, hr.2.2.2.1 0, (he.1 0).2]
    ring
  · simpa only [Qq, eval_add, eval_mul, eval_C, eval_X, eval_pow] using
      pair_root (dataA D.normalized) (dataB D.normalized) m.B 3 _ _ _
        (hr.2.2.1 3) (hr.2.2.2.1 3) h03 h13 h23 hu
  · simpa only [Qz, eval_add, eval_mul, eval_C, eval_X, eval_pow] using
      pair_root (dataA D.normalized) (dataB D.normalized) m.B 4 _ _ _
        (hr.2.2.1 4) (hr.2.2.2.1 4) h04 h14 h24 hv

/-- Coefficients are the source's exact leading and constant expressions. -/
theorem initial_quadratic_coefficients (d : ObservationTable (Fin 5)) :
    (Qx d).coeff 2 = dataA d ∧
    (Qx d).coeff 0 = dataB d * extractedProductB d 0 1 ∧
    (Qq d).coeff 2 = dataB d * extractedProductB d 0 3 ∧
    (Qq d).coeff 0 = dataA d * extractedProductB d 1 3 ∧
    (Qz d).coeff 2 = dataB d * extractedProductB d 0 4 ∧
    (Qz d).coeff 0 = dataA d * extractedProductB d 1 4 := by
  have hx2 : (Qx d).coeff 2 = dataA d := by
    change
      (C (dataA d) * X ^ 2 -
        C (dataA d * extractedDiagonalB d 0 + dataB d * extractedDiagonalB d 1 -
          extractedDiagonalB d 2) * X + C (dataB d * extractedProductB d 0 1)).coeff 2 =
        dataA d
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  have hx0 : (Qx d).coeff 0 = dataB d * extractedProductB d 0 1 := by
    change
      (C (dataA d) * X ^ 2 -
        C (dataA d * extractedDiagonalB d 0 + dataB d * extractedDiagonalB d 1 -
          extractedDiagonalB d 2) * X + C (dataB d * extractedProductB d 0 1)).coeff 0 = _
    simp only [coeff_add, coeff_sub, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
    norm_num
  refine ⟨hx2, hx0, ?_, ?_, ?_, ?_⟩ <;>
    simp only [Qq, Qz, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C] <;>
    norm_num

/-- The initial quadratic equations and all coordinate/degree guards follow
from five measured products and the accepted actual31 physical model. -/
theorem compatible31_forces_initial_quadratics (D : Readings31) (m : PhysicalTwoPort n E)
    (hc : Compatible31 D m)
    (hflat : NonflatTable (fun e f : Fin 5 => e ≠ f) D.normalized)
    (hp01 : extractedProductB D.normalized 0 1 ≠ 0)
    (hp03 : extractedProductB D.normalized 0 3 ≠ 0)
    (hp13 : extractedProductB D.normalized 1 3 ≠ 0)
    (hp04 : extractedProductB D.normalized 0 4 ≠ 0)
    (hp14 : extractedProductB D.normalized 1 4 ≠ 0) :
    0 < dataA D.normalized ∧ 0 < dataB D.normalized ∧
    m.B 0 1 ≠ 0 ∧ m.B 0 3 ≠ 0 ∧
    m.B 1 3 / m.B 0 3 ≠ 0 ∧ m.B 1 4 / m.B 0 4 ≠ 0 ∧
    m.B 0 4 = m.B 0 3 + (extractedDiagonalB D.normalized 0 - m.B 0 1) ∧
    m.B 0 3 + (extractedDiagonalB D.normalized 0 - m.B 0 1) ≠ 0 ∧
    (Qx D.normalized).eval (m.B 0 1) = 0 ∧
    (Qq D.normalized).eval (m.B 1 3 / m.B 0 3) = 0 ∧
    (Qz D.normalized).eval (m.B 1 4 / m.B 0 4) = 0 ∧
    (Qx D.normalized).coeff 2 ≠ 0 ∧ (Qx D.normalized).coeff 0 ≠ 0 ∧
    (Qq D.normalized).coeff 2 ≠ 0 ∧ (Qq D.normalized).coeff 0 ≠ 0 ∧
    (Qz D.normalized).coeff 2 ≠ 0 ∧ (Qz D.normalized).coeff 0 ≠ 0 := by
  have hx := compatible31_forces_Qx D m hc hflat hp01
  have hqz := compatible31_forces_Qq_Qz D m hc hflat hp03 hp13 hp04 hp14
  have ha : dataA D.normalized ≠ 0 := ne_of_gt hx.1
  have hb : dataB D.normalized ≠ 0 := ne_of_gt hx.2.1
  have hcoeff := initial_quadratic_coefficients D.normalized
  refine ⟨hx.1, hx.2.1, hx.2.2.1, hqz.1, hqz.2.2.1, hqz.2.2.2.1,
    hqz.2.2.2.2.1, ?_, hx.2.2.2, hqz.2.2.2.2.2.1, hqz.2.2.2.2.2.2, ?_⟩
  · rw [← hqz.2.2.2.2.1]
    exact hqz.2.1
  · rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2.1,
      hcoeff.2.2.2.2.1, hcoeff.2.2.2.2.2]
    exact ⟨ha, mul_ne_zero hb hp01, mul_ne_zero hb hp03,
      mul_ne_zero ha hp13, mul_ne_zero hb hp04, mul_ne_zero ha hp14⟩


end
end C109DRE20.Compatible31PhysicalQuadratics
