/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.StepDrop.Statement
public import LeanPool.OrdinaryChowla.Progressions.Estimates.RationalPowerHeight
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.PolynomialDensityBudget

/-! # Uniform product bounds for the two outer factors -/

@[expose] public section
noncomputable section
open OAI.Erdos3 OAI.Erdos3.VectorPolynomial OAI.Erdos3.NilpotentLieBCHGroup
open scoped TensorProduct

namespace Chowla.StepDrop

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}
  (D : RationalFilteredNilmanifold L s d)

/-- The left factor varies slowly on the prescribed scale and the
right factor has a common denominator for every coordinate. -/
def Outer (H p : ℝ) (E R : PolyGroup D.filtration.realification) : Prop :=
  D.filtration.PolynomialSlowBound D.basis wt (fun _ => H) (Real.exp p) E ∧
  ∃ m : ℕ, 0 < m ∧ (m : ℝ) ≤ Real.exp p ∧ D.filtration.PolynomialRationalGrid D.basis wt m R

theorem Outer.mono {E R : PolyGroup D.filtration.realification} {p r H : ℝ}
    (h : Outer D H p E R) (hH : 0 < H) (hpr : p ≤ r) : Outer D H r E R := by
  obtain ⟨he, m, hm, hm', hr⟩ := h
  have hb := Real.exp_le_exp.mpr hpr
  exact ⟨D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH) hb _ he,
     m, hm, hm'.trans hb, hr⟩

theorem outer_lattice {p H : ℝ} (hD : D.GeometryComplexityLE p) (hH : 0 < H)
    (z : D.RealGroup) (hz : z ∈ D.realLattice) :
    Outer D H p 1 (D.filtration.realification.adaptedConstantGroupHom wt z) := by
  refine ⟨?_, D.grid, D.grid_pos, hD.2.1, ?_⟩
  · intro α i
    change |(D.basis.baseChange ℝ).repr
      (coefficients (0 : VectorPolynomial Unit ℚ (ℝ ⊗[ℚ] L)) α) i| ≤ _
    simp only [map_zero, Finsupp.zero_apply, abs_zero]
    exact div_nonneg (Real.exp_pos _).le (monomialScale_pos _ (fun _ => hH) _).le
  · exact D.filtration.polynomialRationalGrid_constant D.basis wt _ z
      (realification_subgroup_grid D.basis D.lattice D.grid D.outer_grid _ hz)

theorem split_iff {p H : ℝ} {K : LieSubalgebra ℚ L} {g : PolyGroup D.filtration.realification} :
    Split D g K H p ↔ ∃ E b R : PolyGroup D.filtration.realification,
      E * b * R = g ∧ Outer D H p E R ∧ Inside D K b := by
  constructor
  · rintro ⟨E, b, R, m, he, hE, hm, hm', hR, hb⟩
    exact ⟨E, b, R, he, ⟨hE, m, hm, hm', hR⟩, hb⟩
  · rintro ⟨E, b, R, he, ⟨hE, m, hm, hm', hR⟩, hb⟩
    exact ⟨E, b, R, m, he, hE, hm, hm', hR, hb⟩

universe u

/-- Outer factors remain controlled under composition in the indicated order. -/
def ProductLaw (s C : ℕ) : Prop :=
  ∀ {L : Type u} [LieRing L] [LieAlgebra ℚ L] {d : ℕ}
    (D : RationalFilteredNilmanifold L s d) (w : Fin d → ℕ),
    (∀ j, D.filtration.layer j = Submodule.span ℚ (D.basis '' {i | j ≤ w i})) →
    ∀ {p H : ℝ}, 0 ≤ p → 0 < H → D.GeometryComplexityLE p →
    ∀ {E E' R R' : PolyGroup D.filtration.realification},
    Outer D H p E R → Outer D H p E' R' →
    Outer D H ((p + C) ^ C) (E * E') (R' * R)

theorem product_law (s : ℕ) : ∃ C : ℕ, 2 ≤ C ∧ ProductLaw.{u} s C := by
  obtain ⟨a, _, hslow⟩ := NilpotentLieFiltration.exists_polynomial_slow_product_bound s 1 2
  obtain ⟨b, _, hrat⟩ := NilpotentLieFiltration.exists_polynomial_rational_product_bound s 2
  let P : Polynomial ℕ := 2 * Polynomial.X + 1
  obtain ⟨C, hC, hcost⟩ := exists_natPolynomial_eval_budget
    ((P + Polynomial.C a) ^ a + (P + Polynomial.C b) ^ b)
  refine ⟨C, hC, ?_⟩
  intro L _ _ d D w hw p H hp hH hD E E' R R' h h'
  obtain ⟨hE, m, hm, hmp, hR⟩ := h
  obtain ⟨hE', n, hn, hnp, hR'⟩ := h'
  let r := 2 * p + 1
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hpr : p ≤ r := by dsimp [r];linarith
  have hd : (Fintype.card (Fin d) : ℝ) ≤ r := by simpa only [Fintype.card_fin] using hD.1.trans hpr
  have hu : (Fintype.card Unit : ℝ) ≤ r := by
    simp only [Fintype.card_unit, Nat.cast_one]; dsimp [r];linarith
  have hsize : (⌈Real.exp p⌉₊:ℝ) ≤ Real.exp r := (ceil_exp_le_exp_add_one hp).trans
    (Real.exp_le_exp.mpr (by dsimp [r];linarith))
  have hbr (i j k) : RationalHeightLE (D.basis.repr ⁅D.basis i, D.basis j⁆ k) ⌈Real.exp p⌉₊ :=
    rationalHeightLE_ceil_exp (hD.2.2.1 i j k)
  have hsum : (r + a) ^ a + (r + b) ^ b ≤ (p + C) ^ C := by
    simpa [P, r, Polynomial.eval₂_pow] using hcost p hp
  have ha : (r + a) ^ a ≤ (p + C) ^ C := (le_add_of_nonneg_right (by positivity)).trans hsum
  have hb : (r + b) ^ b ≤ (p + C) ^ C := (le_add_of_nonneg_left (by positivity)).trans hsum
  have hmn : ((m * n : ℕ) : ℝ) ≤ Real.exp r := by
    rw [Nat.cast_mul]
    apply (mul_le_mul hmp hnp (Nat.cast_nonneg _) (Real.exp_pos _).le).trans
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by dsimp [r];linarith)
  obtain ⟨q, hq, hqp, _, hgrid⟩ := hrat D.filtration D.basis w hw wt (fun _ => Nat.zero_lt_one)
    _ r (one_le_ceil_exp p) hr hd hu hsize hbr (m * n) (Nat.mul_pos hm hn) hmn
  refine ⟨?_, q, hq, hqp.trans (Real.exp_le_exp.mpr hb), ?_⟩
  · have he := hslow D.filtration D.basis w hw wt (fun _ => Nat.zero_lt_one)
      _ r (one_le_ceil_exp p) hr hd hu hsize hbr (fun _ => H) (fun _ => hH) [E, E']
      (by simp) (by
        intro x hx
        refine D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH)
          (Real.exp_le_exp.mpr (show p ≤ (r + 2) ^ 1 by rw [pow_one];linarith)) _ ?_
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact hE
        · exact hE')
    simp only [List.prod_cons, List.prod_nil, mul_one] at he
    exact D.filtration.polynomialSlowBound_mono D.basis wt _ (fun _ => hH)
      (Real.exp_le_exp.mpr ha) _ he
  · have he := hgrid [R', R] (by simp) (by
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact D.filtration.polynomialRationalGrid_of_dvd D.basis wt hn (dvd_mul_left _ _) _ hR'
      · exact D.filtration.polynomialRationalGrid_of_dvd D.basis wt hm (dvd_mul_right _ _) _ hR)
    simpa only [List.prod_cons, List.prod_nil, mul_one] using he

end Chowla.StepDrop
