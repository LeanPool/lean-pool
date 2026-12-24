/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Nilpotent.NiltestBasepointNormalization
public import LeanPool.OrdinaryChowla.Progressions.Polynomial.AdaptedPolynomialSubstitution

/-! # Slowing a filtration for a bounded-degree logarithm

Dividing the layer index by a fixed integer (rounded up) preserves the
Lie-bracket condition. The corresponding nilmanifold uses exactly the
same basis and lattice. This lets us lift arbitrary low-degree polynomials
into the resulting model without adapting their individual coefficients.
-/

@[expose] public noncomputable section

open OAI.Erdos3 Module
open scoped TensorProduct
namespace Chowla.Horizontal

variable {L : Type*} [LieRing L] [LieAlgebra ℚ L] {s d : ℕ}

/-- Original layer index corresponding to a level of the slowed filtration. -/
def level (t i : ℕ) : ℕ := i.pred / (t + 1) + 1

theorem level_le {t i j : ℕ} (hj : 0 < j) : level t i ≤ j ↔ i ≤ j * (t + 1) := by
  rw [level, Nat.succ_le_iff, Nat.div_lt_iff_lt_mul (show 0 < t + 1 by omega)]
  have h := Nat.mul_pos hj (show 0 < t + 1 by omega)
  cases i <;> simp only [Nat.pred_zero, Nat.pred_succ] <;> omega

theorem level_add (t i j : ℕ) : level t (i + j) ≤ level t i + level t j := by
  have h (i : ℕ) : 0 < level t i := Nat.succ_pos _
  have e (i : ℕ) := (level_le (t := t) (i := i) (h i)).mp le_rfl
  rw [level_le (Nat.add_pos_left (h i) _), add_mul]
  exact Nat.add_le_add (e i) (e j)

/-- Filtration with each positive level repeated `t + 1` times. -/
def slow (F : NilpotentLieFiltration L s) (t : ℕ) :
    NilpotentLieFiltration L (s * (t + 1)) where
  layer i := F.layer (level t i)
  antitone _ _ h := F.antitone (Nat.succ_le_succ
    (Nat.div_le_div_right (Nat.pred_le_pred h)))
  one_eq_top := by simpa [level] using F.one_eq_top
  lie_mem {i j _ _} ha hb := F.antitone (level_add t i j) (F.lie_mem ha hb)
  terminal := by simpa [level] using F.terminal

theorem slow_top (F : NilpotentLieFiltration L s) {t i : ℕ} (hi : i ≤ t + 1) :
    (slow F t).layer i = ⊤ := by
  apply top_unique
  rw [← F.one_eq_top]
  exact F.antitone ((level_le Nat.one_pos).mpr (by simpa))

/-- The same rational nilmanifold equipped with the slowed filtration. -/
def slowModel (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    RationalFilteredNilmanifold L (s * (t + 1)) d where
  filtration := slow D.filtration t
  basis := D.basis
  layerBasis i := D.layerBasis ⟨i.val / (t + 1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t + 1 by omega), add_mul, one_mul]
    omega⟩
  lattice := D.lattice.map (NilpotentLieBCHGroup.changeStep D.filtration.lowerCentralSeries_eq_bot
    (slow D.filtration t).lowerCentralSeries_eq_bot).toMonoidHom
  grid := D.grid
  grid_pos := D.grid_pos
  inner_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.inner_grid
  outer_grid := by
    rw [bchSubgroupCoordinates_changeStep]
    exact D.outer_grid

theorem slowModel_geometry (D : RationalFilteredNilmanifold L s d) (t : ℕ)
    {p : ℝ} (hD : D.GeometryComplexityLE p) :
    (slowModel D t).GeometryComplexityLE p := by
  refine ⟨hD.1, hD.2.1, hD.2.2.1, fun i j k => ?_⟩
  exact hD.2.2.2 ⟨i.val / (t + 1), by
    rw [Nat.div_lt_iff_lt_mul (show 0 < t + 1 by omega), add_mul, one_mul]
    omega⟩ j k

theorem slowModel_lattice (D : RationalFilteredNilmanifold L s d) (t : ℕ) :
    (slowModel D t).lattice ≤ D.lattice.comap
      (NilpotentLieBCHGroup.mapOfSteps
        (hL := (slowModel D t).filtration.lowerCentralSeries_eq_bot)
        (hM := D.filtration.lowerCentralSeries_eq_bot) (LieHom.id : L →ₗ⁅ℚ⁆ L)) := by
  intro g hg
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp hg
  exact hx

open Finset

/-- Unit weight of the polynomial variable. -/
abbrev wt (_ : Unit) := (1 : ℕ)

variable {t : ℕ}

/-- One-variable polynomial with values in the rational Lie algebra. -/
abbrev Log (L : Type*) [AddCommGroup L] [Module ℚ L] := VectorPolynomial Unit ℚ L

/-- Evaluation of the logarithm polynomial at an integer. -/
abbrev valAt (f : Log L) (n : ℕ) : L :=
  VectorPolynomial.eval (fun _ => (n : ℚ)) f

/-- Group element obtained by evaluating the polynomial orbit at `n`. -/
def atN {F : NilpotentLieFiltration L s} (f : F.PolynomialOrbit wt) (n : ℕ) : F.Group :=
  F.polynomialOrbitEval wt (fun _ => (n : ℤ)) f

@[simp] theorem atN_coord {F : NilpotentLieFiltration L s}
    (f : F.PolynomialOrbit wt) (n : ℕ) : (atN f n).coord = valAt f.log n := by
  simp only [atN, NilpotentLieFiltration.polynomialOrbitEval_coord, Int.cast_natCast, valAt]

/-- Degree bound for a polynomial in the variable of weight one. -/
abbrev Degree (i : ℕ) (f : Log L) : Prop := VectorPolynomial.DegreeLE wt i f

theorem adapted_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log L} (h : Degree t f) : (slow F t).Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  intro a
  rcases le_or_gt (Finsupp.weight wt a) t with ht | ht
  · rw [slow_top F (Nat.le_succ_of_le ht)]
    trivial
  · rw [h a ht]
    exact Submodule.zero_mem _

theorem adapted_real_slow (F : NilpotentLieFiltration L s) {t : ℕ}
    {f : Log (ℝ ⊗[ℚ] L)} (h : Degree t f) :
    (slow F t).realification.Adapted wt f := by
  rw [NilpotentLieFiltration.adapted_iff_coefficients]
  exact (slow F.realification t |>.adapted_iff_coefficients wt f).mp
    (adapted_slow F.realification h)

theorem degree_mono {f : Log L} (h : Degree s f) (hst : s ≤ t) : Degree t f :=
  fun α hα => h α (hst.trans_lt hα)

theorem degree_add {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f + g) := by
  intro α hα
  rw [map_add, Finsupp.add_apply, hf α hα, hg α hα, zero_add]

theorem degree_sub {f g : Log L} (hf : Degree s f) (hg : Degree s g) :
    Degree s (f - g) := by
  intro α hα
  rw [map_sub, Finsupp.sub_apply, hf α hα, hg α hα, zero_sub, neg_zero]

/-- Logarithm polynomial assembled from coefficients up to degree `s`. -/
def polyLog (s : ℕ) (a : ℕ → L) : Log L :=
  ∑ i ∈ range (s + 1), VectorPolynomial.monomial (Finsupp.single () i) (a i)

theorem degree_polyLog (s : ℕ) (a : ℕ → L) : Degree s (polyLog s a) := by
  classical
  intro α hα
  simp only [polyLog, map_sum, Finsupp.finsetSum_apply]
  refine sum_eq_zero (fun i hi => ?_)
  have hn : Finsupp.single () i ≠ α := by
    rintro rfl
    have : i ≤ s := Nat.le_of_lt_succ (mem_range.mp hi)
    simp [Finsupp.weight_single, wt, this.not_gt] at hα
  simp [hn]

theorem valAt_polyLog (s : ℕ) (a : ℕ → L) (n : ℕ) :
    valAt (polyLog s a) n = ∑ i ∈ range (s + 1), (n : ℚ) ^ i • a i := by
  unfold valAt polyLog
  rw [map_sum]
  exact sum_congr rfl (fun i _ => by
    rw [VectorPolynomial.eval_monomial, Finsupp.prod_single_index (by simp)])

theorem eq_polyLog {f : Log L} (hf : Degree s f) :
    f = polyLog s (fun i => VectorPolynomial.coefficients f (Finsupp.single () i)) := by
  classical
  apply VectorPolynomial.coefficients.injective
  ext α
  let j := α ()
  have he : Finsupp.single () j = α := by
    apply Finsupp.ext
    intro u
    cases u
    simp [j]
  rw [polyLog, map_sum, Finsupp.finsetSum_apply, sum_eq_single j]
  · simp [he]
  · intro i _ hi
    have hi' : Finsupp.single () i ≠ α := by
      intro h
      apply hi
      exact (Finsupp.single_eq_same.symm.trans (congrArg (fun t : Unit →₀ ℕ => t ()) h))
    simp [hi']
  · intro hj
    have hj' : s < j := Nat.lt_of_succ_le (not_lt.mp (mt mem_range.mpr hj))
    have ha : s < Finsupp.weight wt α := by
      rw [← he]
      simpa [Finsupp.weight_single, wt]
    simp [he, hf α ha]

end Chowla.Horizontal
