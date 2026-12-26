/-
Copyright (c) 2026 Sébastien Sergenton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Sergenton
-/

module

public import LeanPool.WhitneyTwoIsomorphism.Fondations.IntegralConformalDecomposition

/-! # Integral Lattice Metric -/

/- Adapted from Théorie (https://github.com/s-sergenton-boop/Theorie/tree/db42eb07057354511734f0c5d3506e827d9e0de9).
   Import paths, module visibility, proof and style adjustments for Lean Pool. -/

@[expose] public section

namespace Theorie

open scoped BigOperators Matrix

section QuadraticNorm

variable {E : Type*} [Fintype E]

/-- The quadratic value of an integral vector under the lattice bilinear form. -/
def quadraticNorm (x : E → ℤ) : ℤ :=
  ∑ e, x e * x e

/-- Every vector in the lattice has even quadratic value. -/
def IsEvenLattice (L : Submodule ℤ (E → ℤ)) : Prop :=
  ∀ x ∈ L, Even (quadraticNorm x)

theorem E1_evenLattice_iff (L : Submodule ℤ (E → ℤ)) :
    IsEvenLattice L ↔ ∀ x ∈ L, ∃ n : ℤ, quadraticNorm x = 2 * n := by
  constructor
  · intro h x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by omega⟩
  · intro h x hx
    obtain ⟨n, hn⟩ := h x hx
    exact ⟨n, by omega⟩

private theorem quadraticNorm_nonneg (x : E → ℤ) : 0 ≤ quadraticNorm x := by
  have h : 0 ≤ inner ℝ (integralEmbedding x) (integralEmbedding x) := real_inner_self_nonneg
  rw [integralEmbedding_inner] at h
  exact_mod_cast h

theorem quadraticNorm_add (x y : E → ℤ) :
    quadraticNorm (x + y) = quadraticNorm x + quadraticNorm y + 2 * ∑ e, x e * y e := by
  change dotProduct (x + y) (x + y) = dotProduct x x + dotProduct y y + 2 * dotProduct x y
  rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm y x]
  ring

end QuadraticNorm
section ElementaryNorms

variable {E : Type*} [Fintype E]

theorem quadraticNorm_unitCoefficients (x : E → ℤ)
    (hx : UnitCoefficients x) : quadraticNorm x = (integralSupport x).card := by
  classical
  have h : ∀ e : E, x e * x e = if x e ≠ 0 then (1 : ℤ) else 0 := by
    intro e
    rcases hx e with he | he | he <;> simp [he]
  unfold quadraticNorm integralSupport
  simp only [h]
  rw [← Finset.sum_filter]
  simp

theorem quadraticNorm_even_add (x y : E → ℤ)
    (hx : Even (quadraticNorm x)) (hy : Even (quadraticNorm y)) :
    Even (quadraticNorm (x + y)) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  refine ⟨a + b + ∑ e, x e * y e, ?_⟩
  rw [quadraticNorm_add, ha, hb]
  ring

theorem quadraticNorm_even_list_sum (xs : List (E → ℤ))
    (hx : ∀ x ∈ xs, Even (quadraticNorm x)) :
    Even (quadraticNorm xs.sum) := by
  induction xs with
  | nil =>
    simp [quadraticNorm]
  | cons x xs ih =>
    rw [List.sum_cons]
    apply quadraticNorm_even_add
    · exact hx x (List.mem_cons_self)
    · apply ih
      intro y hy
      exact hx y (List.mem_cons_of_mem _ hy)

end ElementaryNorms
section CoordinateParity

variable {E : Type*} [Fintype E]

theorem quadraticNorm_sub_sum_even (x : E → ℤ) :
    Even (quadraticNorm x - ∑ e, x e) := by
  unfold quadraticNorm
  rw [← Finset.sum_sub_distrib]
  have h : ∀ s : Finset E, Even (∑ e ∈ s, (x e * x e - x e)) := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert e s he ih =>
      rw [Finset.sum_insert he]
      apply Even.add _ ih
      have hp := Int.even_mul_pred_self (x e)
      rwa [mul_sub, mul_one] at hp
  exact h Finset.univ

theorem quadraticNorm_even_iff_sum_even (x : E → ℤ) :
    Even (quadraticNorm x) ↔ Even (∑ e, x e) := by
  obtain ⟨k, hk⟩ := quadraticNorm_sub_sum_even x
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a - k, by omega⟩
  · rintro ⟨a, ha⟩
    exact ⟨a + k, by omega⟩

end CoordinateParity
section QuadraticMinimum

variable {E : Type*} [Fintype E]

/-- The least attained quadratic value among nonzero lattice vectors. -/
def IsQuadraticMinimum (L : Submodule ℤ (E → ℤ)) (m : ℤ) : Prop :=
  (∃ x ∈ L, x ≠ 0 ∧ quadraticNorm x = m) ∧
    ∀ x ∈ L, x ≠ 0 → m ≤ quadraticNorm x

theorem E4_exists_positive_quadraticMinimum
    (L : Submodule ℤ (E → ℤ)) (hL : ∃ x ∈ L, x ≠ 0) :
    ∃ m : ℤ, 0 < m ∧ IsQuadraticMinimum L m := by
  classical
  let P : ℕ → Prop := fun n => ∃ x ∈ L, x ≠ 0 ∧ quadraticNorm x = (n : ℤ)
  have hex : ∃ n, P n := by
    obtain ⟨x, hx, hn⟩ := hL
    exact ⟨(quadraticNorm x).toNat, x, hx, hn,
      (Int.toNat_of_nonneg (quadraticNorm_nonneg x)).symm⟩
  obtain ⟨x, hx, hn, heq⟩ := Nat.find_spec hex
  refine ⟨(Nat.find hex : ℤ), ?_, ⟨⟨x, hx, hn, heq⟩, ?_⟩⟩
  · rw [← heq]
    have hp := integralEmbedding_inner_self_pos x hn
    rw [integralEmbedding_inner] at hp
    exact_mod_cast hp
  · intro y hy hyn
    have hp : P (quadraticNorm y).toNat :=
      ⟨y, hy, hyn, (Int.toNat_of_nonneg (quadraticNorm_nonneg y)).symm⟩
    have hle := Nat.find_min' hex hp
    have hc : (Nat.find hex : ℤ) ≤ ((quadraticNorm y).toNat : ℤ) := by
      exact_mod_cast hle
    rwa [Int.toNat_of_nonneg (quadraticNorm_nonneg y)] at hc

theorem E4_quadraticMinimum_unique (L : Submodule ℤ (E → ℤ))
    {m n : ℤ} (hm : IsQuadraticMinimum L m) (hn : IsQuadraticMinimum L n) :
    m = n := by
  obtain ⟨x, hx, hxn, hxm⟩ := hm.1
  obtain ⟨y, hy, hyn, hynorm⟩ := hn.1
  apply le_antisymm
  · rw [← hynorm]
    exact hm.2 y hy hyn
  · rw [← hxm]
    exact hn.2 x hx hxn

theorem E4_no_quadraticMinimum_bot (m : ℤ) :
    ¬ IsQuadraticMinimum (⊥ : Submodule ℤ (E → ℤ)) m := by
  rintro ⟨⟨x, hx, hn, _⟩, _⟩
  exact hn ((Submodule.mem_bot ℤ).mp hx)

end QuadraticMinimum
section ConformalNormBounds

variable {E : Type*} [Fintype E]

omit [Fintype E] in private theorem unitCoefficients_conformal_square_le (x y : E → ℤ)
    (hy : UnitCoefficients y) (hc : Conformal y x) (e : E) :
    y e * y e ≤ x e * x e := by
  obtain ⟨hp, hn⟩ := hc e
  rcases hy e with h | h | h
  · have hx : x e < 0 := hn (by omega)
    rw [h]
    have hb : x e ≤ -1 := by omega
    nlinarith [mul_nonneg (show 0 ≤ -x e - 1 by omega) (show 0 ≤ -x e + 1 by omega)]
  · rw [h, zero_mul]
    exact mul_self_nonneg (x e)
  · have hx : 0 < x e := hp (by omega)
    rw [h]
    have hb : 1 ≤ x e := by omega
    nlinarith [mul_nonneg (show 0 ≤ x e - 1 by omega) (show 0 ≤ x e + 1 by omega)]

theorem quadraticNorm_conformal_unit_le (x y : E → ℤ)
    (hy : UnitCoefficients y) (hc : Conformal y x) :
    quadraticNorm y ≤ quadraticNorm x := by
  unfold quadraticNorm
  exact Finset.sum_le_sum (fun e _ => unitCoefficients_conformal_square_le x y hy hc e)

end ConformalNormBounds
section EvenGeneration

variable {E : Type*} [Fintype E]

theorem quadraticNorm_smul (k : ℤ) (x : E → ℤ) :
    quadraticNorm (k • x) = (k * k) * quadraticNorm x := by
  change dotProduct (k • x) (k • x) = (k * k) * dotProduct x x
  rw [smul_dotProduct, dotProduct_smul]
  simp [mul_assoc]

theorem quadraticNorm_even_smul (k : ℤ) (x : E → ℤ)
    (hx : Even (quadraticNorm x)) : Even (quadraticNorm (k • x)) := by
  obtain ⟨a, ha⟩ := hx
  refine ⟨k * k * a, ?_⟩
  rw [quadraticNorm_smul, ha]
  ring

theorem quadraticNorm_even_finset_sum {I : Type*} (s : Finset I)
    (f : I → E → ℤ) (hf : ∀ i ∈ s, Even (quadraticNorm (f i))) :
    Even (quadraticNorm (∑ i ∈ s, f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [quadraticNorm]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply quadraticNorm_even_add
    · exact hf i (Finset.mem_insert_self i s)
    · apply ih
      intro j hj
      exact hf j (Finset.mem_insert_of_mem hj)

end EvenGeneration

section IntegralVoronoiArithmetic

theorem unit_coordinate_gap_nonneg (a b : ℤ)
    (ha : a = -1 ∨ a = 0 ∨ a = 1) :
    0 ≤ b * (b - a) := by
  rcases ha with rfl | rfl | rfl
  · by_cases hb : 0 ≤ b
    · exact mul_nonneg hb (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · rw [sub_zero]
    exact mul_self_nonneg b
  · by_cases hb : 0 < b
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

theorem unit_coordinate_gap_eq_zero_iff (a b : ℤ) :
    b * (b - a) = 0 ↔ b = 0 ∨ b = a := by
  rw [mul_eq_zero, sub_eq_zero]

theorem conformal_unit_coordinate_gap_nonneg (a b : ℤ)
    (ha : a = -1 ∨ a = 0 ∨ a = 1)
    (hp : 0 < a → 0 < b) (hn : a < 0 → b < 0) :
    0 ≤ a * (b - a) := by
  rcases ha with rfl | rfl | rfl
  · have hb := hn (by omega)
    exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · simp
  · have hb := hp (by omega)
    exact mul_nonneg (by omega) (by omega)

variable {E : Type*} [Fintype E]

open scoped BigOperators

theorem unit_integral_gap_nonneg (v w : E → ℤ)
    (hv : Theorie.UnitCoefficients v) :
    0 ≤ ∑ e, w e * (w e - v e) := by
  exact Finset.sum_nonneg fun e _ => unit_coordinate_gap_nonneg (v e) (w e) (hv e)

theorem unit_integral_gap_eq_zero_iff (v w : E → ℤ)
    (hv : Theorie.UnitCoefficients v) :
    (∑ e, w e * (w e - v e)) = 0 ↔ ∀ e, w e = 0 ∨ w e = v e := by
  constructor
  · intro h e
    have he : w e * (w e - v e) ≤ ∑ f, w f * (w f - v f) :=
      Finset.single_le_sum (fun f _ => unit_coordinate_gap_nonneg (v f) (w f) (hv f))
          (Finset.mem_univ e)
    rw [h] at he
    exact (unit_coordinate_gap_eq_zero_iff (v e) (w e)).mp
      (le_antisymm he (unit_coordinate_gap_nonneg (v e) (w e) (hv e)))
  · intro h
    apply Finset.sum_eq_zero
    intro e _
    exact (unit_coordinate_gap_eq_zero_iff (v e) (w e)).mpr (h e)

theorem conformal_unit_integral_gap_nonneg (v w : E → ℤ)
    (hw : Theorie.UnitCoefficients w) (hc : Theorie.Conformal w v) :
    0 ≤ ∑ e, w e * (v e - w e) := by
  exact Finset.sum_nonneg fun e _ =>
    conformal_unit_coordinate_gap_nonneg (w e) (v e) (hw e) (hc e).1 (hc e).2

end IntegralVoronoiArithmetic

end Theorie
