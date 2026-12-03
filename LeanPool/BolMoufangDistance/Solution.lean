/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Sharp
public import LeanPool.BolMoufangDistance.Moufang.Rounding
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Sharp Bol distances and quadratic stability of Moufang tables
-/

@[expose] public section

namespace BolDistance

/-- Two nonisomorphic operations in the given class on one enumerated type of order n,
whose multiplication tables differ in exactly n ordered cells. -/
def ExactPair (C : {A : Type} → (A → A → A) → Prop) (n : ℕ) : Prop :=
  ∃ (A : Type) (eqA : DecidableEq A) (xs : List A) (f g : A → A → A),
    IsEnumeration xs ∧ xs.length = n ∧ C f ∧ C g ∧ ¬ Isomorphic f g ∧
      @tableDistance A eqA xs f g = n

/-- Drápal's quadraticity condition. One positive real constant works for all finite
carriers and all pairs of operations in the class, with strict table-distance bound. -/
def Quadratic (C : {A : Type} → (A → A → A) → Prop) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (A : Type) (eqA : DecidableEq A) (xs : List A) (f g : A → A → A),
    IsEnumeration xs → C f → C g →
      ((@tableDistance A eqA xs f g : ℕ) : ℝ) < c * (xs.length : ℝ) ^ 2 → Isomorphic f g

private theorem rightBol_opposite {A : Type} {f : A → A → A} (hf : IsLeftBol f) :
    IsRightBol (fun x y => f y x) := by
  obtain ⟨⟨⟨e, hel, her⟩, hl, hr⟩, bol⟩ := hf
  exact ⟨⟨⟨e, her, hel⟩, hr, hl⟩, bol⟩

private theorem nonassoc_opposite {A : Type} {f : A → A → A} (hf : ¬ AssociativeOp f) :
    ¬ AssociativeOp (fun x y => f y x) :=
  fun h => hf (fun x y z => (h z y x).symm)

private theorem transpose_pair {C D : {A : Type} → (A → A → A) → Prop} {n : ℕ}
    (dual : ∀ {A : Type} (f : A → A → A), C f → D (fun x y => f y x))
    (pair : ExactPair (@C) n) : ExactPair (@D) n := by
  obtain ⟨A, inst, xs, f, g, enum, sz, hf, hg, noniso, dist⟩ := pair
  let _ : DecidableEq A := inst
  refine ⟨A, inst, xs, (fun x y => f y x), (fun x y => g y x), enum, sz,
    dual f hf, dual g hg, ?_, (tableDistance_transpose xs f g).trans dist⟩
  rintro ⟨φ, inj, surj, hom⟩
  exact noniso ⟨φ, inj, surj, fun x y => hom y x⟩

private theorem not_quadratic_of_exact {C : {A : Type} → (A → A → A) → Prop}
    (pairs : ∀ m : ℕ, 3 ≤ m → ExactPair (@C) (2 ^ (m + 1))) : ¬ Quadratic (@C) := by
  rintro ⟨c, hc, threshold⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / c)
  let N : ℕ := 2 ^ (k + 3 + 1)
  have hkN : k < N := Nat.lt_trans (by omega : k < k + 3 + 1) Nat.lt_two_pow_self
  have hN : 0 < (N : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hkN)
  have hNc : 1 < (N : ℝ) * c := (div_lt_iff₀ hc).mp (hk.trans (Nat.cast_lt.mpr hkN))
  have close : (N : ℝ) < c * (N : ℝ) ^ 2 := calc
    (N : ℝ) = 1 * (N : ℝ) := (one_mul _).symm
    _ < ((N : ℝ) * c) * (N : ℝ) := mul_lt_mul_of_pos_right hNc hN
    _ = c * (N : ℝ) ^ 2 := by rw [pow_two, mul_comm (N : ℝ) c, mul_assoc]
  obtain ⟨A, inst, xs, f, g, enum, size, hf, hg, noniso, dist⟩ := pairs (k + 3) (by omega)
  exact noniso (threshold A inst xs f g enum hf hg (by rw [dist, size]; exact close))

/-- At each order 2^(m+1), m ≥ 2, some nonisomorphic left Bol loops differ in exactly
as many table entries as there are elements. -/
theorem leftBol_exact_distance (m : ℕ) (hm : 2 ≤ m) :
    ExactPair (@IsLeftBol) (2 ^ (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  let j := k + 1
  exact ⟨Q j, inferInstance, loopEnum j, _, _, loopEnum_isEnumeration j, loopEnum_length j,
    base_leftBol, single_leftBol, base_single_not_isomorphic,
    (distance_zero_single j).trans (loopEnum_length j)⟩

private theorem flexible_of_moufang {A : Type} {f : A → A → A} (hf : MoufangDistance.IsMoufang f) :
    FlexibleOp f := by
  obtain ⟨e, he⟩ := hf.identity
  intro x y
  simpa only [(he x).2, (he y).1] using (hf.moufang x e y).symm

/-- For each m ≥ 3, both members of the sharp left Bol pair can fail flexibility
and the Moufang loop axioms. -/
theorem inflexible_leftBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsLeftBol f ∧ ¬ FlexibleOp f ∧ ¬ MoufangDistance.IsMoufang f)
      (2 ^ (m + 1)) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  let j := k + 2
  exact ⟨Q j, inferInstance, loopEnum j, _, _, loopEnum_isEnumeration j, loopEnum_length j,
    ⟨single_leftBol, single_inflexible, fun h => single_inflexible (flexible_of_moufang h)⟩,
    ⟨double_leftBol, double_inflexible, fun h => double_inflexible (flexible_of_moufang h)⟩,
    single_double_not_isomorphic, (distance_single_double (k + 1)).trans (loopEnum_length j)⟩

/-- At each such order from 16 on, both left Bol loops can be nonassociative. -/
theorem proper_leftBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsLeftBol f ∧ ¬ AssociativeOp f) (2 ^ (m + 1)) := by
  obtain ⟨A, inst, xs, f, g, enum, n, hf, hg, iso, d⟩ := inflexible_leftBol_exact_distance m hm
  exact ⟨A, inst, xs, f, g, enum, n, ⟨hf.1, fun ha => hf.2.1 (fun x y => ha x y x)⟩,
    ⟨hg.1, fun ha => hg.2.1 (fun x y => ha x y x)⟩, iso, d⟩

/-- For each m ≥ 3, both members of the sharp right Bol pair can fail flexibility
and the Moufang loop axioms. -/
theorem inflexible_rightBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsRightBol f ∧ ¬ FlexibleOp f ∧ ¬ MoufangDistance.IsMoufang f)
      (2 ^ (m + 1)) := by
  apply transpose_pair (C := fun f => IsLeftBol f ∧ ¬ FlexibleOp f ∧ ¬ MoufangDistance.IsMoufang f)
    _ (inflexible_leftBol_exact_distance m hm)
  intro A f hf
  have inflex : ¬ FlexibleOp (fun x y => f y x) :=
    fun h => hf.2.1 (fun x y => (h x y).symm)
  exact ⟨rightBol_opposite hf.1, inflex, fun h => inflex (flexible_of_moufang h)⟩

/-- The same exact-distance family for the right Bol identity. -/
theorem rightBol_exact_distance (m : ℕ) (hm : 2 ≤ m) :
    ExactPair (@IsRightBol) (2 ^ (m + 1)) :=
  transpose_pair (fun _ h => rightBol_opposite h) (leftBol_exact_distance m hm)

/-- At each such order from 16 on, both right Bol loops can be nonassociative. -/
theorem proper_rightBol_exact_distance (m : ℕ) (hm : 3 ≤ m) :
    ExactPair (fun f => IsRightBol f ∧ ¬ AssociativeOp f) (2 ^ (m + 1)) :=
  transpose_pair (C := fun f => IsLeftBol f ∧ ¬ AssociativeOp f)
    (fun _ h => ⟨rightBol_opposite h.1, nonassoc_opposite h.2⟩) (proper_leftBol_exact_distance m hm)

/-- No positive real quadraticity constant works for left Bol loops, even when both
multiplications are required to be nonassociative. -/
theorem leftBol_not_quadratic :
    ¬ Quadratic (@IsLeftBol) ∧ ¬ Quadratic (fun f => IsLeftBol f ∧ ¬ AssociativeOp f) :=
  ⟨not_quadratic_of_exact (fun m hm => leftBol_exact_distance m (by omega)),
   not_quadratic_of_exact proper_leftBol_exact_distance⟩

/-- No positive real quadraticity constant works for right Bol loops, even when both
multiplications are required to be nonassociative. -/
theorem rightBol_not_quadratic :
    ¬ Quadratic (@IsRightBol) ∧ ¬ Quadratic (fun f => IsRightBol f ∧ ¬ AssociativeOp f) :=
  ⟨not_quadratic_of_exact (fun m hm => rightBol_exact_distance m (by omega)),
   not_quadratic_of_exact proper_rightBol_exact_distance⟩

/-- Distinct left Bol multiplications on one finite carrier differ in at least its order. -/
theorem leftBol_distance_lower_bound {A : Type} [DecidableEq A] (xs : List A)
    (f g : A → A → A) (enum : IsEnumeration xs) (hf : IsLeftBol f) (hg : IsLeftBol g)
    (hne : f ≠ g) : xs.length ≤ tableDistance xs f g :=
  sharp_left_bound xs f g enum hf hg hne

private theorem leftBol_opposite {A : Type} {f : A → A → A} (hf : IsRightBol f) :
    IsLeftBol (fun x y => f y x) := by
  obtain ⟨⟨⟨e, hel, her⟩, hl, hr⟩, bol⟩ := hf
  exact ⟨⟨⟨e, her, hel⟩, hr, hl⟩, bol⟩

/-- The same lower bound for distinct right Bol multiplications. -/
theorem rightBol_distance_lower_bound {A : Type} [DecidableEq A] (xs : List A)
    (f g : A → A → A) (enum : IsEnumeration xs) (hf : IsRightBol f) (hg : IsRightBol g)
    (hne : f ≠ g) : xs.length ≤ tableDistance xs f g := by
  rw [← tableDistance_transpose]
  apply sharp_left_bound xs _ _ enum (leftBol_opposite hf) (leftBol_opposite hg)
  exact fun h => hne (funext fun x => funext fun y => congrFun (congrFun h y) x)

end BolDistance

namespace MoufangDistance

/-- Let f and g be Moufang multiplications on one finite set. If their table distance d
satisfies 28d < n² at order n, some bijection preserves multiplication. -/
theorem moufang_isomorphic_of_close_tables {A : Type} [Fintype A] [DecidableEq A]
    (f g : A → A → A) (hf : IsMoufang f) (hg : IsMoufang g)
    (small : 28 * tableDistance f g < Fintype.card A ^ 2) :
    ∃ φ : A ≃ A, ∀ x y, φ (f x y) = g (φ x) (φ y) := quadratic_bound f g hf hg small

private theorem moufang_quadratic_fintype :
    ∃ c : ℝ, 0 < c ∧ ∀ (A : Type) [Fintype A] [DecidableEq A] (f g : A → A → A),
      IsMoufang f → IsMoufang g →
      (tableDistance f g : ℝ) < c * (Fintype.card A : ℝ) ^ 2 →
      ∃ φ : A ≃ A, ∀ x y, φ (f x y) = g (φ x) (φ y) := by
  refine ⟨1 / 28, by positivity, ?_⟩
  intro A _ _ f g hf hg h
  apply quadratic_bound f g hf hg
  have d : (tableDistance f g : ℝ) < (Fintype.card A : ℝ) ^ 2 / 28 := by
    simpa only [one_div, div_eq_inv_mul, mul_one] using h
  have bound := (lt_div_iff₀ (by positivity : (0 : ℝ) < 28)).mp d
  rw [mul_comm] at bound
  exact_mod_cast bound

/-- Drápal's quadraticity condition holds for all finite Moufang loops, with a
single positive real constant independent of the size of the underlying set. -/
theorem moufang_quadratic : BolDistance.Quadratic (@IsMoufang) := by
  obtain ⟨c, hc, h⟩ := moufang_quadratic_fintype
  refine ⟨c, hc, ?_⟩
  intro A eqA xs f g enum hf hg small
  let : DecidableEq A := eqA
  let : Fintype A := Fintype.ofList xs enum.2
  have hu : xs.toFinset = Finset.univ := Finset.eq_univ_of_forall fun x =>
    List.mem_toFinset.mpr (enum.2 x)
  have hcard : Fintype.card A = xs.length := by
    change Finset.univ.card = _
    rw [← hu, List.toFinset_card_of_nodup enum.1]
  have hd : tableDistance f g = BolDistance.tableDistance xs f g := by
    unfold tableDistance BolDistance.tableDistance
    rw [← hu, List.sum_toFinset _ enum.1]
    simp only [enum.1.card_eq_countP, List.sum_eq_foldr]
    rfl
  have target : (tableDistance f g : ℝ) < c * (Fintype.card A : ℝ) ^ 2 := by
    rwa [hd, hcard]
  obtain ⟨φ, hom⟩ := h A f g hf hg target
  exact ⟨φ, fun _ _ he => φ.injective he, φ.surjective, hom⟩

end MoufangDistance
