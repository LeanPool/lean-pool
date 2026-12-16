/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Smooth

/-! # Prices in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- J_g − J on the 16-fold square, extended by zero.
For g ∈ A⁴, the intermediate point gy lies in A²⁰. -/
def difference (L : Local G) (A : Finset G) (g : G) :
    Matrix (Window L A) (Window L A) ℝ :=
  Matrix.of fun x y =>
    if x.val ∈ L.power A 16 ∧ y.val ∈ L.power A 16 then
      (if ∃ z, L.mul g y z ∧ L.Edge A x z then (A.card : ℝ)⁻¹ else 0) - L.kernel A x y
    else 0

open Classical in
/-- The elements of the fourth local power whose displacement operator obeys the spectral budget.
-/
def shifts (L : Local G) (A : Finset G) [Fintype (Window L A)] (K : Budget) : Set G :=
  {g | g ∈ L.power A 4 ∧ OpSq (difference L A g) (((272 * (unitCost K : ℝ))⁻¹) ^ 2)}

open Classical in
/-- The condition that every positive power through time `n` is defined and lies in `V`. -/
def Run (L : Local G) (V : Set G) (g : G) (n : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i ≤ n → ∃ z ∈ V, L.Product (List.replicate i g) z

open Classical in
/-- The admissible run lengths up to the cap. -/
def times (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  (range (N + 1)).filter (Run L V g)

open Classical in
theorem times_nonempty (L : Local G) (V : Set G) (N : ℕ) (g : G) :
    (times L V N g).Nonempty :=
  ⟨0, mem_filter.mpr ⟨mem_range.mpr (by omega), fun i hi h => by omega⟩⟩

open Classical in
/-- The longest run length among the admissible times. -/
def longest (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  (times L V N g).max' (times_nonempty L V N g)

open Classical in
/-- The factorial normalization divided by the longest admissible run. -/
def price (L : Local G) (V : Set G) (N : ℕ) (g : G) :=
  N.factorial / longest L V N g

open Classical in
theorem longest_spec (L : Local G) (V : Set G) (N : ℕ) (g : G) :
    longest L V N g ≤ N ∧ Run L V g (longest L V N g) ∧
    ∀ j, j ≤ N → Run L V g j → j ≤ longest L V N g := by
  have a := mem_filter.mp (max'_mem (times L V N g) (times_nonempty L V N g))
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a.1), a.2, fun j hj r =>
    le_max' _ _ (mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj), r⟩)⟩

open Classical in
theorem single_product (L : Local G) (g : G) : L.Product [g] g := by
  refine ⟨L.val, rfl, fun x => L.total_eq (L.right x), L.total_eq (L.right g),?_⟩
  intro a b c d eq
  have l := congrArg List.length eq
  simp only [List.length_append, List.length_singleton] at l
  by_cases e : b = []
  · subst b; exact L.left _
  · have n : 0 < b.length := List.length_pos_of_ne_nil e
    have z : c = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst c
    rw [List.append_nil]
    exact L.right _

open Classical in
theorem price_spec {V : Set G} {N : ℕ} (L : Local G) (pos : 0 < N) (g : G) (hg : g ∈ V) :
    0 < longest L V N g ∧ price L V N g * longest L V N g = N.factorial ∧
    0 < price L V N g := by
  obtain ⟨le, _, m⟩ := longest_spec L V N g
  have a : 1 ≤ longest L V N g := by
    apply m 1 pos
    intro i hi l
    rw [show i = 1 by omega]
    exact ⟨g, hg, single_product L g⟩
  have p : price L V N g * longest L V N g = N.factorial :=
    Nat.div_mul_cancel (Nat.dvd_factorial a le)
  refine ⟨a, p,?_⟩
  by_contra! z
  rw [Nat.eq_zero_of_le_zero z, zero_mul] at p
  exact (Nat.factorial_pos N).ne p

open Classical in
/-- The capped exit problem has an actual minimizing path if the
normalized cost is below one. The common denominator is N!. -/
theorem capped (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have cap := N.factorial
    have R := radius L A V w cap
    have u := smooth L A V w cap
    0 < R ∧ (R = cap ∨ ∃ x, L.Walk A V w L.e x R ∧ x ∉ L.power A 4) ∧
    (∀ x, u x ∈ Set.Icc (0 : ℝ) 1) ∧
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    (∀ x : Window L A, u x ≠ 0 → x.val ∈ L.power A 8) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have hw := fun g (hg : g ∈ shifts L A K) => (price_spec L pos g hg).2.2
  have cp := Nat.factorial_pos N
  exact ⟨radius_pos h cp hw, radius_dichotomy, smooth_mem h cp hw,
    fun x hx => smooth_one h x hx, smooth_support h cp hw (fun _ hx => hx.1)⟩
end BGT.Local.Paths

namespace BGT.Local.Paths
open Spectral
variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}

open Classical in
/-- The single-cut estimate for the capped weight. The sharper proof
of the exit bound uses the two thresholds in priced_leakage. -/
theorem capped_leakage (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have u := smooth L A V (price L V N) N.factorial
    have D := H K ^ 2
    (∀ x : Window L A, x.val ∈ L.power A 2 → u x = 1) ∧
    ∃ t : ℝ, (D : ℝ)⁻¹ ≤ t ∧ t ≤ 2 * (D : ℝ)⁻¹ ∧
      have P := projection (hermitian h u) t
      P * P = P ∧ star P = P ∧
      ∀ g ∈ L.power A 12, ∃ σ : Equiv.Perm (Window L A), Extends g σ ∧
        OpSq ((1 - P) * shift σ * P) ((4 * (H K : ℝ) * (D : ℝ) ^ 3) ^ 2 *
          ((∑ i, (u i - u (σ i)) ^ 2) * (A.card : ℝ)⁻¹)) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  have hw := fun g (hg : g ∈ shifts L A K) => (price_spec L pos g hg).2.2
  exact first_cut hK h (Nat.factorial_pos N) hw (fun _ hx => hx.1)
end BGT.Local.Paths
