/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.Displacement
public import LeanPool.EffectiveBGT.Detection

/-! # Exit in the approximate-group development -/

@[expose] public noncomputable section
namespace BGT.Local.Paths
open Matrix Finset Spectral

open Classical in
private theorem coarse_cost (K : Budget) :
    (2 * ((272 * (unitCost K : ℝ))⁻¹) ^ 2 +
      2 * (((272 * (unitCost K : ℝ))⁻¹) ^ 2 * (2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2)))*
      (((6 * (param K : ℝ))⁻¹)⁻¹) ^ 2 ≤ 216 / (272 * (param K : ℝ)) ^ 2 := by
  have p := param_big K
  have b : 1 ≤ (branch K : ℝ) := by exact_mod_cast branch_pos K
  have a : 1 ≤ (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2 :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ b)
  rw [inv_inv, unitCost]
  push_cast
  field_simp
  linarith

open Classical in
private theorem fine_cost {k j a : ℝ} (big : 2 ≤ k) (p : 1 ≤ j * a) :
    4 * (216 / (272 * k) ^ 2) + 32 * j ^ 2 * (1152 / (272 * k) ^ 2 * a ^ 2) ≤ j ^ 2 * ((0.73 / k)
        * a) ^ 2 := by
  have hp : 0 < k := by linarith
  have one := pow_le_pow_left₀ zero_le_one p 2
  rw [one_pow, mul_pow] at one
  field_simp
  linarith

open Classical in
private theorem detect_cost {k t : ℝ} (big : 2 ≤ k) (ht : 0 ≤ t) (hi : t ≤ 2 * (6 * k)⁻¹) :
    k * (2 * (0.73 / k) ^ 2 * 1 + 8 * t ^ 2) < 1 := by
  have hp : 0 < k := by linarith
  calc
    _ ≤ k * (2 * (0.73 / k) ^ 2 * 1 + 8 * (2 * (6 * k)⁻¹) ^ 2) := by gcongr
    _ < 1 := by field_simp; linarith

variable {G : Type} {L : Local G} {A : Finset G} {K : Budget}
variable [Fintype (Window L A)] {g : G} {σ : Equiv.Perm (Window L A)}
variable (hK : 1 ≤ K.base) (h : L.Covered K A)

open Classical in
include hK h in
theorem uniform_displacement {N : ℕ} (pos : 0 < N) (hg : g ∈ shifts L A K)
    (ext : Extends g σ) {t : ℝ} (lo : (6 * (param K : ℝ))⁻¹ ≤ t) :
    let V := shifts L A K
    let u := smooth L A V (price L V N) N.factorial
    OpSq ((1 - shift σ) * projection (hermitian h u) t) (216 / (272 * (param K : ℝ)) ^ 2) := by
  let V := shifts L A K
  let w := price L V N
  let f := cutoffWeight L A K N
  let u := smooth L A V w N.factorial
  let ε := (272 * (unitCost K : ℝ))⁻¹
  have hw : ∀ a ∈ V, 0 < w a := fun a ha => (price_spec L pos a ha).2.2
  have hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have su : Supported 11 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have nf : normSq f ≤ (2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2) * A.card := by
    rw [← mul_one ((2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2) * A.card), ← show (1 : ℝ) ^ 2 = 1
        by norm_num]
    apply norm_control h hK (i := 6) (by decide) (first_size K) σ (fun x nz => .inl
      (mem_filter.mpr ⟨mem_univ _, weight_supp h pos x nz⟩))
    intro x
    have a := weight_mem h (Nat.factorial_pos N) hw x.val
    exact (abs_of_nonneg a.1).le.trans a.2
  have du : normSq (delta σ u) ≤ (ε ^ 2 * (2 * (param K : ℝ) ^ 4 * (branch K : ℝ) ^ 2)) * A.card
      := by
    have hs : Supported 11 f := fun x p => pad h (weight_supp h pos x p) (by decide) (by decide)
    rw [mul_assoc]
    exact (smooth_bound h hg ext hs).trans (mul_le_mul_of_nonneg_left nf (sq_nonneg _))
  have op := weighted_delta h su hu (sq_nonneg ε) (by positivity) du
    (fun _ sb => smooth_bound h hg ext sb)
  have hp : 0 < (param K : ℝ) := Nat.cast_pos.mpr (param_pos K)
  exact (lift_displacement (hermitian h u) (by positivity) lo (by positivity) op).mono
    (coarse_cost K)

open Classical in
include h in
theorem run_displacement {P : Matrix (Window L A) (Window L A) ℝ}
    (supp : ∀ x, Supported 36 (P *ᵥ x)) {j : ℕ} (hg : g ∈ shifts L A K)
    (ext : Extends g σ) (r : Run L (shifts L A K) g j)
    {c : ℝ} (hc : 0 ≤ c)
    (bd : ∀ z ∈ shifts L A K, ∀ τ : Equiv.Perm (Window L A), Extends z τ →
      OpSq ((1 - shift τ) * P) c) :
    ∀ i ≤ j, OpSq ((1 - shift (σ ^ i)) * P) c := by
  intro i hi
  rw [op_delta]
  intro x
  by_cases e : i = 0
  · subst i
    calc
      normSq (delta (σ ^ 0) (P *ᵥ x)) = 0 := by simp [normSq, delta, pull_end]
      _ ≤ c * normSq x := mul_nonneg hc (by unfold normSq; positivity)
  obtain ⟨z, hz, τ, et, eq⟩ := delta_power h hg ext r (show 0 < i by omega) hi
  rw [eq _ (supp x)]
  exact op_delta.mp (bd z hz τ et) x

omit [Fintype (Window L A)] in
open Classical in
/-- Each shift costs at most 0.73/k times its price divided by R.
This is simultaneous for the same spectral projection. -/
theorem priced_displacement (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    have w := price L V N
    have R := radius L A V w N.factorial
    have u := smooth L A V w N.factorial
    ∃ t : ℝ, (6 * (param K : ℝ))⁻¹ ≤ t ∧ t ≤ 2 * (6 * (param K : ℝ))⁻¹ ∧
      have P := projection (hermitian h u) t
      (∀ x, Supported 36 (P *ᵥ x)) ∧
      ∀ v ∈ V, ∃ σ : Equiv.Perm (Window L A), Extends v σ ∧
        OpSq ((1 - shift σ) * P) (((0.73 / (param K : ℝ)) / R * w v) ^ 2) := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have big := param_big K
  have hp : 0 < (param K : ℝ) := by linarith
  have leak := priced_leakage hK h N pos
  let a := (6 * (param K : ℝ))⁻¹
  have ap : 0 < a := by unfold a; positivity
  let t := 2 * a
  have lo : a ≤ t := by unfold t; linarith
  let Q := projection (hermitian h u) a
  let P := projection (hermitian h u) t
  have su : Supported 36 u := fun x nz => pad h
    (smooth_support h (Nat.factorial_pos N) hw (fun _ hv => hv.1) x nz) (by decide) (by decide)
  have supp : ∀ x, Supported 36 (P *ᵥ x) :=
    projection_support h su (lt_of_lt_of_le (by positivity) lo)
  refine ⟨t, lo, le_rfl, supp,?_⟩
  intro v hv
  obtain ⟨σ, ext, bd⟩ := leak v hv
  refine ⟨σ, ext, op_delta.mpr ?_⟩
  intro x
  let j := longest L V N v
  have hj : 0 < j := (price_spec L pos v hv).1
  have pc : 1 ≤ (j : ℝ) * ((w v : ℝ) / R) := by
    rw [← mul_div_assoc, one_le_div hr, mul_comm]
    have rc : R ≤ N.factorial := least_le (.inl rfl)
    exact_mod_cast rc.trans_eq (price_spec L pos v hv).2.1.symm
  have run := run_displacement h supp hv ext (longest_spec L V N v).2.1
    (by positivity : 0 ≤ 216 / (272 * (param K : ℝ)) ^ 2) (fun _ hz _ ez => uniform_displacement
        hK h pos hz ez lo)
  have outer := run_displacement h (projection_support h su ap) hv ext
    (longest_spec L V N v).2.1 (by positivity : 0 ≤ 216 / (272 * (param K : ℝ)) ^ 2)
    (fun _ hz _ ez => uniform_displacement hK h pos hz ez le_rfl)
  have small : 216 / (272 * (param K : ℝ)) ^ 2 ≤ 1 / 8 := by
    field_simp
    nlinarith
  have nest : Q * P = P := by
    apply Function.LeftInverse.injective (back_change (hermitian h u).eigenvectorUnitary)
    unfold Q P
    rw [change_mul, projection, projection, change_back, change_back, cut, cut,
        diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases b : t < |(hermitian h u).eigenvalues i|
    · simp [b, lo.trans_lt b]
    simp [b]
  have av := buffered_average P Q nest σ j small run outer bd x
  apply le_of_mul_le_mul_left _ (show 0 < (j : ℝ) ^ 2 by positivity)
  refine av.trans ?_
  rw [← mul_assoc ((j : ℝ) ^ 2), div_mul_eq_mul_div (0.73 / _), mul_div_assoc (0.73 / _)]
  exact mul_le_mul_of_nonneg_right (fine_cost big pc) (normSq_nonneg x)

omit [Fintype (Window L A)] in
open Classical in
/-- The normalized exit radius is one, for every positive finite cap. -/
theorem radius_eq (hK : 1 ≤ K.base) (h : L.Covered K A) (N : ℕ) (pos : 0 < N) :
    letI : Fintype (Window L A) := (finite_window h).fintype
    have V := shifts L A K
    radius L A V (price L V N) N.factorial = N.factorial := by
  let : Fintype (Window L A) := (finite_window h).fintype
  let V := shifts L A K
  let w := price L V N
  let R := radius L A V w N.factorial
  let u := smooth L A V w N.factorial
  rcases exit_obstruction hK h N pos with full | ⟨g, _, path, _, ⟨σ, ext⟩, ob⟩
  · exact full
  obtain ⟨t, lo, hi, supp, step⟩ := priced_displacement hK h N pos
  have hw : ∀ v ∈ V, 0 < w v := fun v hv => (price_spec L pos v hv).2.2
  have hr : 0 < (R : ℝ) := Nat.cast_pos.mpr (radius_pos h (Nat.factorial_pos N) hw)
  have disp := walk_displacement h supp hw (by positivity) step path
    (cap := N.factorial) le_rfl ext
  rw [div_mul_cancel₀ _ hr.ne'] at disp
  have hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := smooth_mem h (Nat.factorial_pos N) hw
  have bound := weighted_contract h hu
  have ht := le_trans (by positivity : 0 ≤ (6 * (param K : ℝ))⁻¹) lo
  have d := lower_displacement (hermitian h u) ht (sq_nonneg _) bound disp
  exact False.elim ((not_lt_of_ge (ob σ ext _ d)) (detect_cost (param_big K) ht hi))

end BGT.Local.Paths
