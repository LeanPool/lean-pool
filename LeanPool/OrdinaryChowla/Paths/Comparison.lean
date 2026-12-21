/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paths.Form

/-! # From entrywise spectral domination to the trace bound

Only the error kernel in the majorant is tested on signed functions.
The subgraph kernel is compared entrywise on nonnegative integrands.
-/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.Paths

variable {α : Type*} [Fintype α] {w C ε : ℝ} {T E : α → α → ℝ}

/-- A finite quadratic form estimate for the error kernel. -/
def SmallForm (w ε : ℝ) (E : α → α → ℝ) : Prop :=
  ∀ f, |form w E univ univ f f| ≤ ε * dot w univ f f

/-- The input from the comparison of the prime multiplier with a bounded kernel.
The constant kernel C can replace any entrywise bounded main part. -/
structure Majorant (w C ε : ℝ) (T : α → α → ℝ) : Prop where
  Cpos : 1 ≤ C
  eps : 0 ≤ ε
  error : ∃ E, (∀ x y, T x y ≤ C + E x y) ∧ SmallForm w ε E

theorem Majorant.mono {T' : α → α → ℝ} (h : Majorant w C ε T)
    (hle : ∀ x y, T' x y ≤ T x y) : Majorant w C ε T' := by
  obtain ⟨E, he, hs⟩ := h.error
  exact ⟨h.Cpos, h.eps, E, fun x y => (hle x y).trans (he x y), hs⟩

theorem Majorant.nonneg (h : Majorant w C ε T) : 0 ≤ C :=
  zero_le_one.trans h.Cpos

theorem Majorant.weighted (h : Majorant w C ε T) (hw : 0 ≤ w)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    form w T univ univ f f ≤ C * avg w univ f ^ 2 + ε * dot w univ f f := by
  obtain ⟨E, he, hs⟩ := h.error
  calc
    _ ≤ total w (fun x y => C * (f x * f y) + E x y * (f x * f y)) univ univ := by
      apply edges_le hw
      intro x _ y _
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right (he x y) (mul_nonneg (hf _) (hf _))
    _ = C * avg w univ f ^ 2 + form w E univ univ f f := by
      rw [total_add, mul_total, total_prod, sq]; rfl
    _ ≤ _ := add_le_add le_rfl ((le_abs_self _).trans (hs f))

section Indicator
variable [DecidableEq α]

/-- Real indicator of membership in a finite set. -/
def ind (s : Finset α) (x : α) : ℝ := if x ∈ s then 1 else 0

theorem avg_ind (w : ℝ) (s : Finset α) : avg w univ (ind s) = mass w s := by
  simp [ind, avg, mass]

theorem avg_ind_mul (w : ℝ) (s : Finset α) (f : α → ℝ) :
    avg w univ (fun x => ind s x * f x) = avg w s f := by
  simp [ind, avg]

theorem dot_ind (w : ℝ) (s : Finset α) : dot w univ (ind s) (ind s) = mass w s := by
  rw [dot, avg_ind_mul]
  have h : avg w s (ind s) = avg w s (fun _ => 1) :=
    avg_congr fun x hx => by simp [ind, hx]
  rw [h, avg_const, mul_one]

theorem form_ind (w : ℝ) (T : α → α → ℝ) (s t : Finset α) :
    form w T univ univ (ind s) (ind t) = edges w T s t := by
  rw [form_step, dot, avg_ind_mul]
  apply avg_congr
  intro x _
  unfold step
  simp_rw [mul_comm (T x _), avg_ind_mul]; rfl

theorem dot_ind_mul (w : ℝ) (s : Finset α) (e f : α → ℝ) :
    dot w univ e (fun x => ind s x * f x) = dot w s e f := by
  unfold dot
  simp_rw [mul_left_comm (e _) (ind s _), avg_ind_mul]

theorem dot_ind_self (w : ℝ) (s : Finset α) (f : α → ℝ) :
    dot w univ (fun x => ind s x * f x) (fun x => ind s x * f x) = dot w s f f := by
  rw [dot_ind_mul]
  exact avg_congr fun x hx => by simp [ind, hx]

end Indicator

theorem Majorant.square (h : Majorant w C ε T) (hw : 0 ≤ w) (s : Finset α) :
    edges w T s s ≤ C * mass w s ^ 2 + ε * mass w s := by
  classical
  have hn : ∀ x, 0 ≤ ind s x := fun x => by unfold ind; split <;> simp
  simpa only [form_ind, avg_ind, dot_ind] using h.weighted hw (ind s) hn

/-- The absolute spectral weights on the diagonal. -/
def diagonalMass (e : α → α → ℝ) (c : α → ℝ) (x : α) : ℝ :=
  ∑ i, |c i| * e i x ^ 2

theorem diagonalMass_nonneg (e : α → α → ℝ) (c : α → ℝ) (x : α) :
    0 ≤ diagonalMass e c x := sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _)

theorem diagonalMass_sq (w : ℝ) (e : α → α → ℝ) (c : α → ℝ) :
    dot w univ (diagonalMass e c) (diagonalMass e c) =
      ∑ i, ∑ j, |c i * c j| * dot w univ (fun x => e i x * e j x)
        (fun x => e i x * e j x) := by
  unfold dot diagonalMass
  simp only [sum_mul, mul_sum, avg_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_avg]
  apply avg_congr
  intro x _
  rw [abs_mul]
  ring

theorem total_diag_sq (w : ℝ) (E e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => E x y * diag e c x y ^ 2) univ univ =
      ∑ i, ∑ j, (c i * c j) * form w E univ univ (fun x => e i x * e j x)
        (fun x => e i x * e j x) := by
  simp only [diag, sq, sum_mul, mul_sum, total_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold form
  rw [← mul_avg]
  apply avg_congr
  intro x _
  rw [← mul_avg]
  exact avg_congr fun _ _ => by ring

theorem SmallForm.diag_sq (h : SmallForm w ε E) (e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => E x y * diag e c x y ^ 2) univ univ ≤
      ε * dot w univ (diagonalMass e c) (diagonalMass e c) := by
  rw [total_diag_sq, diagonalMass_sq, mul_sum]
  apply sum_le_sum
  intro i _
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  refine (le_abs_self _).trans ?_
  rw [abs_mul, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left (h _) (abs_nonneg _)

theorem Majorant.diag_sq (h : Majorant w C ε T) (hw : 0 ≤ w)
    (e : α → α → ℝ) (c : α → ℝ) :
    total w (fun x y => T x y * diag e c x y ^ 2) univ univ ≤
      C * total w (fun x y => diag e c x y ^ 2) univ univ +
      ε * dot w univ (diagonalMass e c) (diagonalMass e c) := by
  obtain ⟨E, he, hs⟩ := h.error
  refine le_trans (b := total w (fun x y =>
    C * diag e c x y ^ 2 + E x y * diag e c x y ^ 2) univ univ) ?_ ?_
  · apply edges_le hw
    intro x _ y _
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (he x y) (sq_nonneg _)
  · rw [total_add, mul_total]
    exact add_le_add le_rfl (hs.diag_sq _ _)

end Chowla.Paths
