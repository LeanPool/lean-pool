/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZFSelectedTolerance

/-! Explicit marginal correction. Diagonal overlap is maximal, including
the no-surplus and zero raw marginal cases. -/

@[expose] public section
noncomputable section

namespace A62U12.Mark
variable {M : Type*} [Fintype M] [DecidableEq M]
/-- Positive excess of mass at one coordinate relative to the comparison row. -/
def extra (q p : M → ℝ) (i : M) := max (q i-p i) 0
/-- Total positive excess of one mark distribution over the other. -/
def mass (q p : M → ℝ) := ∑ i, extra q p i
/-- Common mass available to retain at the same mark. -/
def keep (q p : M → ℝ) (i : M) := min (q i) (p i)
omit [Fintype M] [DecidableEq M] in
theorem split_mass (q p : M → ℝ) (i : M) : keep q p i + extra q p i = q i := by
  simp only [keep, extra];
  rcases le_total (q i) (p i) with h | h <;> [rw [min_eq_left h, max_eq_right (by linarith)];
      rw [min_eq_right h, max_eq_left (by linarith)]] <;>
    ring
omit [DecidableEq M] in
theorem sym_mass (q p : M → ℝ) (h : ∑ i, q i = ∑ i, p i) : mass q p=mass p q := by
  classical
  have s (i : M) : extra q p i - extra p q i=q i-p i := by
    have a := split_mass q p i; have b := split_mass p q i
    simp only [keep,min_comm (p i) (q i)] at *; linarith
  apply sub_eq_zero.mp
  rw [mass,mass,←Finset.sum_sub_distrib]; simp_rw [s]; rw [Finset.sum_sub_distrib,h,sub_self]
omit [DecidableEq M] in
private theorem pos_of_extra {q p : M → ℝ} {i : M} (h : extra q p i ≠ 0) : 0<mass q p :=
  lt_of_lt_of_le (lt_of_le_of_ne (le_max_right _ _) (Ne.symm h))
    (Finset.single_le_sum (s:=Finset.univ) (fun j _ => le_max_right (q j-p j) 0)
      (Finset.mem_univ i))
/-- Couple the common mass diagonally, then distribute excess mass to deficits proportionally. -/
def joint (q p : M → ℝ) (i j : M) :=
  (if i=j then keep q p i else 0) + extra q p i * extra p q j / mass q p
theorem joint_nonneg {q p : M → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i) (i j : M) :
    0≤joint q p i j := by
  have a : 0≤(if i=j then keep q p i else 0) := by split <;> simp [keep,hq,hp]
  exact add_nonneg a (div_nonneg (mul_nonneg (le_max_right ..) (le_max_right ..))
    (Finset.sum_nonneg fun _ _ => le_max_right ..))
theorem joint_diag (q p : M → ℝ) (i : M) : joint q p i i = keep q p i := by
  simp only [joint,extra]; rcases le_total (q i) (p i) with h|h
  · rw [max_eq_right (by linarith : q i-p i≤0)]; simp
  · rw [max_eq_right (by linarith : p i-q i≤0)]; simp
theorem joint_row (q p : M → ℝ) (h : ∑ i, q i = ∑ i, p i) (i : M) :
    ∑ j, joint q p i j = q i := by
  simp only [joint, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
    ← Finset.sum_div, ← Finset.mul_sum]
  change keep q p i + extra q p i * mass p q / mass q p = q i
  rw [← sym_mass q p h]
  by_cases z : extra q p i = 0
  · simpa [z] using split_mass q p i
  · rw [mul_div_cancel_right₀ _ (pos_of_extra z).ne']; exact split_mass q p i
theorem joint_col (q p : M → ℝ) (h : ∑ i, q i = ∑ i, p i) (j : M) : ∑ i,joint q p i j=p j := by
  convert joint_row p q h.symm j using 1
  apply Finset.sum_congr rfl; intro i _
  rcases eq_or_ne i j with rfl|e
  · simp [joint_diag,keep,min_comm]
  · simp [joint,e,e.symm,mul_comm,sym_mass q p h]
/-- Identity on unused raw states; avoids any illicit normalization by zero. -/
def edit (q p : M → ℝ) (i j : M) :=
  if q i=0 then (if i=j then 1 else 0) else joint q p i j / q i
theorem edit_stochastic {q p : M → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, q i = ∑ i,
    p i) :
    (∀ i j,0≤edit q p i j) ∧ (∀ i,∑ j,edit q p i j=1) := by
  constructor
  · intro i j; by_cases z : q i=0
    · simp only [edit,z,ite_true]; split <;> norm_num
    · simpa [edit,z] using div_nonneg (joint_nonneg hq hp i j) (hq i)
  · intro i; by_cases z : q i=0 <;> simp [edit,z,←Finset.sum_div,joint_row q p h]
theorem exactly_balanced {q p : M → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i) (h : ∑ i, q i = ∑ i,
    p i) (j : M) :
    ∑ i,q i*edit q p i j=p j := by
  rw [←joint_col q p h j]; apply Finset.sum_congr rfl; intro i _
  by_cases z : q i=0
  · have hi := Finset.single_le_sum (s:=Finset.univ) (fun k _ => joint_nonneg hq hp i
    k) (Finset.mem_univ j)
    rw [joint_row q p h,z] at hi; simp [z,le_antisymm hi (joint_nonneg hq hp i j)]
  · rw [edit,ite_eq_right z]; field_simp
theorem edit_budget {q p : M → ℝ} {a e : ℝ} (ha : 0 < a) (hp : ∀ i, a ≤ p i) (err : ∀ i,
    |q i - p i| ≤ e)
    (i : M) : 1-edit q p i i ≤ e/a := by
  have he := (abs_nonneg (q i-p i)).trans (err i)
  by_cases z : q i=0
  · simp [edit,z,div_nonneg he ha.le]
  rw [edit,ite_eq_right z,joint_diag,keep]
  rcases le_total (q i) (p i) with h|h
  · rw [min_eq_left h,div_self z,sub_self]; exact div_nonneg he ha.le
  · have qa := (hp i).trans h; have qpos := ha.trans_le qa
    rw [min_eq_right h,sub_div' qpos.ne',one_mul]
    exact div_le_div₀ he ((le_abs_self _).trans (err i)) ha qa
theorem retained_half {q p : M → ℝ} {a e : ℝ} (ha : 0 < a) (hp : ∀ i, a ≤ p i)
    (err : ∀ i, |q i - p i| ≤ e) (small : e ≤ a / 2) (i : M) : 1 / 2 ≤ edit q p i i := by
  have h := edit_budget ha hp err i
  have u : e / a ≤ 1 / 2 := (div_le_iff₀ ha).mpr (by linarith)
  linarith
end A62U12.Mark
