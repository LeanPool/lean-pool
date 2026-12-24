/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZYCyclicStart
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZProductFlow
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZ2DoobFlow

/-! The product generator is exactly CP5's concrete rate matrix. In
particular both directed moves survive at a seam; coincident edges add. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open Matrix NormedSpace A62U12.Palm A62U12.Work A62U12.Mark
open scoped Matrix.Norms.Operator NNReal
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {S : I → Type*} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, AddCommGroup (S i)]
omit [∀ i : I, Fintype (S i)] in
theorem solo_shift_entry (i : I) (d : S i) (x y : Joint S) :
    solo i (shiftM d) x y = if y=Function.update x i (x i+d) then 1 else 0 := by
  rw [solo_entry];by_cases e : y=Function.update x i (x i+d)
  · subst y;simp only [Function.update_self,shiftM,ite_true,one_mul]
    apply Finset.prod_eq_one;intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),Matrix.one_apply_eq]
  · rw [ite_eq_right e];by_cases c : x i+d=y i
    · have h : ∃ j,j≠i ∧ x j≠y j := by
        by_contra! h;apply e;funext j;by_cases ne : j=i
        · subst j;simpa using c.symm
        · simp [Function.update_of_ne ne,h j ne]
      obtain ⟨j,ne,nxy⟩ := h
      apply mul_eq_zero_of_right;
      apply Finset.prod_eq_zero (Finset.mem_erase_of_ne_of_mem ne (Finset.mem_univ _));
      exact Matrix.one_apply_ne nxy
    · simp [shiftM,c]
variable (B k : ℕ)
/-- Product state of all ring coordinates through level `k`. -/
abbrev states (B k : ℕ) := Vec (widthN B) k
/-- Product entrance law built from independent per-ring initial weights. -/
def alpha (J : ℕ) (x : states B k) := ∏ i : Fin (k+1),initial B J i (x i)
theorem actual_generator (a : states B k → ℝ) (ha h0) :
    clockQ (concrete (widthN B) a ha h0) =
      ∑ i : Fin (k + 1), solo (S := fun j : Fin (k + 1) => Cycle B j) i (ringQ B i) := by
  classical
  have act (i : Fin (k + 1)) :
    solo (S := fun j : Fin (k + 1) => Cycle B j) i (ringQ B i) =
      (2 * scale i) • (solo i (shiftM 1) - 1) + scale i • (solo i (shiftM (-1)) - 1) := by
    unfold ringQ bias; simp only [scale]; change (soloHom i) _ = _
    rw [map_add];
    congr 1 <;> change solo i (_ • _) = _ <;> rw [← solo_smul] <;> congr 1 <;>
          change (soloHom i) _ = _ <;>
        simp <;>
      rfl
  ext x y
  rw [Matrix.sum_apply];
  simp only [act, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
    solo_shift_entry]
  have mass : workPrefix pay k = ∑ i : Fin (k + 1), pay i :=
    (Fin.sum_univ_eq_sum_range pay _).symm
  change
    workPrefix pay k * (edge (widthN B) x y / workPrefix pay k - (1 : Mat (states B k)) x y) =
      _
  rw [mul_sub, mul_div_cancel₀ _ (prefix_pos k).ne']
  unfold edge
  simp only [mass, Finset.sum_mul, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i _
  simp only [stepAt, ite_true, Bool.false_eq_true, ite_false, sub_eq_add_neg, pay]
  split_ifs <;> ring
theorem actual_endpoint (J : ℕ) (a : states B k → ℝ) (ha h0) (t : ℝ≥0) (y : states B k) :
    (∑ x,alpha B k J x*exp ((t:ℝ) • clockQ (concrete (widthN B) a ha h0)) x y)=
    ∏ i : Fin (k+1),law B J i t (y i) := by
  rw [actual_generator]
  exact (product_start (fun i : Fin (k+1) => ringQ B i) (fun i => initial B J i) y t).trans
    (Finset.prod_congr rfl fun i _ => cp7_coordinate B J i t (y i))
end A62U12.Flow
