/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZEPhysicalMovies

/-! Product starts marginalize to each prefix, including the contaminated
uniform component. Test the actual fibers; do not assume projection. -/

@[expose] public section
noncomputable section



namespace A62U12.Flow
open A62U12.Mark A62U12.Work A62U12.Accuracy
variable (B J : ℕ) {l k : ℕ} (h : l ≤ k)
private def factor (i : Fin (k + 1)) (y : states B l) (z : Cycle B i) : ℝ :=
  if ht : i.val<l+1 then if z=y ⟨i.val,ht⟩ then 1 else 0 else 1
private theorem factor_prod (x : states B k) (y : states B l) :
    (∏ i : Fin (k+1),factor B i y (x i))=if restrictV (widthN B) h x=y then 1 else 0 := by
  split_ifs with eq
  · subst y;apply Finset.prod_eq_one;intro i _
    unfold factor;split <;> simp [restrictV,pick]
  · obtain ⟨i,ne⟩ : ∃ i,restrictV (widthN B) h x i ≠ y i := by by_contra! e;exact eq (funext e)
    apply Finset.prod_eq_zero (Finset.mem_univ (pick h i))
    have lt : (pick h i).val < l + 1 := i.isLt
    unfold factor
    rw [dite_eq_left lt]
    cases i
    exact ite_eq_right ne
theorem prefix_fiber (y : states B l) :
    (∑ x : states B k,alpha B k J x*(if restrictV
      (widthN B) h x=y then 1 else 0))=alpha B l J y := by
  classical
  simp only [←factor_prod B h,alpha,←Finset.prod_mul_distrib]
  rw [←Fintype.prod_sum (fun (i : Fin (k+1)) (z : Cycle B i) => initial B J i z*factor B i y z)]
  let v (i : Fin (k+1)) := ∑ z,initial B J i z*factor B i y z
  change (∏ i,v i)=_
  rw [←Finset.prod_subset (Finset.subset_univ (Finset.univ.image (pick h))) (by
    intro i _ outside
    have hi : ¬ i.val<l+1 := by
      intro lt;apply outside;exact Finset.mem_image.mpr ⟨⟨i,lt⟩,Finset.mem_univ _,Fin.ext rfl⟩
    simp only [v,factor,dite_eq_right hi,mul_one]
    have law0 (x : Cycle B i) : initial B J i x=law B J i 0 x := by
      simpa [Matrix.one_apply,mul_ite] using cp7_coordinate B J i 0 x
    simp only [law0];exact (mixed_law B J i 0).2)]
  rw [Finset.prod_image (pick_inj h).injOn]
  apply Finset.prod_congr rfl;intro i _;simp [v, factor, pick, mul_ite];omega
theorem prefix_start (v : states B l → ℝ) :
    (∑ x : states B k,alpha B k J x*v (restrictV (widthN B) h x))=∑ y,alpha B l J y*v y := by
  simp_rw [←prefix_fiber B J h,Finset.sum_mul]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro x _
  simp [mul_ite,ite_mul]
end A62U12.Flow
