/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Changed.Cell

/-! Uniform boundary intensity bound from actual signed run witnesses.
A nonempty measured cell fixes one active site. Every contributing run
is contained in the fifteen-edge neighborhood of that site. -/

@[expose] public section

noncomputable section
open C185General C185Grade Finset Set
namespace C185Changed

/-- Read the radius-seven window around a cell index, padding outside the cell with zeros. -/
def localRead {m : ℕ} (i : Fin m) (a : Cell m) : Cell 15 :=
  fun k => if h : 7 ≤ i.val+k.val ∧ i.val+k.val-7<m then
    a ⟨i.val+k.val-7,h.2⟩ else 0

/-- The nonzero letters lie within seven positions of the specified index. -/
def supportedHere {m : ℕ} (i : Fin m) (a : Cell m) : Prop :=
  ∀ j : Fin m, a j≠0 → j.val ≤ i.val+7 ∧ i.val ≤ j.val+7

theorem near_injective {m : ℕ} (i : Fin m) :
    Set.InjOn (localRead i) {a | supportedHere i a} := by
  intro a aH b bH eq
  funext j
  by_cases near : j.val ≤ i.val+7 ∧ i.val ≤ j.val+7
  · let k : Fin 15 := ⟨j.val+7-i.val,by omega⟩
    have z : i.val+k.val-7=j.val := by dsimp [k];omega
    have sum : i.val+k.val=j.val+7 := by dsimp [k];omega
    have zz : 7 ≤ i.val+k.val ∧ i.val+k.val-7<m := by rw [sum]; have :=j.isLt; omega
    have E := congrFun eq k
    simp only [localRead,dite_eq_left zz] at E
    have iz : (⟨i.val+k.val-7,zz.2⟩:Fin m)=j := Fin.ext z
    rwa [iz] at E
  · have x : a j=0 := by by_contra n; exact near (aH j n)
    have y : b j=0 := by by_contra n; exact near (bH j n)
    exact x.trans y.symm

/-- Sum of absolute fourth-order gaps over all run words of length at most eight. -/
def boundRun (P : Pair) : ℝ :=
    ∑ L : Fin 9, ∑ w : Word L.val, |runGap P w|

theorem run_abs_bounded (P : Pair) {L : ℕ} (h : L ≤ 8) (w : Word L) :
    |runGap P w| ≤ boundRun P := by
  let k : Fin 9 := ⟨L,by omega⟩
  calc
    _ ≤ ∑ ww : Word k.val, |runGap P ww| := single_le_sum (fun x _=>abs_nonneg _) (mem_univ w)
    _ ≤ _ := single_le_sum (f:=fun l : Fin 9 => ∑ ww : Word l.val, |runGap P ww|)
      (fun l _=>sum_nonneg fun ww _=>abs_nonneg _) (mem_univ k)

theorem abs_sign_le_one (y a : Fin 3) : |sign y a| ≤ 1 := by
  unfold sign
  split <;> split <;> norm_num

theorem signed_bound {m : ℕ} (y a : Cell m) : |signed y a| ≤ 1 := by
  unfold signed
  rw [Finset.abs_prod]
  simpa using Finset.prod_le_prod₀ (s:=univ) (g:=fun _ : Fin m => (1:ℝ))
    (fun j _=>abs_nonneg _) (fun j _=>abs_sign_le_one (y j) (a j))

theorem nonzero_term_near {m : ℕ} (P : Pair) (M : submatch P) {y a : Cell m} {i : Fin m}
    (hi : y i ≠ 0) (ne : signed y a * gap P a ≠ 0) :
    supportedHere i a ∧ |signed y a*gap P a| ≤ boundRun P := by
  have sg : signed y a≠0 := fun h=>ne (by rw [h,zero_mul])
  have gp : gap P a≠0 := fun h=>ne (by rw [h,mul_zero])
  obtain ⟨L,k,fit,w,lp,L8,hc,run,eq⟩ := changed_run_witness P M m a gp
  have nn : a i≠0 := (nonzero_signed_requires a y sg hi).symm ▸ hi
  have ix := within_located run nn
  constructor
  · intro j jH
    have jx := within_located run jH
    omega
  · rw [abs_mul,eq]
    exact (mul_le_of_le_one_left (abs_nonneg _) (signed_bound y a)).trans (run_abs_bounded P L8 w)

open scoped Classical in
theorem contributing_count {m : ℕ} (P : Pair) (M : submatch P) {y : Cell m} {i : Fin m}
    (hi : y i ≠ 0) :
    (univ.filter (fun a : Cell m=>signed y a*gap P a≠0)).card ≤ 3^15 := by
  classical
  let S := univ.filter (fun a : Cell m=>signed y a*gap P a≠0)
  have h : (S : Set (Cell m)) ⊆ {a | supportedHere i a} := by
    intro a ha
    exact (nonzero_term_near P M hi (mem_filter.mp ha).2).1
  have c := card_le_card_of_injOn (localRead i) (t:=univ)
    (fun x _ => mem_univ _) ((near_injective i).mono h)
  simpa [S,Cell,Fintype.card_fun] using c

/-- Every nonempty full block cell has a width-independent absolute
difference. Common contributions of either material are not claimed
small; this bounds only the informative signed change. -/
theorem uniform_nonempty_cell_change (P : Pair) (M : submatch P) {m : ℕ} (y : Cell m)
    (active : ∃ i, y i ≠ 0) : |cellChange P y| ≤ (3:ℝ)^15*boundRun P := by
  classical
  obtain ⟨i,hi⟩ := active
  let d (a : Cell m) := signed y a*gap P a
  let S := univ.filter (fun a : Cell m=>d a≠0)
  have eq : cellChange P y = ∑ a ∈ S,d a := by
    rw [signed_mass_change]
    symm
    apply sum_subset (filter_subset _ _)
    intro a _ N
    exact not_not.mp (fun h => N (mem_filter.mpr ⟨mem_univ _,h⟩))
  have K : 0 ≤ boundRun P := sum_nonneg fun L _=>sum_nonneg fun w _=>abs_nonneg _
  have t : (S.card:ℝ) ≤ (3:ℝ)^15 := by
    exact_mod_cast contributing_count P M hi
  rw [eq]
  calc
    _ ≤ ∑ a ∈ S,|d a| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ S,boundRun P := sum_le_sum (fun a ha=>(nonzero_term_near P M hi (mem_filter.mp
      ha).2).2)
    _ = (S.card:ℝ)*boundRun P := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right t K

end C185Changed
