/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Changed.Bound

/-! Only boundedly many informative block cells touch either outer
eight-edge strip. The signed rate mass there is uniformly bounded,
so the normalization by independent-block length costs O(1/m). -/

@[expose] public section

noncomputable section
open C185General C185Grade Finset Set
namespace C185Changed

/-- Indices in the first or last eight positions of a cell. -/
def outerEight (m : ℕ) : Finset (Fin m) :=
  univ.filter (fun i => i.val<8 ∨ m ≤ i.val+8)

theorem outer_eight_size (m : ℕ) : (outerEight m).card ≤ 16 := by
  let key (i : Fin m) : Bool×ℕ := if i.val<8 then (false,i.val) else (true,m-1-i.val)
  let R := (univ : Finset Bool) ×ˢ range 8
  have bound (i : Fin m) (hi : i ∈ outerEight m) : key i∈R := by
    have e := (mem_filter.mp hi).2
    by_cases h : i.val<8
    · simp [key,h,R]
    · have i8 : m-1-i.val<8 := by have :=i.isLt;omega
      simp [key,h,R,i8]
  have K : Set.InjOn key (outerEight m : Set (Fin m)) := by
    intro i _ j _ e
    have hi := i.isLt
    have hj := j.isLt
    unfold key at e
    by_cases a : i.val < 8 <;> by_cases b : j.val < 8
    · rw [ite_eq_left a, ite_eq_left b] at e
      exact Fin.ext (congrArg Prod.snd e)
    · rw [ite_eq_left a, ite_eq_right b] at e
      exact Bool.noConfusion (congrArg Prod.fst e)
    · rw [ite_eq_right a, ite_eq_left b] at e
      exact Bool.noConfusion (congrArg Prod.fst e)
    · rw [ite_eq_right a, ite_eq_right b] at e
      have values : m - 1 - i.val = m - 1 - j.val := congrArg Prod.snd e
      exact Fin.ext (by omega)
  have h := card_le_card_of_injOn key bound K
  simpa [R, card_product] using h

open scoped Classical in
/-- Cells with a nonzero coefficient change and a nonzero letter in the given region. -/
def informativeAt {m : ℕ} (P : Pair) (R : Finset (Fin m)) : Finset (Cell m) :=
  univ.filter (fun y => cellChange P y≠0 ∧ ∃ i ∈ R,y i≠0)

theorem changed_cell_near {m : ℕ} (P : Pair) (M : submatch P) {y : Cell m}
    (c : cellChange P y ≠ 0) {i : Fin m} (hi : y i ≠ 0) : supportedHere i y := by
  obtain ⟨_,L,k,_,_,_,L8,_,_,_,_,w⟩ := changed_cell_witness P M y c
  obtain ⟨a,b,_⟩ := w i hi
  intro j hj
  obtain ⟨c,d,_⟩ := w j hj
  omega

theorem informative_at_size {m : ℕ} (P : Pair) (M : submatch P) (R : Finset (Fin m)) :
    (informativeAt P R).card ≤ R.card * 3^15 := by
  classical
  let S := informativeAt P R
  have w (y : S) : ∃ i ∈ R,y.val i≠0 := (mem_filter.mp y.property).2.2
  let i (y : S) : R := ⟨(w y).choose,(w y).choose_spec.1⟩
  let key (y : S) : R × Cell 15 := (i y,localRead (i y).val y.val)
  have inj : Function.Injective key := by
    intro a b eq
    have e := congrArg Prod.fst eq
    have ea : supportedHere (i a).val a.val :=
      changed_cell_near P M (mem_filter.mp a.property).2.1 (w a).choose_spec.2
    have eb : supportedHere (i a).val b.val := by
      change i a=i b at e
      rw [e]
      exact changed_cell_near P M (mem_filter.mp b.property).2.1 (w b).choose_spec.2
    have j := congrArg Prod.snd eq
    change localRead (i a).val a.val=localRead (i b).val b.val at j
    change i a=i b at e
    rw [←e] at j
    exact Subtype.ext (near_injective (i a).val ea eb j)
  have h := Fintype.card_le_of_injective key inj
  simpa [S,Cell,Fintype.card_fun] using h

theorem boundary_rate_mass {m : ℕ} (P : Pair) (M : submatch P) :
    (∑ y ∈ informativeAt P (outerEight m), |cellChange P y|) ≤
      (16:ℝ)*(3:ℝ)^15*((3:ℝ)^15*boundRun P) := by
  classical
  let S := informativeAt P (outerEight m)
  let K := (3:ℝ)^15*boundRun P
  have k0 : 0 ≤ K := mul_nonneg (by positivity) (sum_nonneg fun L _=>sum_nonneg fun w
    _=>abs_nonneg _)
  have per (y : Cell m) (hy : y ∈ S) : |cellChange P y| ≤ K := by
    obtain ⟨i,_,hi⟩ := (mem_filter.mp hy).2.2
    exact uniform_nonempty_cell_change P M y ⟨i,hi⟩
  have card : S.card ≤ 16*3^15 := (informative_at_size P M _).trans
    (Nat.mul_le_mul_right _ (outer_eight_size m))
  calc
    _ ≤ ∑ _ ∈ S,K := sum_le_sum per
    _ = (S.card:ℝ)*K := by rw [sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast card) k0

end C185Changed
