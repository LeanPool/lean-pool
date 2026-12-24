/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import LeanPool.BinaryMovieApproximation.A62U12.ZZZLMixedEntropy

/-! The opposite color always follows. On A to B retain the word window;
on B to A shift past the oldest word and append a fresh uniform word.
Both kinds of boundary optionally restart with a full uniform window. -/

@[expose] public section
noncomputable section



namespace A62U12.Family
open A62U12.Flow A62U12.Mark A62U12.Physical
variable {F Z : Type*} [Fintype F] [Fintype Z] [Nonempty F] [Nonempty Z] [DecidableEq Z]
/-- Uniform mass assigned to each member of a finite type. -/
def unif (F : Type*) [Fintype F] : ℝ := 1/(Fintype.card F:ℝ)
theorem unif_pos (F : Type*) [Fintype F] [Nonempty F] : 0<unif F := by
  unfold unif;positivity
theorem unif_sum (F : Type*) [Fintype F] [Nonempty F] : (∑ _ : F,unif F)=1 := by
  simp [unif,(show (Fintype.card F:ℝ)≠0 by positivity)]
/-- Move the oldest symbol out of a fixed-length buffer and append the new symbol, reversibly. -/
def appendPerm (n : ℕ) (F : Type*) :
    ((Fin (n+1)→F) × F) ≃ ((Fin (n+1)→F) × F) where
  toFun q := (Fin.snoc (Fin.tail q.1) q.2,q.1 0)
  invFun q := (Fin.cons q.2 (Fin.init q.1),q.1 (Fin.last n))
  left_inv := by intro q;rcases q with ⟨x,y⟩;simp
  right_inv := by intro q;rcases q with ⟨x,y⟩;simp
/-- Average a permutation on an augmented space over a uniformly sampled auxiliary coordinate. -/
def forget (T : Z × F ≃ Z × F) (x y : Z) := ∑ f : F,if (T (x,f)).1=y then unif F else 0
omit [Nonempty Z] in
theorem forget_row (T : Z × F ≃ Z × F) (x : Z) : ∑ y,forget T x y=1 := by
  unfold forget;
  rw [Finset.sum_comm];
  simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] using unif_sum F
omit [Nonempty Z] in
theorem forget_col (T : Z × F ≃ Z × F) (y : Z) : ∑ x,forget T x y=1 := by
  have perm := T.sum_comp (fun p : Z×F => if p.1=y then unif F else 0)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at perm
  change (∑ x,∑ f : F,if (T (x,f)).1=y then unif F else 0)=_
  rw [perm,Finset.sum_comm]
  simpa only [Finset.sum_ite_eq',Finset.mem_univ,ite_true] using unif_sum F
/-- Alternate Boolean phases, preserving the buffer on one half-step and applying the averaged
move on the other. -/
def old (T : Z × F ≃ Z × F) (x y : Bool × Z) :=
  if y.1=x.1 then 0 else if x.1 then forget T x.2 y.2 else if y.2=x.2 then 1 else 0
/-- Refresh row that always changes Boolean phase and draws the new buffer uniformly. -/
def cutRow (Z : Type*) [Fintype Z] (x y : Bool × Z) := if y.1=x.1 then 0 else unif Z
/-- Mix the original alternating move with the dyadically weighted refresh row. -/
def move (T : Z × F ≃ Z × F) (J : ℕ) (x y : Bool × Z) :=
  (1-d J)*old T x y + d J*cutRow Z x y
/-- Uniform stationary weight on the product of the phase bit and buffer. -/
def palmRow (Z : Type*) [Fintype Z] (_ : Bool × Z) := (1/2:ℝ)*unif Z
omit [Nonempty Z] in
theorem old_doubly (T : Z × F ≃ Z × F) :
    (∀ x,∑ y,old T x y=1) ∧ (∀ y,∑ x,old T x y=1) := by
  constructor <;> rintro ⟨b,v⟩ <;> cases b <;>
    simp [Fintype.sum_prod_type,old,forget_row,forget_col]
omit [DecidableEq Z] in
theorem cut_doubly : (∀ x,∑ y,cutRow Z x y=1) ∧ (∀ y,∑ x,cutRow Z x y=1) := by
  constructor <;> rintro ⟨b,v⟩ <;> cases b <;>
    simp [Fintype.sum_prod_type,cutRow,unif,(show (Fintype.card Z:ℝ)≠0 by positivity)]
omit [Fintype Z] [Nonempty Z] in
theorem old_nonneg (T : Z × F ≃ Z × F) (x y : Bool × Z) : 0 ≤ old T x y := by
  have nn (z v : Z) : 0 ≤ forget T z v :=
    Finset.sum_nonneg fun _ _ => by
      split <;>
        first
        | exact (unif_pos F).le
        | exact le_rfl
  unfold old;
  split_ifs <;>
    first
    | positivity
    | apply nn
theorem move_prob (T : Z × F ≃ Z × F) (J : ℕ) (x : Bool × Z) : Prob (move T J x) := by
  constructor
  · intro y;unfold move
    apply add_nonneg (mul_nonneg (sub_nonneg.mpr (d_one _)) (old_nonneg ..))
    apply mul_nonneg (d_pos _).le;
    unfold cutRow;
    split <;> first | exact le_rfl | exact (unif_pos Z).le
  · simp only [move,Finset.sum_add_distrib,←Finset.mul_sum,(old_doubly T).1 x,(cut_doubly
    (Z:=Z)).1 x];ring
theorem move_invariant (T : Z × F ≃ Z × F) (J : ℕ) (y : Bool × Z) :
    ∑ x,palmRow Z x*move T J x y=palmRow Z y := by
  simp only [palmRow,←Finset.mul_sum,move,Finset.sum_add_distrib,←Finset.mul_sum,(old_doubly T).2 y,
    (cut_doubly (Z:=Z)).2 y];ring
theorem opposite_support (T : Z × F ≃ Z × F) (J : ℕ) (x y : Bool × Z) :
    0<move T J x y ↔ y.1≠x.1 := by
  by_cases e : y.1=x.1
  · simp [move,cutRow,old,e]
  · constructor
    · exact fun _ => e
    · intro _;rw [move,cutRow,ite_eq_right e]
      exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (d_one _))
        (old_nonneg T x y)) (mul_pos (d_pos _) (unif_pos Z))
theorem move_floor (T : Z × F ≃ Z × F) (J k : ℕ) (hk : d k ≤ unif Z) : RegFloor (move T J) J k := by
  refine ⟨fun x => by simp [move,cutRow,old],?_,?_⟩
  · intro x y h;exact (opposite_support ..).mpr ((opposite_support ..).mp h).symm
  · intro x y h;have e := (opposite_support ..).mp h
    simpa [move,cutRow,e] using refreshed_floor J k (old T x y) (unif Z) (old_nonneg ..) hk
end A62U12.Family
