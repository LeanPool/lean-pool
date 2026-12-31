/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortSeven
public import LeanPool.PermanentPortMinima.PortSupport

/-!
# Small retained two-port matrices

The interior row and column lists can differ. The small-order argument
requires the five interior and bordered values, with no condition on the
permanent of the whole retained matrix. Direct port entries are counted
separately throughout.
-/

@[expose] public section
namespace PortPermanent.Peel

variable {n : Nat} {A : Matrix n n} {r s R S : List (Fin n)}
  {a b i j k l : Fin n} {c : Int}

namespace Small

/-- The two indices of a bordered value are the retained ports. -/
structure Table (A : Matrix n n) (R S : List (Fin n)) (a b : Fin n) (c : Int) : Prop where
  /-- The two interior lists have equal length. -/
  square : R.length = S.length
  /-- The permanent on the interior lists is zero. -/
  interior : permanentOn A R S = 0
  /-- Prepending row a and column a gives zero permanent. -/
  aa : permanentOn A (a :: R) (a :: S) = 0
  /-- Prepending row b and column b gives zero permanent. -/
  bb : permanentOn A (b :: R) (b :: S) = 0
  /-- Prepending row a and column b gives permanent c. -/
  ab : permanentOn A (a :: R) (b :: S) = c
  /-- Prepending row b and column a gives permanent c. -/
  ba : permanentOn A (b :: R) (a :: S) = c
  /-- The common transfer is nonzero. -/
  nonzero : c ≠ 0

theorem Table.flip (p : Table A R S a b c) : Table A R S b a c :=
  ⟨p.square, p.interior, p.bb, p.aa, p.ba, p.ab, p.nonzero⟩

theorem Table.transposed (p : Table A R S a b c) :
    Table (transpose A) S R a b c :=
  ⟨p.square.symm, (permanentOn_transpose A R S).symm.trans p.interior,
    (permanentOn_transpose A (a :: R) (a :: S)).symm.trans p.aa,
    (permanentOn_transpose A (b :: R) (b :: S)).symm.trans p.bb,
    (permanentOn_transpose A (b :: R) (a :: S)).symm.trans p.ba,
    (permanentOn_transpose A (a :: R) (b :: S)).symm.trans p.ab, p.nonzero⟩

/-- Count all positions outside the two-by-two port block. -/
def cost (A : Matrix n n) (R S : List (Fin n)) (a b : Fin n) : Nat :=
  supportOn A R S + (row A S a + row (transpose A) R a) +
    (row A S b + row (transpose A) R b)

theorem cost_transpose (A : Matrix n n) (R S : List (Fin n)) (a b : Fin n) :
    cost A R S a b = cost (transpose A) S R a b := by
  unfold cost
  rw [supportOn_transpose A R S, transpose_transpose]
  omega

/-- The sum of the four nonzero indicators for port rows and columns a and b. -/
def direct (A : Matrix n n) (a b : Fin n) : Nat :=
  mark (A a a) + mark (A a b) + mark (A b a) + mark (A b b)

theorem cell (A : Matrix n n) (i k : Fin n) : permanentOn A [i] [k] = A i k := by
  have gone := permanentOn_perm_cols A [] (Laplace.erase_head k [])
  rw [expand]
  simp only [List.map_cons, List.map_nil, List.sum_cons, PortFamily.sum_empty,
    gone, PortPermanent.empty, Int.mul_one, Int.add_zero]

theorem pair (A : Matrix n n) (x i y k : Fin n) :
    permanentOn A [x,i] [y,k] = A x y * A i k + A x k * A i y := by
  have gone := permanentOn_perm A (Laplace.erase_head i []) (Laplace.erase_head k [])
  rw [permanentOn_border]
  simp only [List.map_cons, List.map_nil, List.sum_cons, PortFamily.sum_empty,
    gone, PortPermanent.empty, cell, Int.mul_one, Int.add_zero]

theorem erase_last (i j : Fin n) : ([i,j].erase j).Perm [i] :=
  (Laplace.erase_later i (show j ∈ [j] from List.mem_cons_self ..)).trans
    (List.Perm.cons i (Laplace.erase_head j []))

/-- With zero interior permanent the corner entry contributes nothing.
The four one-pair deletions are evaluated independently of the list order. -/
theorem border (A : Matrix n n) (x y i j k l : Fin n)
    (zero : permanentOn A [i,j] [k,l] = 0) :
    permanentOn A [x,i,j] [y,k,l] =
      PortFamily.link (A i k) (A i l) (A j k) (A j l)
        (A x k) (A x l) (A i y) (A j y) := by
  have ik := (permanentOn_perm A (Laplace.erase_head i [j])
    (Laplace.erase_head k [l])).trans (cell A j l)
  have jk := (permanentOn_perm A (erase_last i j)
    (Laplace.erase_head k [l])).trans (cell A i l)
  have il := (permanentOn_perm A (Laplace.erase_head i [j])
    (erase_last k l)).trans (cell A j k)
  have jl := (permanentOn_perm A (erase_last i j) (erase_last k l)).trans (cell A i k)
  rw [permanentOn_border]
  simp only [List.map_cons, List.map_nil, List.sum_cons, PortFamily.sum_empty,
    zero, Int.mul_zero, Int.zero_add, Int.add_zero, ik, jk, il, jl,
    PortFamily.link]
  rw [Int.mul_comm (A i y) (A j l), Int.mul_comm (A j y) (A i l),
      Int.mul_comm (A i y) (A j k), Int.mul_comm (A j y) (A i k)]

theorem Table.impossible_empty (p : Table A [] [] a b c) : False := by
  have z := p.interior
  rw [PortPermanent.empty] at z
  omega

theorem Table.impossible_single (p : Table A [i] [k] a b c) : False := by
  have z := (cell A i k).symm.trans p.interior
  have aa := p.aa
  have bb := p.bb
  have ab := p.ab
  have ba := p.ba
  simp only [pair, z, Int.mul_zero, Int.zero_add] at aa bb ab ba
  have prod := PortFamily.cross_product (A a k) (A i b) (A b k) (A i a)
  rw [ab, ba, aa, bb, Int.zero_mul] at prod
  exact p.nonzero ((PortFamily.zero_product prod).elim id id)

theorem Table.order (p : Table A R S a b c) : 2 ≤ R.length := by
  have len := p.square
  by_cases empty : R.length = 0
  · have nilR : R = [] := List.length_eq_zero_iff.mp empty
    have nilS : S = [] := List.length_eq_zero_iff.mp (by omega)
    subst R
    subst S
    exact False.elim p.impossible_empty
  by_cases one : R.length = 1
  · have oneS : S.length = 1 := by omega
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp one
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp oneS
    exact False.elim p.impossible_single
  omega

/-- Keep both diagonals available by applying this lemma also to p.flip. -/
theorem Table.channels (p : Table A [i,j] [k,l] a b c) :
    PortFamily.Channels (A i k) (A i l) (A j k) (A j l)
      (A a k) (A a l) (A b k) (A b l) (A i a) (A j a) (A i b) (A j b) c :=
  ⟨(pair A i j k l).symm.trans p.interior,
    (border A a a i j k l p.interior).symm.trans p.aa,
    (border A a b i j k l p.interior).symm.trans p.ab,
    (border A b a i j k l p.interior).symm.trans p.ba, p.nonzero⟩

theorem Table.two_cost (p : Table A [i,j] [k,l] a b c) :
    10 ≤ cost A [i,j] [k,l] a b := by
  obtain ⟨ik,il,jk,jl⟩ := PortSupport.interior_nonzero p.channels
  have pa : 3 ≤ mark (A a k) + mark (A a l) + mark (A i a) + mark (A j a) :=
    PortSupport.port_cost p.channels
  have pb : 3 ≤ mark (A b k) + mark (A b l) + mark (A i b) + mark (A j b) :=
    PortSupport.port_cost p.flip.channels
  simp only [cost, supportOn, row, mass_cons, mass_nil, transpose_apply,
    mark_one ik, mark_one il, mark_one jk, mark_one jl, Nat.add_zero]
  omega

theorem two_labels_of_length {xs : List (Fin n)} (h : xs.length = 2) :
    ∃ i j, xs = [i,j] := by
  cases xs with
  | nil => simp at h
  | cons i xs =>
    rw [List.length_cons] at h
    obtain ⟨j,rfl⟩ := List.length_eq_one_iff.mp (show xs.length = 1 by omega)
    exact ⟨i,j,rfl⟩

/-- A list-level base case for induction on the interior order. -/
theorem Table.base (p : Table A R S a b c) (size : R.length ≤ 2) :
    R.length + 8 ≤ cost A R S a b := by
  have low := p.order
  have len := p.square
  have r2 : R.length = 2 := by omega
  have s2 : S.length = 2 := by omega
  obtain ⟨x,y,rfl⟩ := two_labels_of_length r2
  obtain ⟨u,v,rfl⟩ := two_labels_of_length s2
  exact p.two_cost

theorem size (r : List (Fin n)) (ne : a ≠ b) (ha : a ∉ r) (hb : b ∉ r) :
    (remaining r).length = (remaining (a :: b :: r)).length + 2 := by
  have h := size_step r b hb
  have e := size_step (b :: r) a (by simp [ne, ha])
  omega

/-- The port retained after a single deletion must be moved to the front.
Only the second permutation needs the exchange of deletion order. -/
theorem arms (r : List (Fin n)) (ne : a ≠ b) (ha : a ∉ r) (hb : b ∉ r) :
    (remaining (b :: r)).Perm (a :: remaining (a :: b :: r)) ∧
    (remaining (a :: r)).Perm (b :: remaining (a :: b :: r)) := by
  have swap : (b :: a :: r).Perm (a :: b :: r) := List.Perm.swap _ _ _
  have q : (remaining (b :: a :: r)).Perm (remaining (a :: b :: r)) :=
    remaining_perm_of_mem_iff (fun _ => swap.mem_iff)
  refine ⟨remaining_cons_perm (b :: r) a (by simp [ne, ha]), ?_⟩
  exact (remaining_cons_perm (a :: r) b (by simp [Ne.symm ne, hb])).trans
    (List.Perm.cons b q)

end Small

/-- Convert the original deleted labels to the two retained border labels.
The forward equation retains b as its row port and a as its column port. -/
theorem CrossOn.small_table (p : CrossOn A r s a b c) :
    Small.Table A (remaining (a :: b :: r)) (remaining (a :: b :: s)) a b c := by
  obtain ⟨ra,rb⟩ := Small.arms r p.distinct p.ra p.rb
  obtain ⟨ca,cb⟩ := Small.arms s p.distinct p.ca p.cb
  refine ⟨?_, p.interior,
    (permanentOn_perm A ra ca).symm.trans p.second,
    (permanentOn_perm A rb cb).symm.trans p.first,
    (permanentOn_perm A ra cb).symm.trans p.backward,
    (permanentOn_perm A rb ca).symm.trans p.forward, p.nonzero⟩
  have rowLen := Small.size r p.distinct p.ra p.rb
  have colLen := Small.size s p.distinct p.ca p.cb
  have len := p.square
  omega

/-- No position is charged twice. In particular the column costs below
the ports use only the rows left after deleting both ports. -/
theorem CrossOn.small_split (p : CrossOn A r s a b c) :
    support A r s =
      Small.cost A (remaining (a :: b :: r)) (remaining (a :: b :: s)) a b +
        Small.direct A a b := by
  have ra : a ∉ b :: r := by simp [p.distinct, p.ra]
  have ca : a ∉ b :: s := by simp [p.distinct, p.ca]
  rw [support_row A r s b p.rb, support_row A (b :: r) s a ra,
      support_col A (a :: b :: r) s b p.cb, support_col A (a :: b :: r) (b :: s) a ca,
      degree_step A s b b p.cb, degree_step A (b :: s) b a ca,
      degree_step A s a b p.cb, degree_step A (b :: s) a a ca]
  unfold degree support Small.cost Small.direct
  omega

/-- The order obstruction applies to every retained CrossOn, including
those obtained by changing the ambient matrix. -/
theorem CrossOn.small_order (p : CrossOn A r s a b c) :
    4 ≤ (remaining r).length := by
  have len := Small.size r p.distinct p.ra p.rb
  have low := p.small_table.order
  omega

/-- In every order, the stronger retained bound is equivalent to a
statement involving only the interior lists and the four border costs. -/
theorem CrossOn.cost_iff (p : CrossOn A r s a b c) :
    (remaining r).length + 6 + Small.direct A a b ≤ support A r s ↔
    (remaining (a :: b :: r)).length + 8 ≤
      Small.cost A (remaining (a :: b :: r)) (remaining (a :: b :: s)) a b := by
  have len := Small.size r p.distinct p.ra p.rb
  rw [p.small_split]
  omega

theorem CrossOn.small_plus (p : CrossOn A r s a b c)
    (size : (remaining r).length ≤ 4) :
    (remaining r).length + 6 + Small.direct A a b ≤ support A r s := by
  have len := Small.size r p.distinct p.ra p.rb
  exact p.cost_iff.mpr (p.small_table.base (by omega))

theorem CrossOn.through_four (p : CrossOn A r s a b c)
    (size : (remaining r).length ≤ 4) :
    (remaining r).length + 6 ≤ support A r s := by
  have bound := p.small_plus size
  omega

namespace Seven

/-- This discharges the small-order premise without either thickness
assumption or the whole-permanent equation. -/
theorem through_four (A : Matrix n n) (a b : Fin n) : ThroughFour A a b :=
  fun _ _ _ p size _ _ => p.toCrossOn.through_four size

theorem core_of_five (five : NoFiveTen A a b) : CoreBound A a b :=
  core_of_four_five (through_four A a b) five

theorem lower_of_five (p : Port A a b c) (five : NoFiveTen A a b) :
    n + 6 ≤ nonzeroCount A :=
  lower_of_four_five p (through_four A a b) five

end Seven
end PortPermanent.Peel
end
