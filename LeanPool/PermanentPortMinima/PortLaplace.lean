/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortPermanent

/-!
# Laplace expansion on either axis of a permanent

Reordering is valid even for lists with repeated labels. In a one-term
expansion only the opposite list needs to be duplicate-free. All support
conditions concern the retained rectangle of the matrix.
-/

@[expose] public section
namespace PortPermanent

variable {m n : Nat}

/-- The transpose of an integer matrix, with row and column indices exchanged. -/
def transpose (A : Matrix m n) : Matrix n m := fun j i => A i j

theorem transpose_apply (A : Matrix m n) (j : Fin n) (i : Fin m) :
    transpose A j i = A i j := rfl

theorem transpose_transpose (A : Matrix m n) : transpose (transpose A) = A := rfl

namespace Laplace

theorem sum_congr {α : Type} (xs : List α) (f g : α → Int)
    (eq : ∀ x, x ∈ xs → f x = g x) :
    (xs.map f).sum = (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hd := eq x (List.mem_cons_self ..)
    have tl := ih (fun y hy => eq y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, hd, tl]

theorem sum_perm {α : Type} {xs ys : List α} (p : xs.Perm ys) (f : α → Int) :
    (xs.map f).sum = (ys.map f).sum := by
  induction p with
  | nil => rfl
  | cons x _ ih => simp only [List.map_cons, List.sum_cons, ih]
  | swap x y xs =>
    simp only [List.map_cons, List.sum_cons]
    omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem sum_add {α : Type} (xs : List α) (f g : α → Int) :
    (xs.map fun x => f x + g x).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    omega

theorem mul_sum {α : Type} (xs : List α) (a : Int) (f : α → Int) :
    a * (xs.map f).sum = (xs.map fun x => a * f x).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, Int.mul_add, ih]

theorem sum_exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Int) :
    (xs.map fun x => (ys.map fun y => f x y).sum).sum =
      (ys.map fun y => (xs.map fun x => f x y).sum).sum := by
  induction xs with
  | nil =>
    symm
    exact sum_vanish ys (fun y => (([] : List α).map fun x => f x y).sum)
      (fun _ _ => rfl)
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    exact (sum_add ys (f x) (fun y => (xs.map fun z => f z y).sum)).symm

theorem weighted_exchange {α β : Type} (xs : List α) (ys : List β)
    (a : α → Int) (b : β → Int) (f : α → β → Int) :
    (xs.map fun x => a x * (ys.map fun y => b y * f x y).sum).sum =
      (ys.map fun y => b y * (xs.map fun x => a x * f x y).sum).sum := by
  calc
    _ = (xs.map fun x => (ys.map fun y => a x * (b y * f x y)).sum).sum := by
      apply sum_congr
      intro x _
      exact mul_sum ys (a x) (fun y => b y * f x y)
    _ = (ys.map fun y => (xs.map fun x => a x * (b y * f x y)).sum).sum :=
      sum_exchange xs ys (fun x y => a x * (b y * f x y))
    _ = _ := by
      apply sum_congr
      intro y _
      change (xs.map fun x => a x * (b y * f x y)).sum =
        b y * (xs.map fun x => a x * f x y).sum
      rw [mul_sum xs (b y)]
      apply sum_congr
      intro x _
      change a x * (b y * f x y) = b y * (a x * f x y)
      rw [← Int.mul_assoc, ← Int.mul_assoc, Int.mul_comm (a x) (b y)]

theorem erase_perm_of_mem {xs ys : List (Fin n)} (p : xs.Perm ys)
    {x : Fin n} (hx : x ∈ xs) : (xs.erase x).Perm (ys.erase x) := by
  have hy : x ∈ ys := p.mem_iff.mp hx
  exact (((List.perm_cons_erase hx).symm.trans p).trans
    (List.perm_cons_erase hy)).cons_inv

theorem erase_head (x : Fin n) (xs : List (Fin n)) :
    ((x :: xs).erase x).Perm xs := by
  have h : x ∈ x :: xs := List.mem_cons_self ..
  exact (List.perm_cons_erase h).symm.cons_inv

theorem erase_later (x : Fin n) {xs : List (Fin n)} {y : Fin n} (h : y ∈ xs) :
    ((x :: xs).erase y).Perm (x :: xs.erase y) := by
  have hy : y ∈ x :: xs := List.mem_cons_of_mem _ h
  have swap : (x :: y :: xs.erase y).Perm (y :: x :: xs.erase y) :=
    List.Perm.swap _ _ _
  have p := (List.Perm.cons x (List.perm_cons_erase h)).trans swap
  exact ((List.perm_cons_erase hy).symm.trans p).cons_inv

end Laplace

/-- Only entries in the retained rectangle can affect the answer. -/
theorem permanentOn_congr_on (A B : Matrix m n) (rs : List (Fin m)) (cs : List (Fin n))
    (eq : ∀ i, i ∈ rs → ∀ j, j ∈ cs → A i j = B i j) :
    permanentOn A rs cs = permanentOn B rs cs := by
  induction rs generalizing cs with
  | nil => cases cs <;> simp [permanentOn]
  | cons i rs ih =>
    rw [expand A, expand B]
    apply Laplace.sum_congr
    intro j hj
    have hd := eq i (List.mem_cons_self ..) j hj
    have tl := ih (cs.erase j) (fun k hk l hl =>
      eq k (List.mem_cons_of_mem _ hk) l (List.mem_of_mem_erase hl))
    rw [hd, tl]

/-- Column permutations, including permutations of repeated indices. -/
theorem permanentOn_perm_cols (A : Matrix m n) (rs : List (Fin m))
    {cs ds : List (Fin n)} (p : cs.Perm ds) :
    permanentOn A rs cs = permanentOn A rs ds := by
  induction rs generalizing cs ds with
  | nil =>
    have len := p.length_eq
    cases cs with
    | nil =>
      cases ds with
      | nil => rfl
      | cons j ds => simp at len
    | cons j cs =>
      cases ds with
      | nil => simp at len
      | cons k ds => simp [permanentOn]
  | cons i rs ih =>
    rw [expand, expand]
    calc
      _ = (cs.map fun j => A i j * permanentOn A rs (ds.erase j)).sum := by
        apply Laplace.sum_congr
        intro j hj
        apply congrArg (fun z : Int => A i j * z)
        apply ih
        exact Laplace.erase_perm_of_mem p hj
      _ = _ := Laplace.sum_perm p (fun j => A i j * permanentOn A rs (ds.erase j))

/-- Separate the corner entry from the remaining first-row choices. -/
theorem permanentOn_corner (A : Matrix m n) (i : Fin m) (rs : List (Fin m))
    (j : Fin n) (cs : List (Fin n)) :
    permanentOn A (i :: rs) (j :: cs) =
      A i j * permanentOn A rs cs +
        (cs.map fun k => A i k * permanentOn A rs (j :: cs.erase k)).sum := by
  have head := permanentOn_perm_cols A rs (Laplace.erase_head j cs)
  simp only [expand, List.map_cons, List.sum_cons, head]
  apply congrArg (fun z : Int => A i j * permanentOn A rs cs + z)
  apply Laplace.sum_congr
  intro k hk
  exact congrArg (fun z : Int => A i k * z)
    (permanentOn_perm_cols A rs (Laplace.erase_later j hk))

/-- In the non-corner part choose both the first row's column and the
first column's row. Exchanging these two finite sums interchanges axes.
The induction bound counts rows only. -/
theorem permanentOn_transpose (A : Matrix m n) (rows : List (Fin m))
    (cols : List (Fin n)) :
    permanentOn A rows cols = permanentOn (transpose A) cols rows := by
  have aux (N : Nat) (rs : List (Fin m)) (cs : List (Fin n)) (bound : rs.length ≤ N) :
      permanentOn A rs cs = permanentOn (transpose A) cs rs := by
    induction N generalizing rs cs with
    | zero =>
      cases rs with
      | nil => cases cs <;> simp [permanentOn]
      | cons i rs => simp at bound
    | succ N ih =>
      cases rs with
      | nil => cases cs <;> simp [permanentOn]
      | cons i rs =>
        cases cs with
        | nil => simp [permanentOn]
        | cons j cs =>
          simp only [List.length_cons] at bound
          have hr : rs.length ≤ N := by omega
          let f : Fin n → Fin m → Int := fun k a =>
            permanentOn A (rs.erase a) (cs.erase k)
          have lhs :
              (cs.map fun k => A i k * permanentOn A rs (j :: cs.erase k)).sum =
              (cs.map fun k => A i k * (rs.map fun a => A a j * f k a).sum).sum := by
            apply Laplace.sum_congr
            intro k _
            apply congrArg (fun z : Int => A i k * z)
            rw [ih rs (j :: cs.erase k) hr, expand]
            apply Laplace.sum_congr
            intro a ha
            have len := (List.perm_cons_erase ha).length_eq
            simp only [List.length_cons] at len
            have le : (rs.erase a).length ≤ N := by omega
            exact congrArg (fun z : Int => A a j * z)
              (ih (rs.erase a) (cs.erase k) le).symm
          have rhs :
              (rs.map fun a => A a j * permanentOn (transpose A) cs (i :: rs.erase a)).sum =
              (rs.map fun a => A a j * (cs.map fun k => A i k * f k a).sum).sum := by
            apply Laplace.sum_congr
            intro a ha
            have len := (List.perm_cons_erase ha).length_eq
            simp only [List.length_cons] at len
            have le : (i :: rs.erase a).length ≤ N := by
              simp only [List.length_cons]
              omega
            exact congrArg (fun z : Int => A a j * z)
              ((ih (i :: rs.erase a) cs le).symm.trans (expand A i (rs.erase a) cs))
          have swap := Laplace.weighted_exchange cs rs (A i) (fun a => A a j) f
          rw [permanentOn_corner A i rs j cs, permanentOn_corner (transpose A) j cs i rs,
            ih rs cs hr]
          exact congrArg (fun z : Int => A i j * permanentOn (transpose A) cs rs + z)
            (lhs.trans (swap.trans rhs.symm))
  exact aux rows.length rows cols (Nat.le_refl _)

theorem permanentOn_perm_rows (A : Matrix m n) {rs ts : List (Fin m)}
    (cs : List (Fin n)) (p : rs.Perm ts) :
    permanentOn A rs cs = permanentOn A ts cs :=
  (permanentOn_transpose A rs cs).trans
    ((permanentOn_perm_cols (transpose A) cs p).trans
      (permanentOn_transpose A ts cs).symm)

theorem permanentOn_perm (A : Matrix m n) {rs ts : List (Fin m)}
    {cs ds : List (Fin n)} (pr : rs.Perm ts) (pc : cs.Perm ds) :
    permanentOn A rs cs = permanentOn A ts ds :=
  (permanentOn_perm_rows A cs pr).trans (permanentOn_perm_cols A ts pc)

theorem permanentOn_first_col (A : Matrix m n) (rs : List (Fin m))
    (j : Fin n) (cs : List (Fin n)) :
    permanentOn A rs (j :: cs) =
      (rs.map fun i => A i j * permanentOn A (rs.erase i) cs).sum := by
  rw [permanentOn_transpose A rs (j :: cs), expand]
  apply Laplace.sum_congr
  intro i _
  exact congrArg (fun z : Int => A i j * z)
    (permanentOn_transpose A (rs.erase i) cs).symm

/-- A bordered permanent in terms of the interior and its one-pair deletions. -/
theorem permanentOn_border (A : Matrix m n) (i : Fin m) (rs : List (Fin m))
    (j : Fin n) (cs : List (Fin n)) :
    permanentOn A (i :: rs) (j :: cs) =
      A i j * permanentOn A rs cs +
      (cs.map fun k => A i k *
        (rs.map fun a => A a j * permanentOn A (rs.erase a) (cs.erase k)).sum).sum := by
  rw [permanentOn_corner]
  simp only [permanentOn_first_col]

/-- Expand at any retained row. Exactly one occurrence of its label is
removed, even if it occurs more than once. -/
theorem permanentOn_expand_row (A : Matrix m n) (rs : List (Fin m))
    (cs : List (Fin n)) (i : Fin m) (hi : i ∈ rs) :
    permanentOn A rs cs =
      (cs.map fun j => A i j * permanentOn A (rs.erase i) (cs.erase j)).sum :=
  (permanentOn_perm_rows A cs (List.perm_cons_erase hi)).trans
    (expand A i (rs.erase i) cs)

theorem permanentOn_expand_col (A : Matrix m n) (rs : List (Fin m))
    (cs : List (Fin n)) (j : Fin n) (hj : j ∈ cs) :
    permanentOn A rs cs =
      (rs.map fun i => A i j * permanentOn A (rs.erase i) (cs.erase j)).sum := by
  rw [permanentOn_transpose A rs cs, permanentOn_expand_row (transpose A) cs rs j hj]
  apply Laplace.sum_congr
  intro i _
  exact congrArg (fun z : Int => A i j * z)
    (permanentOn_transpose A (rs.erase i) (cs.erase j)).symm

theorem permanentOn_single_row (A : Matrix m n) (rs : List (Fin m))
    (cs : List (Fin n)) (i : Fin m) (j : Fin n)
    (hi : i ∈ rs) (hj : j ∈ cs) (nd : cs.Nodup)
    (off : ∀ k, k ∈ cs → k ≠ j → A i k = 0) :
    permanentOn A rs cs = A i j * permanentOn A (rs.erase i) (cs.erase j) :=
  (permanentOn_perm_rows A cs (List.perm_cons_erase hi)).trans
    (expand_single A i (rs.erase i) cs j nd hj off)

theorem permanentOn_single_col (A : Matrix m n) (rs : List (Fin m))
    (cs : List (Fin n)) (i : Fin m) (j : Fin n)
    (hi : i ∈ rs) (hj : j ∈ cs) (nd : rs.Nodup)
    (off : ∀ k, k ∈ rs → k ≠ i → A k j = 0) :
    permanentOn A rs cs = A i j * permanentOn A (rs.erase i) (cs.erase j) := by
  rw [permanentOn_expand_col A rs cs j hj]
  refine sum_single rs (fun k => A k j * permanentOn A (rs.erase k) (cs.erase j)) i nd hi ?_
  intro k hk ne
  rw [off k hk ne, Int.zero_mul]

theorem permanentOn_zero_row (A : Matrix m n) (rs : List (Fin m))
    (cs : List (Fin n)) (i : Fin m) (hi : i ∈ rs)
    (zero : ∀ j, j ∈ cs → A i j = 0) :
    permanentOn A rs cs = 0 :=
  (permanentOn_perm_rows A cs (List.perm_cons_erase hi)).trans
    (expand_zero A i (rs.erase i) cs zero)

theorem permanentOn_zero_col (A : Matrix m n) (rs : List (Fin m))
    (cs : List (Fin n)) (j : Fin n) (hj : j ∈ cs)
    (zero : ∀ i, i ∈ rs → A i j = 0) :
    permanentOn A rs cs = 0 := by
  rw [permanentOn_expand_col A rs cs j hj]
  apply sum_vanish
  intro i hi
  rw [zero i hi, Int.zero_mul]

/-- Erasing a retained index agrees, up to order, with adding it to
the deletion list. This also works if the label was already deleted. -/
theorem remaining_erase_perm (ds : List (Fin n)) (i : Fin n) :
    ((remaining ds).erase i).Perm (remaining (i :: ds)) := by
  apply (List.perm_ext_iff_of_nodup ((remaining_nodup ds).erase i)
    (remaining_nodup (i :: ds))).mpr
  intro k
  rw [(remaining_nodup ds).mem_erase_iff, mem_remaining, mem_remaining]
  by_cases h : k = i
  · subst k
    simp
  · simp [h]

theorem remaining_cons_perm (ds : List (Fin n)) (i : Fin n) (hi : i ∉ ds) :
    (remaining ds).Perm (i :: remaining (i :: ds)) :=
  (List.perm_cons_erase ((mem_remaining ds i).mpr hi)).trans
    (List.Perm.cons i (remaining_erase_perm ds i))

theorem remaining_perm_of_mem_iff {ds es : List (Fin n)}
    (eq : ∀ i, i ∈ ds ↔ i ∈ es) : (remaining ds).Perm (remaining es) := by
  apply (List.perm_ext_iff_of_nodup (remaining_nodup ds) (remaining_nodup es)).mpr
  intro i
  rw [mem_remaining, mem_remaining, eq i]

theorem minor_congr_deleted (A : Matrix m n) {dr er : List (Fin m)} {dc ec : List (Fin n)}
    (rows : ∀ i, i ∈ dr ↔ i ∈ er) (cols : ∀ j, j ∈ dc ↔ j ∈ ec) :
    minor A dr dc = minor A er ec :=
  permanentOn_perm A (remaining_perm_of_mem_iff rows) (remaining_perm_of_mem_iff cols)

theorem permanentOn_erase_eq_minor (A : Matrix m n) (dr : List (Fin m))
    (dc : List (Fin n)) (i : Fin m) (j : Fin n) :
    permanentOn A ((remaining dr).erase i) ((remaining dc).erase j) =
      minor A (i :: dr) (j :: dc) :=
  permanentOn_perm A (remaining_erase_perm dr i) (remaining_erase_perm dc j)

/-- The same border identity with absolute indices and deletion lists. -/
theorem minor_border (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (i : Fin m) (j : Fin n) (hi : i ∉ dr) (hj : j ∉ dc) :
    minor A dr dc = A i j * minor A (i :: dr) (j :: dc) +
      ((remaining (j :: dc)).map fun k => A i k *
        ((remaining (i :: dr)).map fun a =>
          A a j * minor A (a :: i :: dr) (k :: j :: dc)).sum).sum := by
  have p := permanentOn_perm A (remaining_cons_perm dr i hi) (remaining_cons_perm dc j hj)
  refine (p.trans (permanentOn_border A i (remaining (i :: dr)) j (remaining (j :: dc)))).trans ?_
  apply congrArg (fun z : Int => A i j * minor A (i :: dr) (j :: dc) + z)
  apply Laplace.sum_congr
  intro k _
  apply congrArg (fun z : Int => A i k * z)
  apply Laplace.sum_congr
  intro a _
  exact congrArg (fun z : Int => A a j * z)
    (permanentOn_erase_eq_minor A (i :: dr) (j :: dc) a k)

theorem minor_transpose (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n)) :
    minor A dr dc = minor (transpose A) dc dr :=
  permanentOn_transpose A (remaining dr) (remaining dc)

theorem minor_expand_row (A : Matrix m n) (dr : List (Fin m))
    (dc : List (Fin n)) (i : Fin m) (hi : i ∉ dr) :
    minor A dr dc =
      ((remaining dc).map fun j => A i j * minor A (i :: dr) (j :: dc)).sum := by
  rw [minor, permanentOn_expand_row A _ _ i ((mem_remaining dr i).mpr hi)]
  apply Laplace.sum_congr
  intro j _
  exact congrArg (fun z : Int => A i j * z) (permanentOn_erase_eq_minor A dr dc i j)

theorem minor_expand_col (A : Matrix m n) (dr : List (Fin m))
    (dc : List (Fin n)) (j : Fin n) (hj : j ∉ dc) :
    minor A dr dc =
      ((remaining dr).map fun i => A i j * minor A (i :: dr) (j :: dc)).sum := by
  rw [minor, permanentOn_expand_col A _ _ j ((mem_remaining dc j).mpr hj)]
  apply Laplace.sum_congr
  intro i _
  exact congrArg (fun z : Int => A i j * z) (permanentOn_erase_eq_minor A dr dc i j)

theorem minor_single_row (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (i : Fin m) (j : Fin n) (hi : i ∉ dr) (hj : j ∉ dc)
    (off : ∀ k, k ∉ dc → k ≠ j → A i k = 0) :
    minor A dr dc = A i j * minor A (i :: dr) (j :: dc) :=
  (permanentOn_single_row A (remaining dr) (remaining dc) i j
    ((mem_remaining dr i).mpr hi) ((mem_remaining dc j).mpr hj)
    (remaining_nodup dc) (fun k hk => off k ((mem_remaining dc k).mp hk))).trans
      (congrArg (fun z : Int => A i j * z) (permanentOn_erase_eq_minor A dr dc i j))

theorem minor_single_col (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (i : Fin m) (j : Fin n) (hi : i ∉ dr) (hj : j ∉ dc)
    (off : ∀ k, k ∉ dr → k ≠ i → A k j = 0) :
    minor A dr dc = A i j * minor A (i :: dr) (j :: dc) :=
  (permanentOn_single_col A (remaining dr) (remaining dc) i j
    ((mem_remaining dr i).mpr hi) ((mem_remaining dc j).mpr hj)
    (remaining_nodup dr) (fun k hk => off k ((mem_remaining dr k).mp hk))).trans
      (congrArg (fun z : Int => A i j * z) (permanentOn_erase_eq_minor A dr dc i j))

theorem minor_zero_row (A : Matrix m n) (dr : List (Fin m))
    (dc : List (Fin n)) (i : Fin m) (hi : i ∉ dr)
    (zero : ∀ j, j ∉ dc → A i j = 0) :
    minor A dr dc = 0 :=
  permanentOn_zero_row A _ _ i ((mem_remaining dr i).mpr hi)
    (fun j hj => zero j ((mem_remaining dc j).mp hj))

theorem minor_zero_col (A : Matrix m n) (dr : List (Fin m))
    (dc : List (Fin n)) (j : Fin n) (hj : j ∉ dc)
    (zero : ∀ i, i ∉ dr → A i j = 0) :
    minor A dr dc = 0 :=
  permanentOn_zero_col A _ _ j ((mem_remaining dc j).mpr hj)
    (fun i hi => zero i ((mem_remaining dr i).mp hi))

theorem permanent_single_row (A : Matrix n n) (i j : Fin n)
    (off : ∀ k, k ≠ j → A i k = 0) :
    permanent A = A i j * single A i j :=
  (minor_nil A).symm.trans
    (minor_single_row A [] [] i j (by simp) (by simp) (fun k _ => off k))

theorem permanent_single_col (A : Matrix n n) (i j : Fin n)
    (off : ∀ k, k ≠ i → A k j = 0) :
    permanent A = A i j * single A i j :=
  (minor_nil A).symm.trans
    (minor_single_col A [] [] i j (by simp) (by simp) (fun k _ => off k))

end PortPermanent
end
