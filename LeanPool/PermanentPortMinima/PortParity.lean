/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortLaplace

/-!
# Parity of permanent minors and the two-port transfer

The exchange of a row choice with a column choice is exact over the
integers. Only terms having a repeated row or column are discarded modulo
two. The proof allows unrelated row and column labels and deletion lists.
-/

@[expose] public section
namespace PortPermanent
namespace Parity

variable {m n : Nat}

theorem even_mul (x : Int) {y : Int} (h : (2 : Int) ∣ y) :
    (2 : Int) ∣ x * y := by
  obtain ⟨t, ht⟩ := h
  exact ⟨x * t, by rw [ht, Int.mul_left_comm x 2 t]⟩

theorem even_sum {α : Type} (xs : List α) (f : α → Int)
    (h : ∀ x, x ∈ xs → (2 : Int) ∣ f x) : (2 : Int) ∣ (xs.map f).sum := by
  induction xs with
  | nil => exact ⟨0, by simp⟩
  | cons x xs ih =>
    obtain ⟨u, hu⟩ := h x (List.mem_cons_self ..)
    obtain ⟨v, hv⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    exact ⟨u + v, by rw [List.map_cons, List.sum_cons, hu, hv, Int.mul_add]⟩

/-- The two leading occurrences give identical summands. Every other
first-column choice leaves the two occurrences in the smaller problem,
up to a permutation. No freshness hypothesis on the lists is needed. -/
theorem double_row (A : Matrix m n) (i : Fin m) (rs : List (Fin m))
    (cs : List (Fin n)) : (2 : Int) ∣ permanentOn A (i :: i :: rs) cs := by
  induction cs generalizing rs with
  | nil => exact ⟨0, by simp [expand]⟩
  | cons j cs ih =>
    let f : Fin m → Int := fun k =>
      A k j * permanentOn A ((i :: i :: rs).erase k) cs
    have tail : (2 : Int) ∣ (rs.map f).sum := by
      apply even_sum
      intro k hk
      have h : k ∈ i :: rs := List.mem_cons_of_mem _ hk
      have p : ((i :: i :: rs).erase k).Perm (i :: i :: rs.erase k) :=
        (Laplace.erase_later i h).trans (List.Perm.cons i (Laplace.erase_later i hk))
      change (2 : Int) ∣ A k j * permanentOn A ((i :: i :: rs).erase k) cs
      apply even_mul (A k j)
      rw [permanentOn_perm_rows A cs p]
      exact ih (rs.erase k)
    obtain ⟨t, ht⟩ := tail
    rw [permanentOn_first_col]
    change (2 : Int) ∣ ((i :: i :: rs).map f).sum
    refine ⟨f i + t, ?_⟩
    simp only [List.map_cons, List.sum_cons]
    omega

theorem repeated_row (A : Matrix m n) (i : Fin m) (rs : List (Fin m))
    (cs : List (Fin n)) (hi : i ∈ rs) :
    (2 : Int) ∣ permanentOn A (i :: rs) cs := by
  rw [permanentOn_perm_rows A cs (List.Perm.cons i (List.perm_cons_erase hi))]
  exact double_row A i (rs.erase i) cs

theorem repeated_col (A : Matrix m n) (rs : List (Fin m)) (j : Fin n)
    (cs : List (Fin n)) (hj : j ∈ cs) :
    (2 : Int) ∣ permanentOn A rs (j :: cs) := by
  rw [permanentOn_transpose A rs (j :: cs)]
  exact repeated_row (transpose A) j cs rs hj

/-- Expand the second permanent on its first column on the left,
and the second permanent on its first row on the right. -/
theorem exchange (A : Matrix m n) (xs ys : List (Fin m)) (vs ws : List (Fin n)) :
    (vs.map fun j => permanentOn A xs (vs.erase j) * permanentOn A ys (j :: ws)).sum =
    (ys.map fun i => permanentOn A (ys.erase i) ws * permanentOn A (i :: xs) vs).sum := by
  let x : Fin n → Int := fun j => permanentOn A xs (vs.erase j)
  let y : Fin m → Int := fun i => permanentOn A (ys.erase i) ws
  calc
    _ = (vs.map fun j => x j * (ys.map fun i => y i * A i j).sum).sum := by
      apply Laplace.sum_congr
      intro j _
      apply congrArg (fun z : Int => x j * z)
      rw [permanentOn_first_col]
      apply Laplace.sum_congr
      intro i _
      exact Int.mul_comm (A i j) (y i)
    _ = (ys.map fun i => y i * (vs.map fun j => x j * A i j).sum).sum :=
      Laplace.weighted_exchange vs ys x y (fun j i => A i j)
    _ = _ := by
      apply Laplace.sum_congr
      intro i _
      apply congrArg (fun z : Int => y i * z)
      rw [expand]
      apply Laplace.sum_congr
      intro j _
      exact Int.mul_comm (x j) (A i j)

/-- The two-by-two condensation identity modulo two. Its left side has
no implicit order convention for either of the two distinguished axes. -/
theorem on_lists (A : Matrix m n) (rs : List (Fin m)) (cs : List (Fin n))
    (a b : Fin m) (u v : Fin n) :
    (2 : Int) ∣
      permanentOn A (a :: rs) (v :: cs) * permanentOn A (b :: rs) (u :: cs) +
      permanentOn A (a :: rs) (u :: cs) * permanentOn A (b :: rs) (v :: cs) -
      permanentOn A rs cs * permanentOn A (b :: a :: rs) (u :: v :: cs) := by
  let f : Fin n → Int := fun j =>
    permanentOn A (a :: rs) ((u :: v :: cs).erase j) * permanentOn A (b :: rs) (j :: cs)
  let g : Fin m → Int := fun i =>
    permanentOn A ((b :: rs).erase i) cs * permanentOn A (i :: a :: rs) (u :: v :: cs)
  have e : ((u :: v :: cs).map f).sum = ((b :: rs).map g).sum :=
    exchange A (a :: rs) (b :: rs) (u :: v :: cs) cs
  have left : (2 : Int) ∣ (cs.map f).sum := by
    apply even_sum
    intro j hj
    exact even_mul _ (repeated_col A (b :: rs) j cs hj)
  have right : (2 : Int) ∣ (rs.map g).sum := by
    apply even_sum
    intro i hi
    exact even_mul _ (repeated_row A i (a :: rs) (u :: v :: cs) (List.mem_cons_of_mem _ hi))
  have ev : ((u :: v :: cs).erase v).Perm (u :: cs) :=
    (Laplace.erase_later u (show v ∈ v :: cs from List.mem_cons_self ..)).trans
      (List.Perm.cons u (Laplace.erase_head v cs))
  have fu : f u = permanentOn A (a :: rs) (v :: cs) * permanentOn A (b :: rs) (u :: cs) :=
    congrArg (fun z : Int => z * permanentOn A (b :: rs) (u :: cs))
      (permanentOn_perm_cols A (a :: rs) (Laplace.erase_head u (v :: cs)))
  have fv : f v = permanentOn A (a :: rs) (u :: cs) * permanentOn A (b :: rs) (v :: cs) :=
    congrArg (fun z : Int => z * permanentOn A (b :: rs) (v :: cs))
      (permanentOn_perm_cols A (a :: rs) ev)
  have gb : g b = permanentOn A rs cs * permanentOn A (b :: a :: rs) (u :: v :: cs) :=
    congrArg (fun z : Int => z * permanentOn A (b :: a :: rs) (u :: v :: cs))
      (permanentOn_perm_rows A cs (Laplace.erase_head b rs))
  obtain ⟨l, hl⟩ := left
  obtain ⟨r, hr⟩ := right
  simp only [List.map_cons, List.sum_cons] at e
  rw [fu, fv, gb, hl, hr] at e
  exact ⟨r - l, by omega⟩

/-- Moving the second surviving label to the front while keeping the
deletion list in the order x, y, then the previous deletions. -/
theorem second_front (d : List (Fin n)) (x y : Fin n) (xy : x ≠ y) (hy : y ∉ d) :
    (remaining (x :: d)).Perm (y :: remaining (x :: y :: d)) := by
  have swap : (y :: x :: d).Perm (x :: y :: d) := List.Perm.swap _ _ _
  exact (remaining_cons_perm (x :: d) y (by simp [Ne.symm xy, hy])).trans
    (List.Perm.cons y (remaining_perm_of_mem_iff (fun _ => swap.mem_iff)))

/-- Each of x,y names a deleted row, and each of u,v a deleted column.
The remaining entries in dr and dc can be in arbitrary order. -/
theorem retained (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (x y : Fin m) (u v : Fin n) (xy : x ≠ y) (uv : u ≠ v)
    (hx : x ∉ dr) (hy : y ∉ dr) (hu : u ∉ dc) (hv : v ∉ dc) :
    (2 : Int) ∣
      minor A (x :: dr) (v :: dc) * minor A (y :: dr) (u :: dc) +
      minor A (x :: dr) (u :: dc) * minor A (y :: dr) (v :: dc) -
      minor A (x :: y :: dr) (u :: v :: dc) * minor A dr dc := by
  have px := remaining_cons_perm (y :: dr) x (by simp [xy, hx])
  have py := second_front dr x y xy hy
  have pu := remaining_cons_perm (v :: dc) u (by simp [uv, hu])
  have pv := second_front dc u v uv hv
  have wr := (remaining_cons_perm dr x hx).trans (List.Perm.cons x py)
  have wc := (remaining_cons_perm dc v hv).trans (List.Perm.cons v pu)
  have h := on_lists A (remaining (x :: y :: dr)) (remaining (u :: v :: dc)) y x v u
  rw [← permanentOn_perm A py pu, ← permanentOn_perm A px pv,
    ← permanentOn_perm A py pv, ← permanentOn_perm A px pu,
    ← permanentOn_perm A wr wc] at h
  exact h

/-- One vanishing diagonal factor and one vanishing factor in the last
product suffice for evenness of the crossed product. -/
theorem crossed (A : Matrix m n) (dr : List (Fin m)) (dc : List (Fin n))
    (x y : Fin m) (u v : Fin n) (xy : x ≠ y) (uv : u ≠ v)
    (hx : x ∉ dr) (hy : y ∉ dr) (hu : u ∉ dc) (hv : v ∉ dc)
    (diag : minor A (x :: dr) (u :: dc) * minor A (y :: dr) (v :: dc) = 0)
    (ends : minor A (x :: y :: dr) (u :: v :: dc) * minor A dr dc = 0) :
    (2 : Int) ∣ minor A (x :: dr) (v :: dc) * minor A (y :: dr) (u :: dc) := by
  have h := retained A dr dc x y u v xy uv hx hy hu hv
  rw [diag, ends, Int.add_zero, Int.sub_zero] at h
  exact h

theorem even_or_odd (x : Int) : (2 : Int) ∣ x ∨ ∃ k : Int, x = 2 * k + 1 := by
  by_cases h : x % 2 = 0
  · exact .inl ⟨x / 2, by omega⟩
  · exact .inr ⟨x / 2, by omega⟩

theorem factor_even {x y : Int} (h : (2 : Int) ∣ x * y) :
    (2 : Int) ∣ x ∨ (2 : Int) ∣ y := by
  rcases even_or_odd x with hx | ⟨a, ha⟩
  · exact .inl hx
  rcases even_or_odd y with hy | ⟨b, hb⟩
  · exact .inr hy
  obtain ⟨t, ht⟩ := h
  rw [ha, hb, Int.add_mul, Int.one_mul, Int.mul_assoc 2 a] at ht
  exfalso
  omega

theorem same_even {x : Int} (h : (2 : Int) ∣ x * x) : (2 : Int) ∣ x :=
  (factor_even h).elim (fun e => e) (fun e => e)

/-- The two crossed values are arbitrary integers. Only a single diagonal
zero and the interior zero are used. -/
theorem unequal_product {A : Matrix n n} {a b : Fin n} {c d : Int}
    (ab : a ≠ b) (first : single A a a = 0) (inside : minor A [a,b] [a,b] = 0)
    (forward : single A a b = c) (backward : single A b a = d) :
    (2 : Int) ∣ c * d := by
  have diag : minor A [a] [a] * minor A [b] [b] = 0 :=
    (congrArg (fun z : Int => z * minor A [b] [b]) first).trans (by rw [Int.zero_mul])
  have ends : minor A [a,b] [a,b] * minor A [] [] = 0 := by
    rw [inside, Int.zero_mul]
  have h := crossed A [] [] a b a b ab ab (by simp) (by simp) (by simp) (by simp) diag ends
  change (2 : Int) ∣ single A a b * single A b a at h
  rw [forward, backward] at h
  exact h

theorem unequal_alternative {A : Matrix n n} {a b : Fin n} {c d : Int}
    (ab : a ≠ b) (first : single A a a = 0) (inside : minor A [a,b] [a,b] = 0)
    (forward : single A a b = c) (backward : single A b a = d) :
    (2 : Int) ∣ c ∨ (2 : Int) ∣ d :=
  factor_even (unequal_product ab first inside forward backward)

/-! Sharpness for unequal transfers. The following four-row construction
is separate from the parity proof and uses symbolic Laplace expansions. -/

namespace Sharp

theorem sum_nil : ([] : List Int).sum = 0 := rfl

theorem one (A : Matrix m n) (x : Fin m) (u : Fin n) :
    permanentOn A [x] [u] = A x u := by
  rw [permanentOn_corner]
  simp only [empty, List.map_nil, sum_nil, Int.mul_one, Int.add_zero]

theorem two (A : Matrix m n) (x y : Fin m) (u v : Fin n) :
    permanentOn A [x,y] [u,v] = A x u * A y v + A x v * A y u := by
  have p := permanentOn_perm_cols A [y] (List.Perm.cons u (Laplace.erase_head v []))
  rw [permanentOn_corner, List.map_cons, List.sum_cons, p]
  simp only [one, List.map_nil, sum_nil, Int.add_zero]

/-- The three-by-three permanent expanded along its first row. -/
def eval3 (a b c d e f g h i : Int) : Int :=
  a * (e * i + f * h) + (b * (d * i + f * g) + c * (d * h + e * g))

theorem three (A : Matrix m n) (x y z : Fin m) (u v w : Fin n) :
    permanentOn A [x,y,z] [u,v,w] =
      eval3 (A x u) (A x v) (A x w) (A y u) (A y v) (A y w) (A z u) (A z v) (A z w) := by
  have pv := permanentOn_perm_cols A [y,z] (List.Perm.cons u (Laplace.erase_head v [w]))
  have tail : ([v,w].erase w).Perm [v] :=
    (Laplace.erase_later v (show w ∈ [w] from List.mem_cons_self ..)).trans
      (List.Perm.cons v (Laplace.erase_head w []))
  have pw := permanentOn_perm_cols A [y,z] (List.Perm.cons u tail)
  rw [permanentOn_corner, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons,
    pv, pw]
  simp only [eval3, two, List.map_nil, sum_nil, Int.add_zero]

/-- A four-by-four matrix with crossed transfers p and twice q. -/
def example4 (p q : Int) : Matrix 4 4 := fun i =>
  match i.val with
  | 0 => row4 0 q q q
  | 1 => row4 1 1 1 1
  | 2 => row4 0 1 (-1) 1
  | _ => fun j => if j = (1 : Fin 4) then -p else 0

/-- The four vanishing permanents with two separately prescribed crossed transfers. -/
structure Responses (A : Matrix 4 4) (c d : Int) : Prop where
  /-- The permanent of the whole matrix is zero. -/
  whole : permanent A = 0
  /-- Deleting the row and column of the left port gives zero permanent. -/
  first : single A left left = 0
  /-- Deleting the row and column of the right port gives zero permanent. -/
  second : single A right right = 0
  /-- Deleting both port rows and both port columns gives zero permanent. -/
  inside : minor A [left,right] [left,right] = 0
  /-- Deleting the left row and the right column gives permanent c. -/
  forward : single A left right = c
  /-- Deleting the right row and the left column gives permanent d. -/
  backward : single A right left = d

theorem Responses.dual {A : Matrix 4 4} {c d : Int} (h : Responses A c d) :
    Responses (transpose A) d c := by
  refine ⟨?_, (minor_transpose A [left] [left]).symm.trans h.first,
    (minor_transpose A [right] [right]).symm.trans h.second,
    (minor_transpose A [left,right] [left,right]).symm.trans h.inside,
    (minor_transpose A [right] [left]).symm.trans h.backward,
    (minor_transpose A [left] [right]).symm.trans h.forward⟩
  rw [← minor_nil, ← minor_transpose A [] [], minor_nil]
  exact h.whole

theorem retained_one : (remaining [(1 : Fin 4)]).Perm [0,2,3] := by
  have p := remaining_cons_perm [] left (by simp)
  rw [retained_left] at p
  have q := remaining_cons_perm [] (1 : Fin 4) (by simp)
  have swap : ([left,1,2,3] : List (Fin 4)).Perm [1,0,2,3] := List.Perm.swap _ _ _
  exact ((q.symm.trans p).trans swap).cons_inv

theorem realize (p q : Int) : Responses (example4 p q) p (2 * q) := by
  constructor
  · have off : ∀ k, k ≠ (1 : Fin 4) → example4 p q right k = 0 := by
      intro k ne
      change (if k = (1 : Fin 4) then -p else 0) = 0
      rw [ite_eq_right ne]
    have rem : single (example4 p q) right 1 = 0 := by
      rw [single, minor, retained_right,
        permanentOn_perm_cols (example4 p q) [0,1,2] retained_one, three]
      change eval3 0 q q 1 1 1 0 (-1) 1 = 0
      simp [eval3] <;> omega
    rw [permanent_single_row (example4 p q) right 1 off, rem, Int.mul_zero]
  · rw [single, minor, retained_left, three]
    change eval3 1 1 1 1 (-1) 1 (-p) 0 0 = 0
    simp [eval3] <;> omega
  · rw [single, minor, retained_right, three]
    change eval3 0 q q 1 1 1 0 1 (-1) = 0
    simp [eval3] <;> omega
  · rw [minor, retained_both, two]
    change (1 : Int) * (-1) + 1 * 1 = 0
    omega
  · rw [single, minor, retained_left, retained_right, three]
    change eval3 1 1 1 0 1 (-1) 0 (-p) 0 = p
    simp [eval3] <;> omega
  · rw [single, minor, retained_right, retained_left, three]
    change eval3 q q q 1 1 1 1 (-1) 1 = 2 * q
    simp [eval3] <;> omega

/-- At the fixed outside labels of order four, both crossed values
are prescribed independently. The zero transfer is allowed here. -/
theorem possible (c d : Int) :
    (∃ A : Matrix 4 4, Responses A c d) ↔ (2 : Int) ∣ c * d := by
  constructor
  · rintro ⟨A, h⟩
    exact unequal_product (show left ≠ right by
      intro eq
      have ne := congrArg Fin.val eq
      change 0 = 3 at ne
      omega) h.first h.inside h.forward h.backward
  · intro h
    rcases factor_even h with ⟨k, hk⟩ | ⟨k, hk⟩
    · rw [hk]
      exact ⟨transpose (example4 d k), (realize d k).dual⟩
    · rw [hk]
      exact ⟨example4 c k, realize c k⟩

end Sharp

end Parity

/-- In any order a common transfer of an integer two-port matrix is even. -/
theorem Port.even {n : Nat} {A : Matrix n n} {a b : Fin n} {c : Int}
    (p : Port A a b c) : (2 : Int) ∣ c :=
  Parity.same_even (Parity.unequal_product p.distinct p.first p.interior p.forward p.backward)

end PortPermanent
end
