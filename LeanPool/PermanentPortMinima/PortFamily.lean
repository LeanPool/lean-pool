/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.PermanentPortMinima.PortPermanent

/-!
# Integer transfer values at the least possible order

Every nonzero even integer occurs on four vertices with ten nonzero
entries. The two variable entries are the only possible large ones.
The order obstruction is independent of the chosen port labels.
-/

@[expose] public section
namespace PortFamily
open PortPermanent

variable {m n : Nat}

/-- These are just facts about erasing column labels. No matrix value
or permanent occurs in the hypotheses of these expansion formulas. -/
abbrev TwoCols (a b : Fin n) : Prop :=
  [a,b].erase a = [b] ∧ [a,b].erase b = [a] ∧
  [a].erase a = [] ∧ [b].erase b = []

/-- The erasure identities for a triple of column labels and each of its pairs. -/
abbrev ThreeCols (a b c : Fin n) : Prop :=
  [a,b,c].erase a = [b,c] ∧ [a,b,c].erase b = [a,c] ∧
  [a,b,c].erase c = [a,b] ∧ TwoCols b c ∧ TwoCols a c ∧ TwoCols a b

/-- The permanent of a two-by-two matrix given in row order. -/
def p2 (a b c d : Int) : Int := a * d + b * c

/-- The permanent of a three-by-three matrix given in row order. -/
def p3 (a b c d e f g h i : Int) : Int :=
  a * p2 e f h i + (b * p2 d f g i + c * p2 d e g h)

theorem sum_empty : ([] : List Int).sum = 0 := rfl

theorem one (A : Matrix m n) (i : Fin m) (a : Fin n)
    (erase : [a].erase a = []) : permanentOn A [i] [a] = A i a := by
  rw [expand]
  simp only [List.map_cons, List.map_nil, List.sum_cons, sum_empty, erase,
    PortPermanent.empty, Int.mul_one, Int.add_zero]

theorem two (A : Matrix m n) (i j : Fin m) (a b : Fin n) (ok : TwoCols a b) :
    permanentOn A [i,j] [a,b] = p2 (A i a) (A i b) (A j a) (A j b) := by
  obtain ⟨ea, eb, sa, sb⟩ := ok
  rw [expand]
  simp only [List.map_cons, List.map_nil, List.sum_cons, sum_empty, ea, eb,
    one A j a sa, one A j b sb, Int.add_zero, p2]

theorem three (A : Matrix m n) (i j k : Fin m) (a b c : Fin n)
    (ok : ThreeCols a b c) :
    permanentOn A [i,j,k] [a,b,c] =
      p3 (A i a) (A i b) (A i c) (A j a) (A j b) (A j c)
         (A k a) (A k b) (A k c) := by
  obtain ⟨ea, eb, ec, bc, ac, ab⟩ := ok
  rw [expand]
  simp only [List.map_cons, List.map_nil, List.sum_cons, sum_empty, ea, eb, ec,
    two A j k b c bc, two A j k a c ac, two A j k a b ab, Int.add_zero, p3]

/-- Either order of two distinct retained labels. -/
abbrev ListsTwo (i j : Fin n) (xs : List (Fin n)) : Prop :=
  (xs = [i,j] ∧ TwoCols i j) ∨ (xs = [j,i] ∧ TwoCols j i)

theorem two_unordered (A : Matrix m n) {i j : Fin m} {a b : Fin n}
    {rs : List (Fin m)} {cs : List (Fin n)}
    (rows : ListsTwo i j rs) (cols : ListsTwo a b cs) :
    permanentOn A rs cs = p2 (A i a) (A i b) (A j a) (A j b) := by
  rcases rows with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · rcases cols with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · exact two A i j a b h
    · rw [two A i j b a h]
      exact Int.add_comm _ _
  · rcases cols with ⟨rfl, h⟩ | ⟨rfl, h⟩
    · rw [two A j i a b h]
      unfold p2
      rw [Int.mul_comm (A j a) (A i b), Int.mul_comm (A j b) (A i a)]
      exact Int.add_comm _ _
    · rw [two A j i b a h]
      unfold p2
      rw [Int.mul_comm (A j b) (A i a), Int.mul_comm (A j a) (A i b)]

/-- Finite statements only about the order of the labels. -/
theorem two_labels : ∀ a b : Fin 2, a ≠ b → remaining [a,b] = [] := by decide

theorem three_labels : ∀ a b : Fin 3, a ≠ b → ∃ u : Fin 3,
    remaining [a,b] = [u] ∧ [u].erase u = [] ∧
    ListsTwo b u (remaining [a]) ∧ ListsTwo a u (remaining [b]) := by decide

theorem no_two (A : Matrix 2 2) (a b : Fin 2) (c : Int) : ¬ Port A a b c := by
  intro h
  have inside := h.interior
  simp only [minor, two_labels a b h.distinct, PortPermanent.empty] at inside
  omega

/-- The two products on opposite corners of a rank-one table agree. -/
theorem cross_product (x y z t : Int) :
    (x * y) * (z * t) = (x * t) * (z * y) := by
  rw [Int.mul_comm z y, Int.mul_comm z t, ← Int.mul_assoc (x * y) t z, Int.mul_assoc x y t,
    Int.mul_comm y t, ← Int.mul_assoc x t y, Int.mul_assoc (x * t) y z]

/-- In order three the single remaining interior entry is zero. Hence
the product of the two cross transfers equals the product on the diagonal. -/
theorem three_identity (A : Matrix 3 3) (a b : Fin 3) (ne : a ≠ b)
    (inside : minor A [a,b] [a,b] = 0) :
    single A a b * single A b a = single A a a * single A b b := by
  obtain ⟨u, er, su, ra, rb⟩ := three_labels a b ne
  have zero : A u u = 0 := by
    simp only [minor, er, one A u u su] at inside
    exact inside
  unfold single minor
  rw [two_unordered A ra rb, two_unordered A rb ra,
      two_unordered A ra ra, two_unordered A rb rb]
  simp only [p2, zero, Int.mul_zero, Int.zero_add]
  exact cross_product (A b u) (A u a) (A a u) (A u b)

theorem no_three (A : Matrix 3 3) (a b : Fin 3) (c : Int) : ¬ Port A a b c := by
  intro h
  have eq := three_identity A a b h.distinct h.interior
  rw [h.forward, h.backward, h.first, h.second, Int.zero_mul] at eq
  have pos : 0 < c * c := by
    by_cases hc : 0 < c
    · exact Int.mul_pos hc hc
    · have ne := h.nonzero
      have neg : c < 0 := by omega
      exact Int.mul_pos_of_neg_of_neg neg neg
  omega

theorem order_bound (A : Matrix n n) (a b : Fin n) (c : Int) (h : Port A a b c) :
    4 ≤ n := by
  have low : 2 ≤ n := by
    by_cases small : n < 2
    · exact False.elim (h.distinct (Fin.ext (by omega)))
    · omega
  have cases_n : n = 2 ∨ n = 3 ∨ 4 ≤ n := by omega
  rcases cases_n with e | e | boundN
  · subst n
    exact False.elim (no_two A a b c h)
  · subst n
    exact False.elim (no_three A a b c h)
  · exact boundN

/-- Scale the two outside columns of the signed unit-weight matrix.
Each of these columns has precisely one variable entry. -/
def family (k : Int) : Matrix 4 4 := fun i =>
  match i.val with
  | 0 => row4 0 1 (-1) 0
  | 1 => row4 k (-1) 1 0
  | 2 => row4 0 1 1 k
  | _ => row4 0 1 1 0

theorem at_one : family 1 = star := rfl

theorem full_labels : List.finRange 4 = [0,1,2,3] := by decide

theorem cofactor_first (k : Int) :
    permanentOn (family k) [1,2,3] [0,2,3] = k * k := by
  rw [three (family k) 1 2 3 0 2 3 (by decide)]
  change p3 k 1 0 0 1 k 0 1 0 = k * k
  simp [p3, p2]

theorem cofactor_second (k : Int) :
    permanentOn (family k) [1,2,3] [0,1,3] = k * k := by
  rw [three (family k) 1 2 3 0 1 3 (by decide)]
  change p3 k (-1) 0 0 1 k 0 1 0 = k * k
  simp [p3, p2]

theorem whole (k : Int) : permanent (family k) = 0 := by
  have a : family k 0 0 = 0 := rfl
  have b : family k 0 1 = 1 := rfl
  have c : family k 0 2 = -1 := rfl
  have d : family k 0 3 = 0 := rfl
  have e : ([0,1,2,3] : List (Fin 4)).erase 1 = [0,2,3] := by decide
  have f : ([0,1,2,3] : List (Fin 4)).erase 2 = [0,1,3] := by decide
  simp only [permanent, full_labels]
  rw [expand]
  simp only [List.map_cons, List.map_nil, List.sum_cons, sum_empty,
    a, b, c, d, e, f, cofactor_first, cofactor_second,
    Int.zero_mul, Int.one_mul, Int.add_zero, Int.zero_add]
  omega

theorem diagonal_left (k : Int) : single (family k) left left = 0 := by
  simp only [single, minor, retained_left]
  rw [three (family k) 1 2 3 1 2 3 (by decide)]
  change p3 (-1) 1 0 1 1 k 1 1 0 = 0
  simp [p3, p2] <;> omega

theorem diagonal_right (k : Int) : single (family k) right right = 0 := by
  simp only [single, minor, retained_right]
  rw [three (family k) 0 1 2 0 1 2 (by decide)]
  change p3 0 1 (-1) k (-1) 1 0 1 1 = 0
  simp [p3, p2] <;> omega

theorem core (k : Int) : minor (family k) [left,right] [left,right] = 0 := by
  simp only [minor, retained_both]
  rw [two (family k) 1 2 1 2 (by decide)]
  change p2 (-1) 1 1 1 = 0
  decide

theorem from_left (k : Int) : single (family k) left right = 2 * k := by
  simp only [single, minor, retained_left, retained_right]
  rw [three (family k) 1 2 3 0 1 2 (by decide)]
  change p3 k (-1) 1 0 1 1 0 1 1 = 2 * k
  simp [p3, p2] <;> omega

theorem from_right (k : Int) : single (family k) right left = 2 * k := by
  simp only [single, minor, retained_left, retained_right]
  rw [three (family k) 0 1 2 1 2 3 (by decide)]
  change p3 1 (-1) 0 (-1) 1 0 1 1 k = 2 * k
  simp [p3, p2] <;> omega

theorem family_port (k : Int) (ne : k ≠ 0) : Port (family k) left right (2 * k) :=
  ⟨by decide, whole k, diagonal_left k, diagonal_right k, core k,
    from_left k, from_right k, by omega⟩

theorem family_iff (k c : Int) :
    Port (family k) left right c ↔ k ≠ 0 ∧ c = 2 * k := by
  constructor
  · intro h
    have eq := h.forward.symm.trans (from_left k)
    have nz := h.nonzero
    exact ⟨by omega, eq⟩
  · rintro ⟨ne, rfl⟩
    exact family_port k ne

/-- Row-major entries. Only positions (1,0) and (2,3) vary with k. -/
theorem values (k : Int) : entries (family k) =
    [0,1,-1,0, k,-1,1,0, 0,1,1,k, 0,1,1,0] := by
  unfold entries
  rw [full_labels] <;> rfl

theorem nonzero_count (k : Int) (ne : k ≠ 0) : nonzeroCount (family k) = 10 := by
  rw [nonzeroCount, countWhere, values]
  simp [ne]

theorem large_count (k : Int) :
    largeCount (family k) = if 1 < k.natAbs then 2 else 0 := by
  rw [largeCount, countWhere, values]
  by_cases big : 1 < k.natAbs <;> simp [big]

theorem exactly_two (k : Int) : largeCount (family k) = 2 ↔ 1 < k.natAbs := by
  rw [large_count]
  by_cases big : 1 < k.natAbs <;> simp [big]

theorem realize_even (k : Int) (ne : k ≠ 0) :
    ∃ A : Matrix 4 4, Port A left right (2 * k) ∧ nonzeroCount A = 10 ∧
      largeCount A = (if 1 < k.natAbs then 2 else 0) :=
  ⟨family k, family_port k ne, nonzero_count k ne, large_count k⟩

/-- The concrete printed matrix, with its original support. -/
def printed : Matrix 4 4 := fun i =>
  match i.val with
  | 0 => row4 0 1 (-1) (-1)
  | 1 => row4 1 (-1) 1 1
  | 2 => row4 0 1 1 2
  | _ => row4 0 1 3 0

theorem printed_port : Port printed left right 4 :=
  ⟨by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

/-- Both transfer four. Their numbers of nonzero entries differ. -/
theorem four_boundary :
    (Port printed left right 4 ∧ nonzeroCount printed = 12 ∧ largeCount printed = 2) ∧
    (Port (family 2) left right 4 ∧ nonzeroCount (family 2) = 10 ∧
      largeCount (family 2) = 2) :=
  ⟨⟨printed_port, by decide, by decide⟩,
    ⟨family_port 2 (by decide), nonzero_count 2 (by decide), (exactly_two 2).mpr (by decide)⟩⟩

/-! ## The sharp large-entry bound for common values outside [-2,2] -/

/-- After deleting one row and one column of the port pair, expand
through the two interior vertices with rows (a,b) and (d,e). -/
def link (a b d e x y l m : Int) : Int :=
  x * (e * l + b * m) + y * (d * l + a * m)

/-- The interior, one diagonal and two crossed equations used in the four-row bound. -/
structure Channels (a b d e x y z w l m n o c : Int) : Prop where
  /-- The permanent of the two-by-two interior block is zero. -/
  detFree : a * e + b * d = 0
  /-- The first port row and first port column give a zero response. -/
  diag : link a b d e x y l m = 0
  /-- The first port row and second port column give the common transfer. -/
  outward : link a b d e x y n o = c
  /-- The second port row and first port column give the common transfer. -/
  inward : link a b d e z w l m = c
  /-- The common transfer is nonzero. -/
  nz : c ≠ 0

theorem channels {A : Matrix 4 4} {c : Int} (p : Port A left right c) :
    Channels (A 1 1) (A 1 2) (A 2 1) (A 2 2) (A 0 1) (A 0 2) (A 3 1) (A 3 2)
      (A 1 0) (A 2 0) (A 1 3) (A 2 3) c := by
  have h := p.interior
  simp only [minor, retained_both] at h
  rw [two A 1 2 1 2 (by decide), p2] at h
  refine ⟨h, ?_, ?_, ?_, p.nonzero⟩
  · have q := p.second
    simp only [single, minor, retained_right] at q
    rw [three A 0 1 2 0 1 2 (by decide)] at q
    have t := congrArg (fun z => A 0 0 * z) h
    simp only [p3, p2, link, Int.zero_mul, Int.mul_add,
      Int.mul_left_comm, Int.mul_comm] at q t ⊢
    omega
  · have q := p.backward
    simp only [single, minor, retained_left, retained_right] at q
    rw [three A 0 1 2 1 2 3 (by decide)] at q
    have t := congrArg (fun z => A 0 3 * z) h
    simp only [p3, p2, link, Int.zero_mul, Int.mul_add, Int.add_mul,
      Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] at q t ⊢
    omega
  · have q := p.forward
    simp only [single, minor, retained_left, retained_right] at q
    rw [three A 1 2 3 0 1 2 (by decide)] at q
    have t := congrArg (fun z => A 3 0 * z) h
    simp only [p3, p2, link, Int.zero_mul, Int.mul_add, Int.add_mul,
      Int.mul_assoc, Int.mul_comm] at q t ⊢
    omega

theorem zero_product {x y : Int} (h : x * y = 0) : x = 0 ∨ y = 0 := by
  by_cases hx : x = 0
  · exact .inl hx
  by_cases hy : y = 0
  · exact .inr hy
  by_cases px : 0 < x
  · by_cases py : 0 < y
    · have pos := Int.mul_pos px py
      omega
    · have pos := Int.mul_pos px (show 0 < -y by omega)
      rw [Int.mul_neg, h] at pos
      omega
  · by_cases py : 0 < y
    · have pos := Int.mul_pos (show 0 < -x by omega) py
      rw [Int.neg_mul, h] at pos
      omega
    · have pos := Int.mul_pos_of_neg_of_neg (show x < 0 by omega) (show y < 0 by omega)
      omega

theorem singular (a b d e x y z w l m n o : Int)
    (ae : a * e = 0) (bd : b * d = 0) :
    link a b d e x y n o * link a b d e z w l m =
    link a b d e x y l m * link a b d e z w n o := by
  rcases zero_product ae with ha | he <;> rcases zero_product bd with hb | hd
  · subst a; subst b
    simp only [link, Int.mul_zero, Int.add_zero,
      Int.mul_add, Int.mul_left_comm, Int.mul_comm] <;> omega
  · subst a; subst d
    simp only [link, Int.mul_zero, Int.add_zero,
      Int.mul_add, Int.mul_left_comm, Int.mul_comm] <;> omega
  · subst e; subst b
    simp only [link, Int.mul_zero, Int.add_zero, Int.zero_add,
      Int.mul_add, Int.mul_left_comm, Int.mul_comm] <;> omega
  · subst e; subst d
    simp only [link, Int.mul_zero, Int.zero_add,
      Int.mul_add, Int.mul_left_comm, Int.mul_comm] <;> omega

theorem Channels.products {a b d e x y z w l m n o c : Int}
    (p : Channels a b d e x y z w l m n o c) : a * e ≠ 0 ∧ b * d ≠ 0 := by
  have sum := p.detFree
  have ae : a * e ≠ 0 := by
    intro he
    have hf : b * d = 0 := by omega
    have eq := singular a b d e x y z w l m n o he hf
    rw [p.outward, p.inward, p.diag, Int.zero_mul] at eq
    exact p.nz ((zero_product eq).elim id id)
  exact ⟨ae, by omega⟩

/-- The indicator that the absolute value of an entry exceeds one. -/
def big (x : Int) : Nat := if 1 < x.natAbs then 1 else 0
/-- An integer is small if it lies between minus one and one inclusive. -/
def Small (x : Int) : Prop := -1 ≤ x ∧ x ≤ 1

theorem small_of_flag {x : Int} (h : big x = 0) : Small x := by
  unfold Small
  cases x with
  | ofNat k =>
    change (-1 : Int) ≤ (k : Int) ∧ (k : Int) ≤ 1
    change (if 1 < k then 1 else 0 : Nat) = 0 at h
    split at h <;> omega
  | negSucc k =>
    change (-1 : Int) ≤ -((k : Int) + 1) ∧ -((k : Int) + 1) ≤ 1
    change (if 1 < k + 1 then 1 else 0 : Nat) = 0 at h
    split at h <;> omega

theorem Small.mul {x y : Int} (hx : Small x) (hy : Small y) : Small (x * y) := by
  unfold Small at *
  have cases_x : x = -1 ∨ x = 0 ∨ x = 1 := by omega
  rcases cases_x with h | h | h <;> rw [h] <;> omega

theorem small_pair {x y : Int} (nz : x * y ≠ 0) (bd : Small (x * y))
    (size : big x + big y ≤ 1) : Small x ∧ Small y := by
  have nx : x ≠ 0 := fun eq => nz (by rw [eq, Int.zero_mul])
  have ny : y ≠ 0 := fun eq => nz (by rw [eq, Int.mul_zero])
  have clear : big x = 0 ∨ big y = 0 := by omega
  rcases clear with e | e
  · have s := small_of_flag e
    unfold Small at *
    have sign : x = -1 ∨ x = 1 := by omega
    rcases sign with h | h <;> rw [h] at bd <;> omega
  · have s := small_of_flag e
    unfold Small at *
    have sign : y = -1 ∨ y = 1 := by omega
    rcases sign with h | h <;> rw [h] at bd <;> omega

theorem Channels.small_core {a b d e x y z w l m n o c : Int}
    (p : Channels a b d e x y z w l m n o c)
    (size : big a + big b + big d + big e ≤ 1) :
    Small a ∧ Small b ∧ Small d ∧ Small e := by
  obtain ⟨ae, bd⟩ := p.products
  have sum := p.detFree
  have clean : (big a = 0 ∧ big e = 0) ∨ (big b = 0 ∧ big d = 0) := by omega
  rcases clean with ⟨ha,he⟩ | ⟨hb,hd⟩
  · have sa := small_of_flag ha
    have se := small_of_flag he
    have sae := sa.mul se
    have sbd : Small (b * d) := by unfold Small at sae ⊢; omega
    obtain ⟨sb, sd⟩ := small_pair bd sbd (by omega)
    exact ⟨sa, sb, sd, se⟩
  · have sb := small_of_flag hb
    have sd := small_of_flag hd
    have sbd := sb.mul sd
    have sae : Small (a * e) := by unfold Small at sbd ⊢; omega
    obtain ⟨sa, se⟩ := small_pair ae sae (by omega)
    exact ⟨sa, sb, sd, se⟩

/-- Four signed unit terms with cancelling opposite products cannot
have a sum of magnitude three or four. -/
theorem four_terms {u v s t : Int}
    (hu : Small u) (hv : Small v) (hs : Small s) (ht : Small t)
    (cancel : u * t + v * s = 0) :
    -2 ≤ u + v + s + t ∧ u + v + s + t ≤ 2 := by
  unfold Small at *
  constructor
  · by_cases bad : u + v + s + t < -2
    · have both : (u < 0 ∧ t < 0) ∨ (v < 0 ∧ s < 0) := by omega
      rcases both with ⟨h, k⟩ | ⟨h, k⟩
      · have pos := Int.mul_pos_of_neg_of_neg h k
        have rest := Int.mul_nonneg_of_nonpos_of_nonpos
          (show v ≤ 0 by omega) (show s ≤ 0 by omega)
        omega
      · have pos := Int.mul_pos_of_neg_of_neg h k
        have rest := Int.mul_nonneg_of_nonpos_of_nonpos
          (show u ≤ 0 by omega) (show t ≤ 0 by omega)
        omega
    · omega
  · by_cases bad : 2 < u + v + s + t
    · have both : (0 < u ∧ 0 < t) ∨ (0 < v ∧ 0 < s) := by omega
      rcases both with ⟨h, k⟩ | ⟨h, k⟩
      · have pos := Int.mul_pos h k
        have rest := Int.mul_nonneg (show 0 ≤ v by omega) (show 0 ≤ s by omega)
        omega
      · have pos := Int.mul_pos h k
        have rest := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ t by omega)
        omega
    · omega

theorem link_bound {a b d e x y l m : Int}
    (cancel : a * e + b * d = 0)
    (ha : Small a) (hb : Small b) (hd : Small d) (he : Small e)
    (hx : Small x) (hy : Small y) (hl : Small l) (hm : Small m) :
    -2 ≤ link a b d e x y l m ∧ link a b d e x y l m ≤ 2 := by
  have eq : (x * (e * l)) * (y * (a * m)) + (x * (b * m)) * (y * (d * l)) = 0 := by
    calc
      _ = (a * e + b * d) * (x * y * l * m) := by
        rw [Int.add_mul]
        simp only [Int.mul_left_comm, Int.mul_comm]
      _ = 0 := by rw [cancel, Int.zero_mul]
  have bound := four_terms (hx.mul (he.mul hl)) (hx.mul (hb.mul hm))
    (hy.mul (hd.mul hl)) (hy.mul (ha.mul hm)) eq
  simp only [link, Int.mul_add]
  omega

/-- A lower bound on the count that omits the four port-to-port entries. -/
theorem count_outside_ports (A : Matrix 4 4) :
    big (A 1 1) + big (A 1 2) + big (A 2 1) + big (A 2 2) +
    big (A 0 1) + big (A 0 2) + big (A 3 1) + big (A 3 2) +
    big (A 1 0) + big (A 2 0) + big (A 1 3) + big (A 2 3) ≤ largeCount A := by
  have step (x : Int) (xs : List Int) :
      ((x :: xs).filter fun z => decide (1 < z.natAbs)).length =
      big x + (xs.filter fun z => decide (1 < z.natAbs)).length := by
    by_cases h : 1 < x.natAbs <;> simp [big, h] <;> omega
  have all : entries A =
      [A 0 0, A 0 1, A 0 2, A 0 3, A 1 0, A 1 1, A 1 2, A 1 3,
       A 2 0, A 2 1, A 2 2, A 2 3, A 3 0, A 3 1, A 3 2, A 3 3] := by
    unfold entries
    rw [full_labels] <;> rfl
  rw [largeCount, countWhere, all]
  simp only [step]
  omega

theorem Channels.bound {a b d e x y z w l m n o c : Int}
    (p : Channels a b d e x y z w l m n o c)
    (h : big a + big b + big d + big e + big x + big y + big z + big w +
      big l + big m + big n + big o ≤ 1) : -2 ≤ c ∧ c ≤ 2 := by
  obtain ⟨ha,hb,hd,he⟩ := p.small_core (by omega)
  have clean :
      (big x = 0 ∧ big y = 0 ∧ big n = 0 ∧ big o = 0) ∨
      (big z = 0 ∧ big w = 0 ∧ big l = 0 ∧ big m = 0) := by omega
  rcases clean with ⟨hx,hy,hn,ho⟩ | ⟨hz,hw,hl,hm⟩
  · rw [← p.outward]
    exact link_bound p.detFree ha hb hd he (small_of_flag hx) (small_of_flag hy)
      (small_of_flag hn) (small_of_flag ho)
  · rw [← p.inward]
    exact link_bound p.detFree ha hb hd he (small_of_flag hz) (small_of_flag hw)
      (small_of_flag hl) (small_of_flag hm)

theorem transfer_bound {A : Matrix 4 4} {c : Int}
    (p : Port A left right c) (h : largeCount A ≤ 1) : -2 ≤ c ∧ c ≤ 2 :=
  (channels p).bound (Nat.le_trans (count_outside_ports A) h)

theorem two_required {A : Matrix 4 4} {c : Int}
    (p : Port A left right c) (outside : c < -2 ∨ 2 < c) :
    2 ≤ largeCount A := by
  by_cases h : largeCount A ≤ 1
  · have bound := transfer_bound p h
    omega
  · omega

theorem four_minimum :
    (∀ A : Matrix 4 4, Port A left right 4 → 2 ≤ largeCount A) ∧
    (∃ A : Matrix 4 4, Port A left right 4 ∧ nonzeroCount A = 10 ∧ largeCount A = 2) :=
  ⟨fun _ h => two_required h (by decide), ⟨family 2, four_boundary.2⟩⟩

/-- For each nonzero k the sparse witness minimizes the number of large
entries among all four-by-four matrices with these two port labels. -/
theorem minimum_even (k : Int) (ne : k ≠ 0) :
    Port (family k) left right (2 * k) ∧ nonzeroCount (family k) = 10 ∧
    largeCount (family k) = (if 1 < k.natAbs then 2 else 0) ∧
    ∀ A : Matrix 4 4, Port A left right (2 * k) → largeCount (family k) ≤ largeCount A := by
  refine ⟨family_port k ne, nonzero_count k ne, large_count k, ?_⟩
  intro A p
  rw [large_count]
  by_cases test : 1 < k.natAbs
  · rw [ite_eq_left test]
    apply two_required p
    by_cases small : -1 ≤ k ∧ k ≤ 1
    · have sign : k = -1 ∨ k = 1 := by omega
      have zero : big k = 0 := by
        rcases sign with h | h <;> rw [h] <;> decide
      unfold big at zero
      rw [ite_eq_left test] at zero
      omega
    · omega
  · rw [ite_eq_right test]
    exact Nat.zero_le _

end PortFamily
end
