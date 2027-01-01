/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureExample

/-!
# Signed joins on integer arrays

An array assigns an integer to every bag, including forbidden states.
Support and rank conditions are imposed on its nonzero coefficients.
The double sum below is defined independently of a presentation by
leaves. No support assumption is needed to compare the two evaluations.
-/

@[expose] public section
namespace ClosureArrays
open ClosureExample

variable {n : Nat}

/-- An integer coefficient for every bag of length n, including illegal bags. -/
abbrev Table (n : Nat) := Bag n → Int

/-- Every bag with nonzero coefficient avoids both words 1 and 6. -/
def Clean (f : Table n) : Prop := ∀ x, f x ≠ 0 → legal x = true
/-- Every bag with nonzero coefficient has exactly d sites with the A bit set. -/
def Ranked (d : Nat) (f : Table n) : Prop := ∀ x, f x ≠ 0 → sizeA x = d
/-- The table of net coefficients of a finite addition tree. -/
def value (p : Poly n) : Table n := fun x => coeff x p
/-- The Boolean test for equality of two bags at every site. -/
def hit (x y : Bag n) := every (fun i => x i == y i)
/-- The table with coefficient w at x and zero elsewhere. -/
def point (w : Int) (x : Bag n) : Table n := fun y => if hit x y then w else 0
/-- Pointwise addition of integer tables on bags. -/
def plus (f g : Table n) : Table n := fun x => f x + g x
/-- The table with zero coefficient at every bag of length n. -/
def nullTable (n : Nat) : Table n := fun _ => 0

theorem hit_iff (x y : Bag n) : hit x y = true ↔ x = y := by
  rw [hit, every_iff]
  constructor
  · intro h
    exact funext fun i => by simpa using h i
  · rintro rfl i
    simp

theorem point_here (w : Int) (x : Bag n) : point w x x = w := by
  rw [point, ite_eq_left ((hit_iff x x).mpr rfl)]

theorem point_away (w : Int) {x y : Bag n} (h : x ≠ y) : point w x y = 0 := by
  rw [point, ite_eq_right (fun e => h ((hit_iff x y).mp e))]

theorem value_add (p q : Poly n) : value (.add p q) = plus (value p) (value q) := rfl
theorem value_zero : value (.atom (.zero : Term n)) = nullTable n := rfl
theorem value_basis (w : Int) (x : Bag n) : value (.atom (.basis w x)) = point w x := rfl

/-! ## An explicit enumeration, including the empty bag -/

/-- The bag obtained by placing word a before all the sites of x. -/
def prepend (a : Word) (x : Bag n) : Fin (n+1) → Word
  | ⟨0, _⟩ => a
  | ⟨i+1, hi⟩ => x ⟨i, by omega⟩

theorem prepend_inj {a b : Word} {x y : Bag n} (h : prepend a x = prepend b y) :
    a = b ∧ x = y := by
  refine ⟨congrFun h 0, ?_⟩
  funext i
  obtain ⟨i, hi⟩ := i
  exact congrFun h ⟨i+1, by omega⟩

/-- All bags of length m listed once, with just the empty bag when m is zero. -/
def bags : (m : Nat) → List (Bag m)
  | 0 => [fun _ => 0]
  | m+1 => (List.finRange 8).flatMap (fun a => (bags m).map (prepend a))

theorem bags_full (x : Bag n) : x ∈ bags n := by
  induction n with
  | zero =>
    have e : x = fun _ => 0 := by
      funext i
      exact Fin.elim0 i
    rw [e, bags]
    exact List.mem_cons.mpr (Or.inl rfl)
  | succ m ih =>
    let tail : Bag m := fun i => x ⟨i.val + 1, by omega⟩
    rw [bags]
    refine List.mem_flatMap.mpr ⟨x 0, List.mem_finRange _, ?_⟩
    refine List.mem_map.mpr ⟨tail, ih tail, ?_⟩
    funext i
    obtain ⟨i, hi⟩ := i
    cases i <;> rfl

theorem prepend_nodup (a : Word) (xs : List (Bag n)) (hn : xs.Nodup) :
    (xs.map (prepend a)).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    rw [List.map_cons]
    refine List.nodup_cons.mpr ⟨?_, ih ht⟩
    intro h
    obtain ⟨y, hy, he⟩ := List.mem_map.mp h
    exact hx ((prepend_inj he).2 ▸ hy)

theorem bags_nodup (m : Nat) : (bags m).Nodup := by
  induction m with
  | zero => simp [bags]
  | succ m ih =>
    have aux : ∀ as' : List Word, as'.Nodup →
        (as'.flatMap (fun a => (bags m).map (prepend a))).Nodup := by
      intro as'
      induction as' with
      | nil => exact fun _ => List.nodup_nil
      | cons a as' ia =>
        intro ha
        obtain ⟨ha, ht⟩ := List.nodup_cons.mp ha
        rw [List.flatMap_cons]
        refine List.nodup_append.mpr ⟨prepend_nodup _ _ ih, ia ht, ?_⟩
        intro x hx y hy he
        obtain ⟨u, _, hu⟩ := List.mem_map.mp hx
        obtain ⟨b, hb, hby⟩ := List.mem_flatMap.mp hy
        obtain ⟨v, _, hv⟩ := List.mem_map.mp hby
        have eq := (prepend_inj (hu.trans (he.trans hv.symm))).1
        exact ha (eq.symm ▸ hb)
    rw [bags]
    exact aux _ (List.nodup_finRange 8)

/-! ## Finite integer sums -/

variable {α : Type}

/-- The sum of the integer values of f over a list, counting repetitions. -/
def isum (xs : List α) (f : α → Int) := (xs.map f).sum

theorem isum_cons (x : α) (xs : List α) (f : α → Int) :
    isum (x :: xs) f = f x + isum xs f := by
  simp only [isum, List.map_cons, List.sum_cons]

theorem isum_congr (xs : List α) {f g : α → Int} (h : ∀ x, f x = g x) :
    isum xs f = isum xs g := congrArg (isum xs) (funext h)

theorem isum_zero (xs : List α) (f : α → Int) (h : ∀ x ∈ xs, f x = 0) :
    isum xs f = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [isum_cons, h x (List.mem_cons.mpr (Or.inl rfl)),
      ih (fun y hy => h y (List.mem_cons.mpr (Or.inr hy))), Int.zero_add]

theorem isum_add (xs : List α) (f g : α → Int) :
    isum xs (fun x => f x + g x) = isum xs f + isum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [isum_cons, ih]
    omega

theorem isum_single (xs : List α) (a : α) (hn : xs.Nodup) (ha : a ∈ xs)
    (f : α → Int) (hz : ∀ x, x ≠ a → f x = 0) : isum xs f = f a := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.nodup_cons.mp hn
    rw [isum_cons]
    by_cases e : x = a
    · subst x
      have zero : ∀ y ∈ xs, f y = 0 := by
        intro y hy
        exact hz y (fun eq => hx (eq ▸ hy))
      rw [isum_zero xs f zero, Int.add_zero]
    · have mem : a ∈ xs := (List.mem_cons.mp ha).resolve_left (Ne.symm e)
      rw [hz x e, ih ht mem, Int.zero_add]

/-! ## Canonical presentations omit every zero coefficient -/

/-- The basis term at x weighted by its coefficient, or the zero term if it vanishes. -/
def atomAt (f : Table n) (x : Bag n) : Term n :=
  if f x = 0 then .zero else .basis (f x) x

/-- The sum of the terms of f at the listed bags, counting repetitions. -/
def presentOn (f : Table n) : List (Bag n) → Poly n
  | [] => .atom .zero
  | x :: xs => .add (.atom (atomAt f x)) (presentOn f xs)

/-- The canonical addition tree for f obtained by listing every bag once. -/
def present (f : Table n) := presentOn f (bags n)

theorem atomAt_coeff (f : Table n) (x u : Bag n) :
    coeff u (.atom (atomAt f x)) = point (f x) x u := by
  by_cases e : f x = 0
  · simp [atomAt, e, coeff, point]
  · rw [atomAt, ite_eq_right e] <;> rfl

theorem presentOn_coeff (f : Table n) (xs : List (Bag n)) (u : Bag n) :
    coeff u (presentOn f xs) = isum xs (fun x => point (f x) x u) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [presentOn, coeff, atomAt_coeff, ih, isum_cons]

theorem value_present (f : Table n) : value (present f) = f := by
  funext u
  rw [value, present, presentOn_coeff]
  refine (isum_single _ u (bags_nodup n) (bags_full u)
    (fun x => point (f x) x u) ?_).trans (point_here (f u) u)
  exact fun x h => point_away _ h

theorem all_present (P : Term n → Prop) (f : Table n) (hz : P .zero)
    (h : ∀ x, f x ≠ 0 → P (.basis (f x) x)) : All P (present f) := by
  have aux : ∀ xs : List (Bag n), All P (presentOn f xs) := by
    intro xs
    induction xs with
    | nil => exact hz
    | cons x xs ih =>
      refine ⟨?_, ih⟩
      change P (atomAt f x)
      rw [atomAt]
      split
      · exact hz
      · exact h x (by assumption)
  exact aux _

theorem present_clean {f : Table n} (h : Clean f) : All Supported (present f) :=
  all_present Supported f True.intro (fun x hx => h x hx)

theorem present_ranked {f : Table n} {d : Nat} (h : Ranked d f) :
    All (Homogeneous d) (present f) :=
  all_present (Homogeneous d) f True.intro (fun x hx => h x hx)

theorem clean_value {p : Poly n} (h : All Supported p) : Clean (value p) := by
  intro x hx
  cases e : legal x with
  | true => rfl
  | false => exact False.elim (hx (forbidden_coeff h e))

/-! ## Signed double sums and independence of the input presentations -/

/-- A test for accepting a pair of bags and a function giving its output bag. -/
structure Rule (n : Nat) where
  /-- The Boolean test for admitting a pair of bags to the signed product. -/
  test : Bag n → Bag n → Bool
  /-- The bag assigned to an ordered pair of input bags. -/
  output : Bag n → Bag n → Bag n

/-- The union rule requiring disjoint B supports and disjoint C supports. -/
def rawRule (n : Nat) : Rule n := ⟨compatible, joined⟩
/-- The union rule requiring disjoint supports in each of the three coordinates. -/
def disjointRule (n : Nat) : Rule n := ⟨fun x y => disjointA x y && compatible x y, joined⟩
/-- The rule that folds the union of a compatible pair by replacing word 6 with 2. -/
def starRule (n : Nat) : Rule n := ⟨compatible, folded⟩
/-- The union rule requiring disjointness in all three coordinates and a legal output. -/
def wantRule (n : Nat) : Rule n :=
  ⟨fun x y => compatible x y && (disjointA x y && legal (joined x y)), joined⟩

/-- The signed product of two terms under the rule, with rejected pairs giving zero. -/
def act (R : Rule n) : Term n → Term n → Term n
  | .basis w x, .basis v y =>
    if R.test x y then monomial R.output w v x y else .zero
  | _, _ => .zero

/-- The signed contribution of x and y with weights w and v to the coefficient at u. -/
def summand (R : Rule n) (u x y : Bag n) (w v : Int) : Int :=
  if R.test x y && hit (R.output x y) u then w * v * sign x y else 0

/-- The signed sum over ordered input pairs selected by the rule for each output bag. -/
def convolution (R : Rule n) (f g : Table n) : Table n := fun u =>
  isum (bags n) (fun x => isum (bags n) (fun y => summand R u x y (f x) (g y)))

/-- The signed convolution using ordinary union on compatible pairs of bags. -/
def raw (f g : Table n) := convolution (rawRule n) f g
/-- The signed union convolution requiring disjointness in each coordinate. -/
def disjointRaw (f g : Table n) := convolution (disjointRule n) f g
/-- The signed convolution that folds the union of each compatible pair. -/
def star (f g : Table n) := convolution (starRule n) f g
/-- The signed union convolution for pairs disjoint in each coordinate with legal union. -/
def want (f g : Table n) := convolution (wantRule n) f g

theorem summand_zero_left (R : Rule n) (u x y : Bag n) (v : Int) :
    summand R u x y 0 v = 0 := by simp [summand]

theorem summand_zero_right (R : Rule n) (u x y : Bag n) (w : Int) :
    summand R u x y w 0 = 0 := by simp [summand]

theorem conv_zero_left (R : Rule n) (g : Table n) :
    convolution R (nullTable n) g = nullTable n := by
  funext u
  unfold convolution nullTable
  apply isum_zero
  intro x _
  apply isum_zero
  intro y _
  exact summand_zero_left R u x y (g y)

theorem conv_zero_right (R : Rule n) (f : Table n) :
    convolution R f (nullTable n) = nullTable n := by
  funext u
  unfold convolution nullTable
  apply isum_zero
  intro x _
  apply isum_zero
  intro y _
  exact summand_zero_right R u x y (f x)

theorem conv_add_left (R : Rule n) (f g h : Table n) :
    convolution R (plus f g) h = plus (convolution R f h) (convolution R g h) := by
  funext u
  unfold convolution plus
  rw [← isum_add]
  apply isum_congr
  intro x
  rw [← isum_add]
  apply isum_congr
  intro y
  unfold summand
  cases (R.test x y && hit (R.output x y) u) <;> simp [Int.add_mul]

theorem conv_add_right (R : Rule n) (f g h : Table n) :
    convolution R f (plus g h) = plus (convolution R f g) (convolution R f h) := by
  funext u
  unfold convolution plus
  rw [← isum_add]
  apply isum_congr
  intro x
  rw [← isum_add]
  apply isum_congr
  intro y
  unfold summand
  cases (R.test x y && hit (R.output x y) u) <;> simp [Int.mul_add, Int.add_mul]

theorem conv_point (R : Rule n) (x y u : Bag n) (w v : Int) :
    convolution R (point w x) (point v y) u = summand R u x y w v := by
  let H := fun a b => summand R u a b (point w x a) (point v y b)
  have outer (a : Bag n) (e : a ≠ x) : isum (bags n) (H a) = 0 := by
    apply isum_zero
    intro b _
    unfold H
    rw [point_away w (Ne.symm e), summand_zero_left]
  have inner (b : Bag n) (e : b ≠ y) : H x b = 0 := by
    unfold H
    rw [point_away v (Ne.symm e), summand_zero_right]
  change isum (bags n) (fun a => isum (bags n) (H a)) = _
  rw [isum_single _ x (bags_nodup n) (bags_full x) (fun a => isum (bags n) (H a)) outer,
    isum_single _ y (bags_nodup n) (bags_full y) (H x) inner]
  unfold H
  rw [point_here, point_here]

theorem act_point (R : Rule n) (x y u : Bag n) (w v : Int) :
    coeff u (.atom (act R (.basis w x) (.basis v y))) = summand R u x y w v := by
  cases ht : R.test x y <;> simp [act, ht, monomial, coeff, summand, hit]

theorem value_expand (R : Rule n) (p q : Poly n) :
    value (expand (act R) p q) = convolution R (value p) (value q) := by
  induction p with
  | add p s hp hs =>
    rw [expand, value_add, hp, hs, value_add, conv_add_left]
  | atom a =>
    induction q with
    | add q t hq ht =>
      change value (.add (expand (act R) (.atom a) q) (expand (act R) (.atom a) t)) = _
      rw [value_add, hq, ht, value_add, conv_add_right]
    | atom b =>
      cases a with
      | zero =>
        rw [value_zero, conv_zero_left] <;> cases b <;> rfl
      | basis w x =>
        cases b with
        | zero => rw [value_zero, conv_zero_right] <;> rfl
        | basis v y =>
          funext u
          exact (act_point R x y u w v).trans (conv_point R x y u w v).symm

theorem expand_congr (R : Rule n) {p p' q q' : Poly n}
    (hp : value p = value p') (hq : value q = value q') :
    value (expand (act R) p q) = value (expand (act R) p' q') := by
  rw [value_expand, value_expand, hp, hq]

theorem act_raw : act (rawRule n) = source13 := by
  funext p q
  cases p <;> cases q <;> rfl

theorem act_star : act (starRule n) = product := by
  funext p q
  cases p <;> cases q <;> rfl

theorem act_disjoint : act (disjointRule n) = source12 := by
  funext p q
  cases p with
  | zero => cases q <;> rfl
  | basis w x =>
    cases q with
    | zero => rfl
    | basis v y =>
      cases ht : disjointA x y <;> simp [act, disjointRule, source12, source13, ht]

theorem act_want : act (wantRule n) = target12 := by
  funext p q
  cases p with
  | zero => cases q <;> rfl
  | basis w x =>
    cases q with
    | zero => rfl
    | basis v y =>
      cases ht : compatible x y <;> simp [act, wantRule, target12, ht]

theorem value_raw (p q : Poly n) :
    value (expand source13 p q) = raw (value p) (value q) := by
  rw [← act_raw, value_expand] <;> rfl

theorem value_disjoint (p q : Poly n) :
    value (expand source12 p q) = disjointRaw (value p) (value q) := by
  rw [← act_disjoint, value_expand] <;> rfl

theorem value_star (p q : Poly n) :
    value (expand product p q) = star (value p) (value q) := by
  rw [← act_star, value_expand] <;> rfl

theorem value_want (p q : Poly n) :
    value (expand target12 p q) = want (value p) (value q) := by
  rw [← act_want, value_expand] <;> rfl

theorem product_congr {p p' q q' : Poly n} (hp : value p = value p') (hq : value q = value q') :
    value (expand product p q) = value (expand product p' q') := by
  rw [value_star, value_star, hp, hq]

/-! ## Folding and slicing also depend only on the net coefficients -/

/-- The bag obtained by replacing each occurrence of word 6 with word 2. -/
def rhoBag (x : Bag n) : Bag n := fun i => Repair.rho (x i)

/-- The table obtained by summing coefficients over each fiber of the bag fold. -/
def push (f : Table n) : Table n := fun u =>
  isum (bags n) (fun x => point (f x) (rhoBag x) u)

/-- The table retaining only coefficients of bags with exactly d A bits set. -/
def cut (d : Nat) (f : Table n) : Table n := fun x => if sizeA x = d then f x else 0

theorem push_zero : push (nullTable n) = nullTable n := by
  funext u
  unfold push nullTable
  apply isum_zero
  intro x _
  simp [point]

theorem push_point (w : Int) (x : Bag n) : push (point w x) = point w (rhoBag x) := by
  funext u
  let F := fun y => point (point w x y) (rhoBag y) u
  have vanish (y : Bag n) (e : y ≠ x) : F y = 0 := by
    unfold F
    rw [point_away w (Ne.symm e)]
    simp [point]
  change isum (bags n) F = _
  rw [isum_single _ x (bags_nodup n) (bags_full x) F vanish]
  unfold F
  rw [point_here]

theorem push_add (f g : Table n) : push (plus f g) = plus (push f) (push g) := by
  funext u
  unfold push plus
  rw [← isum_add]
  apply isum_congr
  intro x
  unfold point
  cases hit (rhoBag x) u <;> simp

theorem value_fold (p : Poly n) : value (mapTerms foldTerm p) = push (value p) := by
  induction p with
  | add p q hp hq => rw [mapTerms, value_add, hp, hq, value_add, push_add]
  | atom t =>
    cases t with
    | zero => exact push_zero.symm
    | basis w x => exact (push_point w x).symm

theorem cut_add (d : Nat) (f g : Table n) :
    cut d (plus f g) = plus (cut d f) (cut d g) := by
  funext u
  unfold cut plus
  by_cases e : sizeA u = d <;> simp [e]

theorem value_slice (d : Nat) (p : Poly n) : value (mapTerms (slice d) p) = cut d (value p) := by
  induction p with
  | add p q hp hq => rw [mapTerms, value_add, hp, hq, value_add, cut_add]
  | atom t =>
    cases t with
    | zero =>
      funext u
      simp [value, mapTerms, slice, cut, coeff]
    | basis w x =>
      funext u
      by_cases hx : sizeA x = d
      · rw [mapTerms, slice, ite_eq_left hx, value_basis, cut]
        by_cases e : x = u
        · subst u
          rw [ite_eq_left hx]
        · rw [point_away w e] <;> simp
      · rw [mapTerms, slice, ite_eq_right hx, value_zero, value_basis, cut]
        by_cases e : x = u
        · subst u
          rw [ite_eq_right hx] <;> rfl
        · rw [point_away w e] <;> simp [nullTable]

theorem fold_congr {p q : Poly n} (h : value p = value q) :
    value (mapTerms foldTerm p) = value (mapTerms foldTerm q) := by
  rw [value_fold, value_fold, h]

theorem slice_congr (d : Nat) {p q : Poly n} (h : value p = value q) :
    value (mapTerms (slice d) p) = value (mapTerms (slice d) q) := by
  rw [value_slice, value_slice, h]

/-! ## Array statements. The only support conditions are on net coefficients. -/

theorem star_is_push (f g : Table n) : star f g = push (raw f g) := by
  have h := congrArg value (poly_fold (present f) (present g))
  rw [value_star, value_fold, value_raw, value_present, value_present] at h
  exact h

theorem raw_not_closed :
    ∃ f g : Table 1, Clean f ∧ Clean g ∧ ¬ Clean (raw f g) := by
  let p := rows [(1, one 4)]
  let q := rows [(1, one 2)]
  have hp : All Supported p := ⟨rfl, True.intro⟩
  have hq : All Supported q := ⟨rfl, True.intro⟩
  refine ⟨value p, value q, clean_value hp, clean_value hq, ?_⟩
  intro h
  have ne : raw (value p) (value q) (one 6) ≠ 0 := by
    rw [← value_raw]
    change coeff (one 6) (expand source13 (rows [(1, one 4)]) (rows [(1, one 2)])) ≠ 0
    rw [signed_singleton.1]
    decide
  have impossible : false = true := h (one 6) ne
  cases impossible

theorem star_closed {f g : Table n} (hf : Clean f) (hg : Clean g) : Clean (star f g) := by
  have h := clean_value (poly_closed (present_clean hf) (present_clean hg))
  rw [value_star, value_present, value_present] at h
  exact h

theorem net_closed {p q : Poly n} (hp : Clean (value p)) (hq : Clean (value q)) :
    Clean (value (expand product p q)) := by
  rw [value_star]
  exact star_closed hp hq

theorem star_assoc {f g h : Table n} (hf : Clean f) (hg : Clean g) (hh : Clean h) :
    star (star f g) h = star f (star g h) := by
  have e := congrArg value (poly_assoc (present_clean hf) (present_clean hg) (present_clean hh))
  simpa only [value_star, value_present] using e

theorem ranked_layer {f g : Table n} {i j : Nat} (hf : Clean f) (hg : Clean g)
    (hi : Ranked i f) (hj : Ranked j g) :
    cut (i+j) (star f g) = want f g := by
  have e := congrArg value (poly_layer (present_clean hf) (present_clean hg)
    (present_ranked hi) (present_ranked hj))
  simpa only [value_slice, value_star, value_want, value_present] using e

theorem cut_clean {f : Table n} (hf : Clean f) (i : Nat) : Clean (cut i f) := by
  intro x hx
  apply hf x
  intro e
  exact hx (by simp [cut, e])

theorem cut_ranked (f : Table n) (i : Nat) : Ranked i (cut i f) := by
  intro x hx
  by_cases h : sizeA x = i
  · exact h
  · exact False.elim (hx (by rw [cut, ite_eq_right h]))

theorem cut_layer {f g : Table n} (hf : Clean f) (hg : Clean g) (i j : Nat) :
    cut (i+j) (star (cut i f) (cut j g)) = want (cut i f) (cut j g) :=
  ranked_layer (cut_clean hf i) (cut_clean hg j) (cut_ranked f i) (cut_ranked g j)

theorem net_assoc {p q r : Poly n} (hp : Clean (value p)) (hq : Clean (value q))
    (hr : Clean (value r)) :
    value (expand product (expand product p q) r) =
    value (expand product p (expand product q r)) := by
  simp only [value_star]
  exact star_assoc hp hq hr

theorem net_layer {p q : Poly n} {i j : Nat} (hp : Clean (value p)) (hq : Clean (value q))
    (hi : Ranked i (value p)) (hj : Ranked j (value q)) :
    value (mapTerms (slice (i+j)) (expand product p q)) = value (expand target12 p q) := by
  rw [value_slice, value_star, value_want]
  exact ranked_layer hp hq hi hj

/-! ## Mixed input ranks. Each input splits over exactly the ranks 0 through n. -/

/-- The pointwise sum of the tables indexed by the list, counting repetitions. -/
def sumTables (xs : List α) (F : α → Table n) : Table n :=
  fun x => isum xs (fun a => F a x)

theorem sumTables_nil (F : α → Table n) : sumTables [] F = nullTable n := rfl

theorem sumTables_cons (a : α) (xs : List α) (F : α → Table n) :
    sumTables (a :: xs) F = plus (F a) (sumTables xs F) :=
  funext fun x => isum_cons a xs (fun i => F i x)

theorem conv_sum_left (R : Rule n) (xs : List α) (F : α → Table n) (g : Table n) :
    convolution R (sumTables xs F) g = sumTables xs (fun a => convolution R (F a) g) := by
  induction xs with
  | nil => rw [sumTables_nil, sumTables_nil, conv_zero_left]
  | cons x xs ih => rw [sumTables_cons, sumTables_cons, conv_add_left, ih]

theorem conv_sum_right (R : Rule n) (xs : List α) (f : Table n) (G : α → Table n) :
    convolution R f (sumTables xs G) = sumTables xs (fun a => convolution R f (G a)) := by
  induction xs with
  | nil => rw [sumTables_nil, sumTables_nil, conv_zero_right]
  | cons x xs ih => rw [sumTables_cons, sumTables_cons, conv_add_right, ih]

theorem rank_bound (x : Bag n) : sizeA x ≤ n := by
  have aux : ∀ xs : List (Fin n), (xs.map (fun i => bit (A (x i)))).sum ≤ xs.length := by
    intro xs
    induction xs with
    | nil => exact Nat.le_refl 0
    | cons i xs ih =>
      rw [List.map_cons, List.sum_cons, List.length_cons]
      have b : bit (A (x i)) ≤ 1 := by cases A (x i) <;> decide
      omega
  have h := aux (List.finRange n)
  rw [List.length_finRange] at h
  exact h

/-- The slice of f with exactly i A bits set, for i from zero through n. -/
def levels (f : Table n) (i : Fin (n+1)) : Table n := cut i.val f

theorem reassemble (f : Table n) : sumTables (List.finRange (n+1)) (levels f) = f := by
  funext x
  let a : Fin (n+1) := ⟨sizeA x, Nat.lt_succ_of_le (rank_bound x)⟩
  let F := fun i : Fin (n+1) => levels f i x
  have hz (i : Fin (n+1)) (e : i ≠ a) : F i = 0 := by
    have ne : sizeA x ≠ i.val := fun h => e (Fin.ext h.symm)
    unfold F
    rw [levels, cut, ite_eq_right ne]
  change isum (List.finRange (n+1)) F = f x
  rw [isum_single _ a (List.nodup_finRange _) (List.mem_finRange a) F hz]
  change (if sizeA x = sizeA x then f x else 0) = f x
  exact ite_eq_left rfl

theorem mixed_layer {f g : Table n} (hf : Clean f) (hg : Clean g) :
    sumTables (List.finRange (n+1)) (fun i =>
      sumTables (List.finRange (n+1)) (fun j =>
        cut (i.val+j.val) (star (cut i.val f) (cut j.val g)))) = want f g := by
  have h : convolution (wantRule n)
      (sumTables (List.finRange (n+1)) (levels f))
      (sumTables (List.finRange (n+1)) (levels g)) = want f g := by
    rw [reassemble, reassemble] <;> rfl
  rw [conv_sum_left] at h
  simp only [conv_sum_right] at h
  simp only [cut_layer hf hg]
  exact h

theorem net_mixed {p q : Poly n} (hp : Clean (value p)) (hq : Clean (value q)) :
    sumTables (List.finRange (n+1)) (fun i =>
      sumTables (List.finRange (n+1)) (fun j =>
        value (mapTerms (slice (i.val+j.val))
          (expand product (mapTerms (slice i.val) p) (mapTerms (slice j.val) q))))) =
      value (expand target12 p q) := by
  simp only [value_slice, value_star, value_want]
  exact mixed_layer hp hq

/-! ## A strict extension of the leaf hypotheses -/

/-- Two opposite unit coefficients at the illegal one-site bag with word 6. -/
def cancellation : Poly 1 :=
  .add (.atom (.basis 1 (one 6))) (.atom (.basis (-1) (one 6)))

theorem cancellation_zero : value cancellation = nullTable 1 := by
  funext u
  unfold cancellation
  rw [value_add, value_basis, value_basis]
  unfold plus point nullTable
  cases hit (one 6) u <;> decide

theorem strict_extension :
    Clean (value cancellation) ∧ Ranked 0 (value cancellation) ∧
    ¬ All Supported cancellation ∧ ¬ All (Homogeneous 0) cancellation := by
  rw [cancellation_zero]
  refine ⟨fun _ h => False.elim (h rfl), fun _ h => False.elim (h rfl), ?_, ?_⟩
  · intro h
    change legal (one 6) = true ∧ legal (one 6) = true at h
    have bad : false = true := h.1
    cases bad
  · intro h
    change sizeA (one 6) = 0 ∧ sizeA (one 6) = 0 at h
    have bad : 1 = (0 : Nat) := h.1
    cases bad

theorem cancellation_invisible (q : Poly 1) :
    value (expand product cancellation q) = nullTable 1 ∧
    value (expand product q cancellation) = nullTable 1 := by
  rw [value_star, value_star, cancellation_zero]
  exact ⟨conv_zero_left (starRule 1) (value q), conv_zero_right (starRule 1) (value q)⟩

end ClosureArrays
end
