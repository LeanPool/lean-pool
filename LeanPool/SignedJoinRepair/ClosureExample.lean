/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# A support obstruction and a separate repair

The source statements below concern the operations in equations (12)
and (13) in Włodarczyk, Algorithmica 81 (2019), 497–518. At an ordinary
vertex the new coordinates are (A,B,C) = (d-B,B,C). A word is written
as its binary value, so 4, 2, 6 mean 100, 010, 110 respectively.

The closure counterexample concerns arbitrary allowed support. Balanced
rows and even degree are separate necessary tests on ordinary child
states. Passing those tests alone is not a proof of DP reachability.

The fold and the layer theorem below are an independent proposed repair.
They are not attributed to the author of the source paper. No claim is
made here about running time, the full transform, or an incorrect count
at an allowed output of the original dynamic program.
-/

@[expose] public section
namespace ClosureExample

/-- A local state encoded by the three bits A, B and C in decreasing significance. -/
abbrev Word := Fin 8

/-- The high bit A, representing the local degree minus the first row bit. -/
def A (x : Word) : Bool := decide (4 ≤ x.val)
/-- The middle bit B, recording membership in the first row set. -/
def B (x : Word) : Bool := decide (x.val / 2 % 2 = 1)
/-- The low bit C, recording membership in the second row set. -/
def C (x : Word) : Bool := decide (x.val % 2 = 1)

/-- Encode the bits A, B and C with respective weights four, two and one. -/
def word (a b c : Bool) : Word :=
  if a then
    if b then (if c then 7 else 6) else (if c then 5 else 4)
  else
    if b then (if c then 3 else 2) else (if c then 1 else 0)

/-- The natural number one for true and zero for false. -/
def bit (b : Bool) : Nat := if b then 1 else 0
/-- The local degree given by the sum of bits A and B. -/
def degree (x : Word) : Nat := bit (A x) + bit (B x)
/-- Test membership in the six allowed states by excluding words 1 and 6. -/
def allowed (x : Word) : Bool := (x != 1) && (x != 6)
/-- Test membership in the seven-state extension by excluding only word 1. -/
def seven (x : Word) : Bool := x != 1
/-- The six allowed words in the order used for both axes of the product tables. -/
def states : List Word := [0, 4, 2, 5, 3, 7]

theorem coordinates : ∀ x : Word, word (A x) (B x) (C x) = x := by decide

theorem allowed_iff : ∀ x : Word, allowed x = true ↔
    (A x && (B x != C x)) = (C x && !(B x)) := by decide

theorem states_exact : ∀ x : Word, allowed x = true ↔ x ∈ states := by decide

/-- Local labels in the original (degree, row bit, row bit) coordinates. -/
theorem original_rows :
    states.map (fun x => (degree x, bit (B x), bit (C x))) =
      [(0,0,0), (1,0,0), (1,1,0), (1,0,1), (1,1,1), (2,1,1)] := by decide

/-! ## The original operations and the restriction to allowed outputs -/
namespace Source

/-- The local word obtained by taking the union in each of the three bits. -/
def union (x y : Word) : Word := word (A x || A y) (B x || B y) (C x || C y)
/-- Test that neither row bit is set in both words. -/
def clear (x y : Word) : Bool := !((B x && B y) || (C x && C y))
/-- Test that the two words do not both have bit A set. -/
def apart (x y : Word) : Bool := !(A x && A y)
/-- Test whether the two words are 4 and 2 in either order. -/
def clash (x y : Word) : Bool := (x == 4 && y == 2) || (x == 2 && y == 4)

/-- Take the union if neither B nor C overlaps, permitting overlap in A. -/
def raw13 (x y : Word) : Option Word := if clear x y then some (union x y) else none
/-- Return the union exactly when no bit is set in both words. -/
def raw12 (x y : Word) : Option Word := if apart x y then raw13 x y else none

/-- Keep an allowed output word and return no word for every other outcome. -/
def keep : Option Word → Option Word
  | none => none
  | some x => if allowed x then some x else none

/-- The fully disjoint local product restricted to allowed outputs. -/
def restricted12 (x y : Word) := keep (raw12 x y)
/-- The local product of equation (13) with forbidden outputs discarded. -/
def truncated13 (x y : Word) := keep (raw13 x y)

/-- The table of a local operation on the six allowed words in the listed order. -/
def table (op : Word → Word → Option Word) :=
  states.map (fun x => states.map (op x))

/-- The unit is some 0. The zero product is none. The two entries some 6
    are exactly the offending products. -/
theorem raw13_table : table raw13 = [
    [some 0, some 4, some 2, some 5, some 3, some 7],
    [some 4, some 4, some 6, some 5, some 7, some 7],
    [some 2, some 6, none, some 7, none, none],
    [some 5, some 5, some 7, none, none, none],
    [some 3, some 7, none, none, none, none],
    [some 7, some 7, none, none, none, none]] := by decide

theorem restricted12_table : table restricted12 = [
    [some 0, some 4, some 2, some 5, some 3, some 7],
    [some 4, none, none, none, some 7, none],
    [some 2, none, none, some 7, none, none],
    [some 5, none, some 7, none, none, none],
    [some 3, some 7, none, none, none, none],
    [some 7, none, none, none, none, none]] := by decide

/-- Every word produced from two allowed inputs is itself allowed. -/
def Closed (op : Word → Word → Option Word) : Prop :=
  ∀ x y z, allowed x = true → allowed y = true → op x y = some z → allowed z = true

theorem singleton_bad :
    allowed 4 = true ∧ allowed 2 = true ∧ raw13 4 2 = some 6 ∧ raw12 4 2 = some 6 ∧
      allowed 6 = false := by decide

theorem not_closed13 : ¬ Closed raw13 := by
  intro h
  have bad : false = true := h 4 2 6 rfl rfl rfl
  cases bad

theorem not_closed12_raw : ¬ Closed raw12 := by
  intro h
  have bad : false = true := h 4 2 6 rfl rfl rfl
  cases bad

theorem exact_obstruction : ∀ x y : Word, allowed x = true → allowed y = true →
    clear x y = true →
    ((allowed (union x y) = false ↔ clash x y = true) ∧
      (union x y = 6 ↔ clash x y = true) ∧ union x y ≠ 1) := by decide

/-- The left-associated product of three words, propagating failure. -/
def left (op : Word → Word → Option Word) (x y z : Word) :=
  (op x y).bind (fun w => op w z)

/-- The right-associated product of three words, propagating failure. -/
def right (op : Word → Word → Option Word) (x y z : Word) :=
  (op y z).bind (fun w => op x w)

theorem truncation_fails :
    left truncated13 4 2 5 = none ∧ right truncated13 4 2 5 = some 7 ∧
    left restricted12 4 2 5 = none ∧ right restricted12 4 2 5 = none := by decide

/-- Both parenthesizations agree on every triple of allowed words. -/
def AssociativeOnSix (op : Word → Word → Option Word) : Prop :=
  ∀ x y z, allowed x = true → allowed y = true → allowed z = true →
    left op x y z = right op x y z

theorem truncated13_not_associative : ¬ AssociativeOnSix truncated13 := by
  intro h
  have bad : (none : Option Word) = some 7 := h 4 2 5 rfl rfl rfl
  cases bad

theorem restricted12_associative : AssociativeOnSix restricted12 := by
  have unit : ∀ x : Word, allowed x = true →
      restricted12 0 x = some x ∧ restricted12 x 0 = some x := by decide
  have prod : ∀ x y : Word, allowed x = true → allowed y = true → x ≠ 0 → y ≠ 0 →
      restricted12 x y = none ∨ restricted12 x y = some 7 := by decide
  have ann : ∀ x : Word, allowed x = true → x ≠ 0 →
      restricted12 7 x = none ∧ restricted12 x 7 = none := by decide
  have out : ∀ x y : Word, allowed x = true → allowed y = true →
      (restricted12 x y).bind (restricted12 0) = restricted12 x y ∧
      (restricted12 x y).bind (fun v => restricted12 v 0) = restricted12 x y := by decide
  intro x y z hx hy hz
  unfold left right
  by_cases ex : x = 0
  · subst x
    rw [(unit y hy).1]
    exact (out y z hy hz).1.symm
  by_cases ey : y = 0
  · subst y
    rw [(unit x hx).2, (unit z hz).1] <;> rfl
  by_cases ez : z = 0
  · subst z
    rw [(unit y hy).2]
    exact (out x y hx hy).2
  have l : (restricted12 x y).bind (fun v => restricted12 v z) = none := by
    rcases prod x y hx hy ex ey with h | h
    · rw [h] <;> rfl
    · rw [h]
      exact (ann z hz ez).1
  have r : (restricted12 y z).bind (fun v => restricted12 x v) = none := by
    rcases prod y z hy hz ey ez with h | h
    · rw [h] <;> rfl
    · rw [h]
      exact (ann x hx ex).2
  exact l.trans r.symm

end Source

/-! ## The proposed quotient on the seven-state extension -/
namespace Repair
open Source

/-- Fold word 6 onto word 2 and leave every other word unchanged. -/
def rho (x : Word) : Word := if x = 6 then 2 else x
/-- Take the bitwise union and then fold word 6 onto word 2. -/
def combine (x y : Word) : Word := rho (union x y)
/-- Return the folded union if neither row bit overlaps and no word otherwise. -/
def star (x y : Word) : Option Word := if clear x y then some (combine x y) else none

theorem rho_bits : ∀ x : Word,
    A (rho x) = (A x && !(B x && !(C x))) ∧
    B (rho x) = B x ∧ C (rho x) = C x ∧ rho (rho x) = rho x := by decide

theorem seven_closed : ∀ x y : Word, seven x = true → seven y = true →
    seven (union x y) = true ∧ allowed (combine x y) = true := by decide

theorem quotient : ∀ x y : Word, seven x = true → seven y = true →
    clear x y = true →
    combine x y = combine (rho x) (rho y) := by decide

theorem six_closed : Closed star := by
  intro x y z hx hy h
  unfold star at h
  split at h
  · have eq := Option.some.inj h
    have sub : ∀ v : Word, allowed v = true → seven v = true := by decide
    exact eq ▸ (seven_closed x y (sub x hx) (sub y hy)).2
  · cases h

theorem star_table : table star = [
    [some 0, some 4, some 2, some 5, some 3, some 7],
    [some 4, some 4, some 2, some 5, some 7, some 7],
    [some 2, some 2, none, some 7, none, none],
    [some 5, some 5, some 7, none, none, none],
    [some 3, some 7, none, none, none, none],
    [some 7, some 7, none, none, none, none]] := by decide

theorem fold_alone_is_not_filtering :
    star 4 2 = some 2 ∧ restricted12 4 2 = none := by decide

theorem excluded_state_matters :
    combine 6 1 ≠ combine (rho 6) (rho 1) ∧ clear 6 1 = true := by decide

/-- The indicator that both inputs have bit A set. -/
def overlap (x y : Word) : Nat := bit (A x && A y)
/-- The indicator that the union is word 6 and folding clears its A bit. -/
def removed (x y : Word) : Nat := bit (union x y == 6)

theorem deficit : ∀ x y : Word,
    bit (A (combine x y)) + (overlap x y + removed x y) =
      bit (A x) + bit (A y) := by decide

theorem zero_deficit : ∀ x y : Word, allowed x = true → allowed y = true →
    (overlap x y + removed x y = 0 ↔
      apart x y = true ∧ allowed (union x y) = true) := by decide

theorem degree_deficit : ∀ x y : Word, clear x y = true →
    degree (combine x y) + (overlap x y + removed x y) =
      degree x + degree y := by decide

theorem fixed : ∀ x : Word, allowed x = true → rho x = x := by decide
theorem sub : ∀ x : Word, allowed x = true → seven x = true := by decide
theorem unionA : ∀ x y : Word, A (union x y) = (A x || A y) := by decide
theorem unionB : ∀ x y : Word, B (union x y) = (B x || B y) := by decide
theorem unionC : ∀ x y : Word, C (union x y) = (C x || C y) := by decide
theorem gradeB : ∀ x y : Word, B (combine x y) = (B x || B y) := by decide
theorem gradeC : ∀ x y : Word, C (combine x y) = (C x || C y) := by decide
theorem clear_symm : ∀ x y : Word, clear x y = clear y x := by decide
theorem combine_comm : ∀ x y : Word, combine x y = combine y x := by decide

theorem union_assoc (x y z : Word) : union (union x y) z = union x (union y z) := by
  have ext : ∀ v w : Word, A v = A w → B v = B w → C v = C w → v = w := by decide
  have assoc : ∀ a b c : Bool, ((a || b) || c) = (a || (b || c)) := by decide
  apply ext <;> simp only [unionA, unionB, unionC, assoc]

theorem clear_left (x y z : Word) :
    clear (combine x y) z = (clear x z && clear y z) := by
  have bits : ∀ p q r s t u : Bool,
      (!(((p || r) && t) || ((q || s) && u))) =
        (!((p && t) || (q && u)) && !((r && t) || (s && u))) := by decide
  unfold clear
  rw [gradeB, gradeC]
  exact bits _ _ _ _ _ _

theorem clear_right (x y z : Word) :
    clear x (combine y z) = (clear x y && clear x z) := by
  rw [clear_symm x (combine y z), clear_left, clear_symm y x, clear_symm z x]

theorem combine_assoc (x y z : Word) (hx : allowed x = true) (hy : allowed y = true)
    (hz : allowed z = true) (hl : clear (combine x y) z = true)
    (hr : clear x (combine y z) = true) :
    combine (combine x y) z = combine x (combine y z) := by
  have cl : clear (union x y) z = true := by
    simpa only [clear, unionB, unionC, gradeB, gradeC] using hl
  have cr : clear x (union y z) = true := by
    simpa only [clear, unionB, unionC, gradeB, gradeC] using hr
  have l := quotient (union x y) z (seven_closed x y (sub x hx) (sub y hy)).1 (sub z hz) cl
  have r := quotient x (union y z) (sub x hx) (seven_closed y z (sub y hy) (sub z hz)).1 cr
  rw [fixed z hz] at l
  rw [fixed x hx] at r
  exact l.symm.trans ((congrArg rho (union_assoc x y z)).trans r)

end Repair

/-! ## Ordered bags and exact cardinality losses -/

open Source Repair
variable {n : Nat}

/-- An ordered bag of n sites with one three-bit word at each site. -/
abbrev Bag (n : Nat) := Fin n → Word

/-- Test whether a Boolean predicate holds at every site of the bag. -/
def every (p : Fin n → Bool) := (List.finRange n).all p
/-- Sum the values of a natural number function over all sites of the bag. -/
def total (p : Fin n → Nat) := ((List.finRange n).map p).sum

theorem every_iff (p : Fin n → Bool) : every p = true ↔ ∀ i, p i = true :=
  ⟨fun h i => List.all_eq_true.mp h i (List.mem_finRange i),
    fun h => List.all_eq_true.mpr (fun i _ => h i)⟩

theorem total_add (f g : Fin n → Nat) :
    total (fun i => f i + g i) = total f + total g := by
  have aux : ∀ l : List (Fin n), (l.map (fun i => f i + g i)).sum =
      (l.map f).sum + (l.map g).sum := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      omega
  exact aux _

theorem total_zero (f : Fin n → Nat) : total f = 0 ↔ ∀ i, f i = 0 := by
  have aux : ∀ l : List (Fin n), (l.map f).sum = 0 ↔ ∀ i ∈ l, f i = 0 := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons, List.mem_cons]
      constructor
      · intro h j hj
        rcases hj with rfl | hj
        · omega
        · exact ih.mp (by omega) j hj
      · intro h
        rw [h i (Or.inl rfl), ih.mpr (fun j hj => h j (Or.inr hj))]
  exact ⟨fun h i => (aux _).mp h i (List.mem_finRange i),
    fun h => (aux _).mpr (fun i _ => h i)⟩

/-- Test whether every site of a bag carries one of the six allowed words. -/
def legal (x : Bag n) := every (fun i => allowed (x i))
/-- Test disjointness across bags separately for the B and C row sets. -/
def compatible (x y : Bag n) := every (fun i => clear (x i) (y i))
/-- Test whether the two sets of sites with bit A set are disjoint. -/
def disjointA (x y : Bag n) := every (fun i => apart (x i) (y i))
/-- The bitwise union at each site of two bags before any folding or filtering. -/
def joined (x y : Bag n) : Bag n := fun i => union (x i) (y i)
/-- The sitewise union of two bags with each resulting word 6 folded onto word 2. -/
def folded (x y : Bag n) : Bag n := fun i => combine (x i) (y i)
/-- The number of sites in the bag with bit A set. -/
def sizeA (x : Bag n) := total (fun i => bit (A (x i)))
/-- The number of sites in the bag with bit B set. -/
def sizeB (x : Bag n) := total (fun i => bit (B (x i)))
/-- The number of sites in the bag with bit C set. -/
def sizeC (x : Bag n) := total (fun i => bit (C (x i)))
/-- The sum of the local degrees over the ordered bag. -/
def degreeSum (x : Bag n) := total (fun i => degree (x i))
/-- The total loss of A bits from overlaps and folding in the sitewise union. -/
def lost (x y : Bag n) := total (fun i => overlap (x i) (y i) + removed (x i) (y i))

theorem legal_at {x : Bag n} (h : legal x = true) (i : Fin n) : allowed (x i) = true :=
  (every_iff _).mp h i

theorem clear_at {x y : Bag n} (h : compatible x y = true) (i : Fin n) :
    clear (x i) (y i) = true := (every_iff _).mp h i

theorem legal_folded {x y : Bag n} (hx : legal x = true) (hy : legal y = true) :
    legal (folded x y) = true := by
  apply (every_iff _).mpr
  intro i
  exact (seven_closed _ _ (sub _ (legal_at hx i)) (sub _ (legal_at hy i))).2

theorem obstruction_iff {x y : Bag n} (hx : legal x = true) (hy : legal y = true)
    (h : compatible x y = true) :
    legal (joined x y) = false ↔ ∃ i, clash (x i) (y i) = true := by
  have localEq (i : Fin n) := (exact_obstruction _ _ (legal_at hx i) (legal_at hy i)
    (clear_at h i)).1
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    have ok : legal (joined x y) = true := by
      apply (every_iff _).mpr
      intro i
      change allowed (union (x i) (y i)) = true
      cases e : allowed (union (x i) (y i)) with
      | true => rfl
      | false => exact False.elim (no ⟨i, (localEq i).mp e⟩)
    exact Bool.noConfusion (bad.symm.trans ok)
  · rintro ⟨i, bad⟩
    cases e : legal (joined x y) with
    | false => rfl
    | true => exact Bool.noConfusion (((localEq i).mpr bad).symm.trans (legal_at e i))

theorem lost_formula (x y : Bag n) :
    sizeA (folded x y) + lost x y = sizeA x + sizeA y := by
  unfold sizeA lost
  rw [← total_add, ← total_add]
  exact congrArg total (funext fun i => deficit (x i) (y i))

theorem lost_terms (x y : Bag n) :
    lost x y = total (fun i => overlap (x i) (y i)) + total (fun i => removed (x i) (y i)) :=
  total_add _ _

theorem degree_formula {x y : Bag n} (h : compatible x y = true) :
    degreeSum (folded x y) + lost x y = degreeSum x + degreeSum y := by
  unfold degreeSum lost
  rw [← total_add, ← total_add]
  exact congrArg total (funext fun i => degree_deficit (x i) (y i) (clear_at h i))

theorem layer_iff {x y : Bag n} (hx : legal x = true) (hy : legal y = true) :
    sizeA (folded x y) = sizeA x + sizeA y ↔
      disjointA x y = true ∧ legal (joined x y) = true := by
  have h := lost_formula x y
  have aux : sizeA (folded x y) = sizeA x + sizeA y ↔ lost x y = 0 := by omega
  rw [aux, lost, total_zero, disjointA, legal, every_iff, every_iff]
  constructor
  · intro h0
    have both (i : Fin n) := (zero_deficit _ _ (legal_at hx i) (legal_at hy i)).mp (h0 i)
    exact ⟨fun i => (both i).1, fun i => (both i).2⟩
  · rintro ⟨ha, ho⟩ i
    exact (zero_deficit _ _ (legal_at hx i) (legal_at hy i)).mpr ⟨ha i, ho i⟩

theorem degree_layer_iff {x y : Bag n} (h : compatible x y = true) :
    degreeSum (folded x y) = degreeSum x + degreeSum y ↔
      sizeA (folded x y) = sizeA x + sizeA y := by
  have ha := lost_formula x y
  have hd := degree_formula h
  omega

theorem fold_fixed {x y : Bag n} (h : legal (joined x y) = true) :
    folded x y = joined x y :=
  funext fun i => fixed _ (legal_at h i)

/-! ## Minimality under successively stronger support conditions -/

/-- Test legality, equal sizes of the B and C row sets, and even total degree. -/
def ordinary (x : Bag n) : Bool :=
  legal x && (sizeB x == sizeC x) && (degreeSum x % 2 == 0)

/-- Two legal bags have disjoint corresponding row sets but an illegal union. -/
def Bad (x y : Bag n) : Prop :=
  legal x = true ∧ legal y = true ∧ compatible x y = true ∧ legal (joined x y) = false

/-- The bag with a single site carrying the specified word. -/
def one (a : Word) : Bag 1 := fun _ => a
/-- The two-site bag with words a and b in that order. -/
def two (a b : Word) : Bag 2 := fun i => if i = 0 then a else b
/-- The three-site bag with words a, b and c in that order. -/
def three (a b c : Word) : Bag 3 := fun i => if i = 0 then a else if i = 1 then b else c

theorem ordinary_iff (x : Bag n) :
    ordinary x = true ↔ legal x = true ∧ sizeB x = sizeC x ∧ degreeSum x % 2 = 0 := by
  simp [ordinary, and_assoc]

theorem singleton : Bad (one 4) (one 2) ∧ disjointA (one 4) (one 2) = true ∧
    ordinary (one 4) = false ∧ ordinary (one 2) = false := by
  unfold Bad
  decide

theorem nonempty {x y : Bag n} (h : Bad x y) : 1 ≤ n := by
  obtain ⟨hx, hy, hc, bad⟩ := h
  obtain ⟨i, _⟩ := (obstruction_iff hx hy hc).mp bad
  have := i.isLt
  omega

theorem one_ordinary : ∀ v : Word, ordinary (one v) = true ↔ v = 0 ∨ v = 7 := by decide

theorem no_one (x y : Bag 1) (hx : ordinary x = true) (hy : ordinary y = true) :
    legal (joined x y) = true := by
  have eq (z : Bag 1) : z = one (z 0) := by
    funext i
    have hi := (by decide : ∀ j : Fin 1, j = 0) i
    rw [hi] <;> rfl
  have ax := (one_ordinary _).mp ((congrArg ordinary (eq x)).symm.trans hx)
  have ay := (one_ordinary _).mp ((congrArg ordinary (eq y)).symm.trans hy)
  rw [eq x, eq y]
  rcases ax with ax | ax <;> rcases ay with ay | ay <;> rw [ax, ay] <;> rfl

theorem two_witness : Bad (two 4 4) (two 2 5) ∧
    ordinary (two 4 4) = true ∧ ordinary (two 2 5) = true ∧
    disjointA (two 4 4) (two 2 5) = false := by
  unfold Bad
  decide

theorem at_least_two {x y : Bag n} (bad : Bad x y) (hx : ordinary x = true)
    (hy : ordinary y = true) : 2 ≤ n := by
  have lo := nonempty bad
  by_cases h : n = 1
  · subst n
    exact Bool.noConfusion (bad.2.2.2.symm.trans (no_one x y hx hy))
  · omega

/-- The other site of a two-site bag. -/
def other (i : Fin 2) : Fin 2 := if i = 0 then 1 else 0

theorem ordinary_other {x : Bag 2} (h : ordinary x = true) (i : Fin 2) :
    ordinary (two (x i) (x (other i))) = true := by
  have eq : two (x 0) (x 1) = x := by
    funext j
    rcases (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) j with rfl | rfl <;> rfl
  have h01 := (congrArg ordinary eq).trans h
  rcases (by decide : ∀ z : Fin 2, z = 0 ∨ z = 1) i with rfl | rfl
  · exact h01
  · have swap : ∀ a b : Word, ordinary (two a b) = ordinary (two b a) := by decide
    exact (swap (x 1) (x 0)).trans h01

theorem second_site : ∀ v : Word,
    (ordinary (two 4 v) = true ↔ v = 4 ∨ v = 3) ∧
    (ordinary (two 2 v) = true ↔ v = 5) := by decide

theorem no_two_disjoint {x y : Bag 2} (bad : Bad x y) (hx : ordinary x = true)
    (hy : ordinary y = true) (ha : disjointA x y = true) : False := by
  obtain ⟨lx, ly, hc, out⟩ := bad
  obtain ⟨i, hi⟩ := (obstruction_iff lx ly hc).mp out
  have ax := ordinary_other hx i
  have ay := ordinary_other hy i
  have rows := clear_at hc (other i)
  have sep : apart (x (other i)) (y (other i)) = true := (every_iff _).mp ha _
  have splitClash : ∀ a b : Word, clash a b = true →
      (a = 4 ∧ b = 2) ∨ (a = 2 ∧ b = 4) := by decide
  rcases splitClash _ _ hi with ⟨xi, yi⟩ | ⟨xi, yi⟩
  · rw [xi] at ax
    rw [yi] at ay
    have ey := (second_site _).2.mp ay
    rcases (second_site _).1.mp ax with ex | ex
    · rw [ex, ey] at sep
      exact (by decide : apart 4 5 ≠ true) sep
    · rw [ex, ey] at rows
      exact (by decide : clear 3 5 ≠ true) rows
  · rw [xi] at ax
    rw [yi] at ay
    have ex := (second_site _).2.mp ax
    rcases (second_site _).1.mp ay with ey | ey
    · rw [ex, ey] at sep
      exact (by decide : apart 5 4 ≠ true) sep
    · rw [ex, ey] at rows
      exact (by decide : clear 5 3 ≠ true) rows

theorem three_witness : Bad (three 4 0 4) (three 2 5 0) ∧
    ordinary (three 4 0 4) = true ∧ ordinary (three 2 5 0) = true ∧
    disjointA (three 4 0 4) (three 2 5 0) = true := by
  unfold Bad
  decide

theorem at_least_three {x y : Bag n} (bad : Bad x y) (hx : ordinary x = true)
    (hy : ordinary y = true) (ha : disjointA x y = true) : 3 ≤ n := by
  have lo := at_least_two bad hx hy
  by_cases h : n = 2
  · subst n
    exact False.elim (no_two_disjoint bad hx hy ha)
  · omega

/-! ## Both inversion signs in a bag product -/

/-- The number of row bits among B and C set in both words. -/
def charge (x y : Word) : Nat := bit (B x && B y) + bit (C x && C y)

theorem charge_symm : ∀ x y : Word, charge x y = charge y x := by decide

theorem charge_add (x y z : Word) (h : clear x y = true) :
    charge (combine x y) z = charge x z + charge y z := by
  have clean : ∀ v w : Word, clear v w = true →
      (B v && B w) = false ∧ (C v && C w) = false := by decide
  have add : ∀ p q t : Bool, (p && q) = false →
      bit ((p || q) && t) = bit (p && t) + bit (q && t) := by decide
  obtain ⟨hb, hc⟩ := clean x y h
  unfold charge
  rw [gradeB, gradeC, add _ _ _ hb, add _ _ _ hc]
  omega

/-- Sum the values at ordered pairs of sites whose second index is smaller. -/
def grid (f : Fin n → Fin n → Nat) : Nat :=
  total (fun i => total (fun j => if j.val < i.val then f i j else 0))

theorem grid_add (f g : Fin n → Fin n → Nat) :
    grid (fun i j => f i j + g i j) = grid f + grid g := by
  unfold grid
  rw [← total_add]
  apply congrArg total
  funext i
  rw [← total_add]
  apply congrArg total
  funext j
  by_cases h : j.val < i.val
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h, Nat.zero_add]

/-- The sum of B and C inversion counts with the left index greater than the right. -/
def inversions (x y : Bag n) := grid (fun i j => charge (x i) (y j))
/-- The integer sign given by the parity of the two row inversion counts combined. -/
def sign (x y : Bag n) : Int := (-1 : Int) ^ inversions x y

theorem inv_left {x y : Bag n} (z : Bag n) (h : compatible x y = true) :
    inversions (folded x y) z = inversions x z + inversions y z := by
  unfold inversions
  rw [← grid_add]
  exact congrArg grid (funext fun i => funext fun j => charge_add _ _ _ (clear_at h i))

theorem inv_right (x : Bag n) {y z : Bag n} (h : compatible y z = true) :
    inversions x (folded y z) = inversions x y + inversions x z := by
  unfold inversions
  rw [← grid_add]
  apply congrArg grid
  funext i j
  change charge (x i) (combine (y j) (z j)) = _
  rw [charge_symm (x i), charge_add _ _ _ (clear_at h j),
    charge_symm (y j), charge_symm (z j)]

theorem cocycle {x y z : Bag n} (hxy : compatible x y = true) (hyz : compatible y z = true) :
    sign x y * sign (folded x y) z = sign y z * sign x (folded y z) := by
  have h : inversions x y + inversions (folded x y) z =
      inversions y z + inversions x (folded y z) := by
    rw [inv_left z hxy, inv_right x hyz]
    omega
  unfold sign
  rw [← Int.pow_add, ← Int.pow_add, h]

theorem compatible_left (x y z : Bag n) :
    compatible (folded x y) z = true ↔ compatible x z = true ∧ compatible y z = true := by
  simp only [compatible, every_iff, folded, clear_left, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem compatible_right (x y z : Bag n) :
    compatible x (folded y z) = true ↔ compatible x y = true ∧ compatible x z = true := by
  simp only [compatible, every_iff, folded, clear_right, Bool.and_eq_true]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩,
    fun h i => ⟨h.1 i, h.2 i⟩⟩

theorem folded_assoc {x y z : Bag n} (hx : legal x = true) (hy : legal y = true)
    (hz : legal z = true) (hl : compatible (folded x y) z = true)
    (hr : compatible x (folded y z) = true) : folded (folded x y) z = folded x (folded y z) :=
  funext fun i => combine_assoc _ _ _ (legal_at hx i) (legal_at hy i) (legal_at hz i)
    (clear_at hl i) (clear_at hr i)

/-! ## Signed monomials. Zero is distinct from the all-zero word. -/

/-- A formal zero or an integer-weighted basis term indexed by a bag. -/
inductive Term (n : Nat) where
  /-- The formal zero term, distinct from a basis term of weight zero. -/
  | zero
  /-- A basis term with the specified integer weight and bag state. -/
  | basis (weight : Int) (state : Bag n)

/-- The term is the formal zero or has a legal bag, regardless of its weight. -/
def Supported : Term n → Prop
  | .zero => True
  | .basis _ x => legal x = true

/-- Use the given bag operation with weight equal to w times v times the row sign. -/
def monomial (op : Bag n → Bag n → Bag n) (w v : Int) (x y : Bag n) : Term n :=
  .basis (w * v * sign x y) (op x y)

/-- Literal signed product with ordinary union in the first coordinate. -/
def source13 : Term n → Term n → Term n
  | .basis w x, .basis v y => if compatible x y then monomial joined w v x y else .zero
  | _, _ => .zero

/-- The desired operation on allowed outputs of the fully disjoint product. -/
def target12 : Term n → Term n → Term n
  | .basis w x, .basis v y =>
    if compatible x y then
      if disjointA x y && legal (joined x y) then monomial joined w v x y else .zero
    else .zero
  | _, _ => .zero

/-- Fold word 6 onto word 2 at each site of a basis term without changing its weight. -/
def foldTerm : Term n → Term n
  | .zero => .zero
  | .basis w x => .basis w (fun i => rho (x i))

/-- The signed folded product, with incompatible bags giving the formal zero term. -/
def product : Term n → Term n → Term n
  | .basis w x, .basis v y => if compatible x y then monomial folded w v x y else .zero
  | _, _ => .zero

theorem product_is_fold (p q : Term n) : product p q = foldTerm (source13 p q) := by
  cases p with
  | zero => cases q <;> rfl
  | basis w x =>
    cases q with
    | zero => rfl
    | basis v y =>
      rw [product, source13]
      split <;> rfl

theorem product_closed {p q : Term n} (hp : Supported p) (hq : Supported q) :
    Supported (product p q) := by
  cases p with
  | zero => cases q <;> exact True.intro
  | basis w x =>
    cases q with
    | zero => exact True.intro
    | basis v y =>
      rw [product]
      split
      · exact legal_folded (x := x) (y := y) hp hq
      · exact True.intro

theorem zero_left (p : Term n) : product .zero p = .zero := by cases p <;> rfl
theorem zero_right (p : Term n) : product p .zero = .zero := by cases p <;> rfl

theorem weight_assoc {x y z : Bag n} (w v u : Int)
    (hxy : compatible x y = true) (hyz : compatible y z = true) :
    w * v * sign x y * u * sign (folded x y) z =
      w * (v * u * sign y z) * sign x (folded y z) := by
  rw [Int.mul_assoc (w * v) (sign x y) u, Int.mul_comm (sign x y) u,
    ← Int.mul_assoc (w * v) u (sign x y), Int.mul_assoc (w * v * u), cocycle hxy hyz]
  simp only [Int.mul_assoc]

theorem basis_assoc {x y z : Bag n} (w v u : Int)
    (hx : legal x = true) (hy : legal y = true) (hz : legal z = true) :
    product (product (.basis w x) (.basis v y)) (.basis u z) =
      product (.basis w x) (product (.basis v y) (.basis u z)) := by
  by_cases h : compatible x y = true ∧ compatible y z = true ∧ compatible x z = true
  · obtain ⟨hxy, hyz, hxz⟩ := h
    have hl := (compatible_left x y z).mpr ⟨hxz, hyz⟩
    have hr := (compatible_right x y z).mpr ⟨hxy, hxz⟩
    simp only [product, hxy, hyz, hl, hr, monomial, ite_true]
    rw [weight_assoc w v u hxy hyz, folded_assoc hx hy hz hl hr]
  · have l : product (product (.basis w x) (.basis v y)) (.basis u z) = .zero := by
      by_cases hxy : compatible x y = true
      · have no : ¬ compatible (folded x y) z = true := by
          intro g
          obtain ⟨hxz, hyz⟩ := (compatible_left _ _ _).mp g
          exact h ⟨hxy, hyz, hxz⟩
        simp only [product, monomial, ite_eq_left hxy, ite_eq_right no]
      · simp only [product, ite_eq_right hxy]
    rw [l]
    by_cases hyz : compatible y z = true
    · have no : ¬ compatible x (folded y z) = true := by
        intro g
        obtain ⟨hxy, hxz⟩ := (compatible_right _ _ _).mp g
        exact h ⟨hxy, hyz, hxz⟩
      simp only [product, monomial, ite_eq_left hyz, ite_eq_right no]
    · simp only [product, ite_eq_right hyz]

theorem product_assoc {p q r : Term n} (hp : Supported p) (hq : Supported q)
    (hr : Supported r) : product (product p q) r = product p (product q r) := by
  cases p with
  | zero => simp only [zero_left]
  | basis w x =>
    cases q with
    | zero => simp only [zero_left, zero_right]
    | basis v y =>
      cases r with
      | zero => simp only [zero_right]
      | basis u z => exact basis_assoc (x := x) (y := y) (z := z) w v u hp hq hr

/-! ## Layer extraction first on monomials, then on finite integer sums -/

/-- The term is the formal zero or has exactly d sites with bit A set. -/
def Homogeneous (d : Nat) : Term n → Prop
  | .zero => True
  | .basis _ x => sizeA x = d

/-- Keep basis terms with exactly d sites carrying bit A and send others to zero. -/
def slice (d : Nat) : Term n → Term n
  | .zero => .zero
  | .basis w x => if sizeA x = d then .basis w x else .zero

theorem term_layer {p q : Term n} {i j : Nat} (hp : Supported p) (hq : Supported q)
    (hi : Homogeneous i p) (hj : Homogeneous j q) :
    slice (i + j) (product p q) = target12 p q := by
  cases p with
  | zero => cases q <;> rfl
  | basis w x =>
    cases q with
    | zero => rfl
    | basis v y =>
      change legal x = true at hp
      change legal y = true at hq
      change sizeA x = i at hi
      change sizeA y = j at hj
      have eq : sizeA (folded x y) = i + j ↔
          (disjointA x y && legal (joined x y)) = true := by
        rw [Bool.and_eq_true, ← layer_iff hp hq, hi, hj]
      by_cases hc : compatible x y = true
      · simp only [product, target12, ite_eq_left hc, monomial, slice]
        by_cases h : sizeA (folded x y) = i + j
        · have both := eq.mp h
          rw [Bool.and_eq_true] at both
          have sameState := fold_fixed both.2
          rw [ite_eq_left h, ite_eq_left (eq.mp h), sameState]
        · have no : ¬ (disjointA x y && legal (joined x y)) = true :=
            fun he => h (eq.mpr he)
          rw [ite_eq_right h, ite_eq_right no]
      · simp only [product, target12, ite_eq_right hc, slice]

/-- A finite presentation of an integer array. Equal labels are added
    on coefficient lookup. In particular folding is not overwriting. -/
inductive Poly (n : Nat) where
  /-- A leaf of a finite sum, carrying a single term. -/
  | atom (t : Term n)
  /-- The formal sum of two finite presentations of integer arrays. -/
  | add (p q : Poly n)

/-- The predicate holds at every leaf of the given finite sum. -/
def All (P : Term n → Prop) : Poly n → Prop
  | .atom t => P t
  | .add p q => All P p ∧ All P q

/-- Apply a term map to each leaf while preserving the shape of the sum. -/
def mapTerms (f : Term n → Term n) : Poly n → Poly n
  | .atom t => .atom (f t)
  | .add p q => .add (mapTerms f p) (mapTerms f q)

/-- Distribute a binary term operation over all ordered pairs of leaves. -/
def expand (op : Term n → Term n → Term n) : Poly n → Poly n → Poly n
  | .atom t, p => mapTerms (op t) p
  | .add p q, r => .add (expand op p r) (expand op q r)

/-- The sum of the integer weights of all basis leaves at the specified bag. -/
def coeff (u : Bag n) : Poly n → Int
  | .atom .zero => 0
  | .atom (.basis w x) => if every (fun i => x i == u i) then w else 0
  | .add p q => coeff u p + coeff u q

theorem add_congr {p q p' q' : Poly n} (a : p = p') (b : q = q') :
    Poly.add p q = Poly.add p' q' := by rw [a, b]

theorem poly_closed {p q : Poly n} (hp : All Supported p) (hq : All Supported q) :
    All Supported (expand product p q) := by
  induction p with
  | add p s ih ihs => exact ⟨ih hp.1, ihs hp.2⟩
  | atom x =>
    induction q with
    | add q t ih it => exact ⟨ih hq.1, it hq.2⟩
    | atom y => exact product_closed (p := x) (q := y) hp hq

theorem poly_assoc {p q r : Poly n} (hp : All Supported p) (hq : All Supported q)
    (hr : All Supported r) :
    expand product (expand product p q) r = expand product p (expand product q r) := by
  induction p with
  | add p s ih ihs => exact add_congr (ih hp.1) (ihs hp.2)
  | atom x =>
    induction q with
    | add q t ih it => exact add_congr (ih hq.1) (it hq.2)
    | atom y =>
      induction r with
      | add r u ih iu => exact add_congr (ih hr.1) (iu hr.2)
      | atom z => exact congrArg Poly.atom (product_assoc (p := x) (q := y) (r := z) hp hq hr)

theorem poly_fold (p q : Poly n) :
    expand product p q = mapTerms foldTerm (expand source13 p q) := by
  induction p with
  | add p s ih ihs => exact add_congr ih ihs
  | atom x =>
    induction q with
    | add q t ih it => exact add_congr ih it
    | atom y => exact congrArg Poly.atom (product_is_fold x y)

theorem poly_layer {p q : Poly n} {i j : Nat} (hp : All Supported p) (hq : All Supported q)
    (hi : All (Homogeneous i) p) (hj : All (Homogeneous j) q) :
    mapTerms (slice (i + j)) (expand product p q) = expand target12 p q := by
  induction p with
  | add p s ih ihs => exact add_congr (ih hp.1 hi.1) (ihs hp.2 hi.2)
  | atom x =>
    induction q with
    | add q t ih it => exact add_congr (ih hq.1 hj.1) (it hq.2 hj.2)
    | atom y =>
      exact congrArg Poly.atom (term_layer (p := x) (q := y) (i := i) (j := j) hp hq hi hj)

theorem coefficient_layer {p q : Poly n} {i j : Nat} (hp : All Supported p)
    (hq : All Supported q) (hi : All (Homogeneous i) p) (hj : All (Homogeneous j) q)
    (u : Bag n) :
    coeff u (mapTerms (slice (i + j)) (expand product p q)) = coeff u (expand target12 p q) :=
  congrArg (coeff u) (poly_layer hp hq hi hj)

/-! ## Concrete signed coefficient checks

The short tables are specified explicitly as inputs.
The calculations below certify their products, independently of how child
tables are obtained by a particular decomposition algorithm.
-/

/-- The signed union requiring disjointness in each coordinate, with no output filter. -/
def source12 : Term n → Term n → Term n
  | .basis w x, .basis v y =>
    if disjointA x y then source13 (.basis w x) (.basis v y) else .zero
  | _, _ => .zero

/-- Present a list of weighted bags as a sum, retaining repeated bag states. -/
def rows : List (Int × Bag n) → Poly n
  | [] => .atom .zero
  | (w, x) :: xs => .add (.atom (.basis w x)) (rows xs)

theorem signed_singleton :
    coeff (one 6) (expand source13 (rows [(1, one 4)]) (rows [(1, one 2)])) = 1 ∧
    coeff (one 2) (expand product (rows [(1, one 4)]) (rows [(1, one 2)])) = 1 ∧
    coeff (one 2) (mapTerms (slice 1)
      (expand product (rows [(1, one 4)]) (rows [(1, one 2)]))) = 0 := by decide

/-- A zero coefficient is required at every forbidden output, for all
    finite integer sums of allowed input monomials. -/
def ClosesSupport (op : Term n → Term n → Term n) : Prop :=
  ∀ p q, All Supported p → All Supported q →
    ∀ u, legal u = false → coeff u (expand op p q) = 0

theorem forbidden_coeff {p : Poly n} (h : All Supported p)
    {u : Bag n} (hu : legal u = false) : coeff u p = 0 := by
  induction p with
  | add p q ih ihq =>
    rw [coeff, ih h.1, ihq h.2] <;> rfl
  | atom t =>
    cases t with
    | zero => rfl
    | basis w x =>
      change legal x = true at h
      have no : ¬ every (fun i => x i == u i) = true := by
        intro eq
        have wordEq : ∀ a b : Word, (a == b) = true → a = b := by decide
        have xu : x = u := funext fun i => wordEq _ _ ((every_iff _).mp eq i)
        rw [xu, hu] at h
        cases h
      rw [coeff, ite_eq_right no]

theorem literal_claim_false : ¬ ClosesSupport (source13 (n := 1)) := by
  intro h
  have h4 : All Supported (rows [(1, one 4)]) := ⟨rfl, True.intro⟩
  have h2 : All Supported (rows [(1, one 2)]) := ⟨rfl, True.intro⟩
  have zero := h _ _ h4 h2 (one 6) rfl
  exact (by decide : (1 : Int) ≠ 0) (signed_singleton.1.symm.trans zero)

theorem proposed_repair_closes (n : Nat) : ClosesSupport (product (n := n)) :=
  fun _ _ hp hq _ hu => forbidden_coeff (poly_closed hp hq) hu

theorem fold_adds :
    coeff (one 2) (mapTerms foldTerm (rows [(5, one 6), (-2, one 2)])) = 3 := by decide

/-- The six weighted two-site states specified for the single-edge input. -/
def edgeRows : List (Int × Bag 2) :=
  [(1, two 0 0), (1, two 4 4), (1, two 3 4), (1, two 4 3),
   (-1, two 2 5), (-1, two 5 2)]

/-- The five weighted two-site states specified for the path input. -/
def pathRows : List (Int × Bag 2) :=
  [(2, two 4 4), (1, two 3 4), (1, two 4 3), (-1, two 2 5), (-1, two 5 2)]

/-- The six weighted states for edge xz with the unused middle site y set to word 0. -/
def xzRows : List (Int × Bag 3) :=
  [(1, three 0 0 0), (1, three 4 0 4), (1, three 3 0 4), (1, three 4 0 3),
   (-1, three 2 0 5), (-1, three 5 0 2)]

/-- The six weighted states for edge xy with the unused last site z set to word 0. -/
def xyRows : List (Int × Bag 3) :=
  [(1, three 0 0 0), (1, three 4 4 0), (1, three 3 4 0), (1, three 4 3 0),
   (-1, three 2 5 0), (-1, three 5 2 0)]

theorem checked_inputs :
    edgeRows.all (fun t => ordinary t.2) = true ∧
    pathRows.all (fun t => ordinary t.2) = true ∧
    xzRows.all (fun t => ordinary t.2) = true ∧
    xyRows.all (fun t => ordinary t.2) = true := by decide

theorem two_signed :
    legal (two 6 5) = false ∧
    coeff (two 6 5) (expand source13 (rows edgeRows) (rows pathRows)) = -3 := by decide

theorem three_signed :
    legal (three 6 5 4) = false ∧
    coeff (three 6 5 4) (expand source12 (rows xzRows) (rows xyRows)) = -1 := by decide

theorem inversion_examples :
    sign (two 4 2) (two 2 4) = -1 ∧ sign (two 4 3) (two 3 4) = 1 := by decide

end ClosureExample
end
