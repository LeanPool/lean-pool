/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import Std

/-!
# Integral subset inversion on Boolean masks

A list of coordinates specifies the free directions of a Boolean cube.
Every other coordinate keeps its value, including forced ones. The
enumeration and signed sum formulas require a duplicate-free list. The
coordinate sweeps themselves are mutual inverses even on repeated lists.
All masks are functions Fin n → Bool, including the empty mask at n = 0.
-/

@[expose] public section
namespace ClosureMobius

/-- Boolean masks on n positions, including the unique mask when n is zero. -/
abbrev Bits (n : Nat) := Fin n → Bool
/-- Integer tables indexed by Boolean masks. -/
abbrev Table (n : Nat) := Bits n → Int

variable {n : Nat}

/-- Every set bit of y is also a set bit of x. -/
def Included (y x : Bits n) : Prop := ∀ i, y i = true → x i = true

/-- The mask obtained from x by clearing bit i. -/
def off (i : Fin n) (x : Bits n) : Bits n :=
  fun j => if j = i then false else x j

theorem off_self (i : Fin n) (x : Bits n) : off i x i = false :=
  ite_eq_left rfl

theorem off_other (x : Bits n) {i j : Fin n} (h : j ≠ i) : off i x j = x j :=
  ite_eq_right h

theorem off_comm (i j : Fin n) (x : Bits n) : off i (off j x) = off j (off i x) := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [off]
  · by_cases hj : k = j
    · subst k
      simp [off]
    · simp [off, hi, hj]

/-! ## Exactly one copy of each admissible submask -/

/-- The first branch retains the coordinate. The second clears a one. -/
def down : List (Fin n) → Bits n → List (Bits n)
  | [], x => [x]
  | i :: dirs, x => if x i then down dirs x ++ down dirs (off i x) else down dirs x

theorem down_cons (i : Fin n) (dirs : List (Fin n)) (x y : Bits n) :
    y ∈ down (i :: dirs) x ↔ y ∈ down dirs x ∨ x i = true ∧ y ∈ down dirs (off i x) := by
  cases hx : x i <;> simp [down, hx]

theorem mem_down (dirs : List (Fin n)) (x y : Bits n) :
    y ∈ down dirs x ↔ Included y x ∧ ∀ i, i ∉ dirs → y i = x i := by
  induction dirs generalizing x with
  | nil =>
    rw [down, List.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨fun _ h => h, fun _ _ => rfl⟩
    · rintro ⟨_, he⟩
      exact funext fun i => he i (by simp)
  | cons i dirs ih =>
    rw [down_cons, ih x, ih (off i x)]
    constructor
    · rintro (⟨sub, same⟩ | ⟨_, sub, same⟩)
      · exact ⟨sub, fun j hj => same j (fun e => hj (List.mem_cons_of_mem _ e))⟩
      · constructor
        · intro j hy
          have e := sub j hy
          by_cases eq : j = i
          · subst j
            rw [off_self] at e
            cases e
          · rw [off_other x eq] at e
            exact e
        · intro j hj
          have hj' : j ≠ i ∧ j ∉ dirs :=
            ⟨fun e => hj (List.mem_cons.mpr (Or.inl e)),
              fun e => hj (List.mem_cons_of_mem _ e)⟩
          exact (same j hj'.2).trans (off_other x hj'.1)
    · rintro ⟨sub, same⟩
      by_cases eq : y i = x i
      · refine Or.inl ⟨sub, ?_⟩
        intro j hj
        by_cases ji : j = i
        · subst j
          exact eq
        · exact same j (by simp [ji, hj])
      · have bits : ∀ a b : Bool, (a = true → b = true) → a ≠ b →
            b = true ∧ a = false := by decide
        obtain ⟨hx, hy⟩ := bits _ _ (sub i) eq
        refine Or.inr ⟨hx, ?_, ?_⟩
        · intro j h
          by_cases ji : j = i
          · subst j
            rw [hy] at h
            cases h
          · rw [off_other x ji]
            exact sub j h
        · intro j hj
          by_cases ji : j = i
          · subst j
            exact hy.trans (off_self i x).symm
          · rw [off_other x ji]
            exact same j (by simp [ji, hj])

theorem down_nodup (dirs : List (Fin n)) (hn : dirs.Nodup) : ∀ x : Bits n, (down dirs x).Nodup := by
  induction dirs with
  | nil =>
    intro x
    simp [down]
  | cons i dirs ih =>
    intro x
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hn
    rw [down]
    split
    · rename_i hx
      refine List.nodup_append.mpr ⟨ih nd x, ih nd (off i x), ?_⟩
      intro y hy z hz eq
      have left := ((mem_down dirs x y).mp hy).2 i fresh
      have right := ((mem_down dirs (off i x) z).mp hz).2 i fresh
      rw [off_self] at right
      exact Bool.noConfusion (right.symm.trans
        ((congrFun eq i).symm.trans (left.trans hx)))
    · exact ih nd x

/-! ## One-coordinate operations, on integer arrays with arbitrary signs -/

/-- In direction i add a times the value with that bit cleared. -/
def step (a : Int) (i : Fin n) (f : Table n) : Table n := fun x =>
  if x i then f x + a * f (off i x) else f x

theorem step_add (a b : Int) (i : Fin n) (f : Table n) :
    step a i (step b i f) = step (a + b) i f := by
  funext x
  cases hx : x i <;> simp [step, hx, off_self, Int.add_mul] <;> omega

theorem step_comm (a b : Int) (i j : Fin n) (f : Table n) :
    step a i (step b j f) = step b j (step a i f) := by
  by_cases hij : i = j
  · subst j
    rw [step_add, step_add, Int.add_comm a b]
  funext x
  cases hx : x i <;> cases hy : x j <;>
    simp [step, hx, hy, off_other x hij, off_other x (Ne.symm hij), off_comm j i x,
      Int.mul_add, ← Int.mul_assoc, Int.mul_comm a b] <;> omega

/-- The composition of the coordinate steps with the last listed step applied first. -/
def sweep (a : Int) : List (Fin n) → Table n → Table n
  | [], f => f
  | i :: dirs, f => step a i (sweep a dirs f)

theorem sweep_step (a b : Int) (dirs : List (Fin n)) (i : Fin n) (f : Table n) :
    sweep a dirs (step b i f) = step b i (sweep a dirs f) := by
  induction dirs with
  | nil => rfl
  | cons j dirs ih =>
    simp only [sweep, ih]
    exact step_comm a b j i (sweep a dirs f)

/-- Composition adds the parameters. No division is involved. -/
theorem sweep_add (a b : Int) (dirs : List (Fin n)) (f : Table n) :
    sweep a dirs (sweep b dirs f) = sweep (a + b) dirs f := by
  induction dirs with
  | nil => rfl
  | cons i dirs ih =>
    simp only [sweep]
    rw [sweep_step, step_add, ih]

theorem sweep_zero (dirs : List (Fin n)) (f : Table n) : sweep 0 dirs f = f := by
  induction dirs with
  | nil => rfl
  | cons i dirs ih =>
    rw [sweep, ih]
    funext x
    simp [step]

theorem sweep_inverse (a : Int) (dirs : List (Fin n)) (f : Table n) :
    sweep (-a) dirs (sweep a dirs f) = f ∧ sweep a dirs (sweep (-a) dirs f) = f := by
  have h₁ : -a + a = 0 := by omega
  have h₂ : a + -a = 0 := by omega
  rw [sweep_add, sweep_add, h₁, h₂, sweep_zero]
  exact ⟨rfl, rfl⟩

/-! ## Explicit formula for each entry -/

/-- The number of listed occurrences where x has a set bit and y has a clear bit. -/
def gap : List (Fin n) → Bits n → Bits n → Nat
  | [], _, _ => 0
  | i :: dirs, x, y => if x i && !(y i) then gap dirs x y + 1 else gap dirs x y

theorem gap_count (dirs : List (Fin n)) (x y : Bits n) :
    gap dirs x y = (dirs.filter (fun i => x i && !(y i))).length := by
  induction dirs with
  | nil => rfl
  | cons i dirs ih =>
    rw [gap, List.filter_cons, ih]
    split <;> rfl

theorem gap_off (dirs : List (Fin n)) (i : Fin n) (fresh : i ∉ dirs) (x y : Bits n) :
    gap dirs x y = gap dirs (off i x) y := by
  induction dirs with
  | nil => rfl
  | cons j dirs ih =>
    have good : i ≠ j ∧ i ∉ dirs :=
      ⟨fun e => fresh (List.mem_cons.mpr (Or.inl e)),
        fun e => fresh (List.mem_cons_of_mem _ e)⟩
    rw [gap, gap, off_other x (Ne.symm good.1), ih good.2]

/-- The sum of the table values over the listed masks, counting repetitions. -/
def total (ys : List (Bits n)) (f : Table n) : Int := (ys.map f).sum

theorem total_congr (ys : List (Bits n)) {f g : Table n}
    (h : ∀ y ∈ ys, f y = g y) : total ys f = total ys g := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    have tail := ih (fun z hz => h z (List.mem_cons_of_mem _ hz))
    unfold total at tail ⊢
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons,
      h y (List.mem_cons.mpr (Or.inl rfl)), tail]

theorem total_scale (a : Int) (ys : List (Bits n)) (f : Table n) :
    total ys (fun y => a * f y) = a * total ys f := by
  induction ys with
  | nil => simp [total]
  | cons y ys ih =>
    unfold total at ih ⊢
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]

theorem total_append (us vs : List (Bits n)) (f : Table n) :
    total (us ++ vs) f = total us f + total vs f := by
  simp only [total, List.map_append, List.sum_append]

/-- With no repeated directions, the coefficient of y is a raised to
the number of cleared bits of x. -/
theorem sweep_sum (a : Int) (f : Table n) (dirs : List (Fin n)) (hn : dirs.Nodup) :
    ∀ x : Bits n, sweep a dirs f x = total (down dirs x) (fun y => a ^ gap dirs x y * f y) := by
  induction dirs with
  | nil =>
    intro x
    simp [sweep, total, down, gap]
  | cons i dirs ih =>
    intro x
    obtain ⟨fresh, nd⟩ := List.nodup_cons.mp hn
    have left : total (down dirs x) (fun y => a ^ gap (i :: dirs) x y * f y) =
        sweep a dirs f x := by
      rw [ih nd x]
      apply total_congr
      intro y hy
      have same := ((mem_down dirs x y).mp hy).2 i fresh
      have no : (x i && !(y i)) = false := by
        rw [same]
        cases x i <;> rfl
      rw [gap, no] <;> rfl
    rw [sweep, step, down]
    by_cases hx : x i = true
    · have right : total (down dirs (off i x)) (fun y => a ^ gap (i :: dirs) x y * f y) =
          a * sweep a dirs f (off i x) := by
        rw [ih nd (off i x), ← total_scale]
        apply total_congr
        intro y hy
        have same := ((mem_down dirs (off i x) y).mp hy).2 i fresh
        have yes : (x i && !(y i)) = true := by rw [hx, same, off_self] <;> rfl
        rw [gap, yes, gap_off dirs i fresh x y]
        change a ^ (gap dirs (off i x) y + 1) * f y =
          a * (a ^ gap dirs (off i x) y * f y)
        rw [Int.pow_succ, Int.mul_comm _ a, Int.mul_assoc]
      simp only [ite_eq_left hx, total_append, left, right]
    · simp only [ite_eq_right hx, left]

/-! ## The full cube -/

/-- The list of all submasks of x, each appearing once. -/
def subsets (x : Bits n) : List (Bits n) := down (List.finRange n) x

theorem mem_subsets (x y : Bits n) : y ∈ subsets x ↔ Included y x := by
  rw [subsets, mem_down]
  exact ⟨fun h => h.1, fun h =>
    ⟨h, fun i hi => False.elim (hi (List.mem_finRange i))⟩⟩

theorem subsets_nodup (x : Bits n) : (subsets x).Nodup :=
  down_nodup _ (List.nodup_finRange n) x

/-- The subset zeta transform summing the table over all submasks of each mask. -/
def zeta (f : Table n) : Table n := sweep 1 (List.finRange n) f
/-- The integer inverse of the subset zeta transform on the full Boolean cube. -/
def mobius (g : Table n) : Table n := sweep (-1) (List.finRange n) g

private theorem one_exp (k : Nat) : (1 : Int) ^ k = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Int.pow_succ, ih, Int.mul_one]

theorem zeta_sum (f : Table n) (x : Bits n) : zeta f x = total (subsets x) f := by
  rw [zeta, sweep_sum 1 f _ (List.nodup_finRange n)]
  apply total_congr
  intro y _
  rw [one_exp, Int.one_mul]

/-- The exponent counts precisely the elements of x outside y. -/
theorem mobius_sum (g : Table n) (x : Bits n) :
    mobius g x = total (subsets x) (fun y =>
      (-1 : Int) ^ ((List.finRange n).filter (fun i => x i && !(y i))).length * g y) := by
  rw [mobius, sweep_sum (-1) g _ (List.nodup_finRange n)]
  apply total_congr
  intro y _
  rw [gap_count]

theorem mobius_zeta (f : Table n) : mobius (zeta f) = f :=
  (sweep_inverse 1 (List.finRange n) f).1

theorem zeta_mobius (g : Table n) : zeta (mobius g) = g :=
  (sweep_inverse 1 (List.finRange n) g).2

theorem inversion_iff (f g : Table n) :
    (∀ x, g x = total (subsets x) f) ↔
    (∀ x, f x = total (subsets x) (fun y =>
      (-1 : Int) ^ ((List.finRange n).filter (fun i => x i && !(y i))).length * g y)) := by
  constructor
  · intro h
    have eq : g = zeta f := funext fun x => (h x).trans (zeta_sum f x).symm
    intro x
    rw [← mobius_sum, eq, mobius_zeta]
  · intro h
    have eq : f = mobius g := funext fun x => (h x).trans (mobius_sum g x).symm
    intro x
    rw [← zeta_sum, eq, zeta_mobius]

/-! ## Free coordinates with forced zero or one on the complement -/

/-- The mask x agrees with the fixed mask at every position outside the free mask. -/
def Face (free fixed x : Bits n) : Prop :=
  ∀ i, free i = false → x i = fixed i

/-- The list of positions selected by the free mask. -/
def directions (free : Bits n) := (List.finRange n).filter free

theorem directions_nodup (free : Bits n) : (directions free).Nodup :=
  List.filter_sublist.nodup (List.nodup_finRange n)

theorem outside (free : Bits n) (i : Fin n) : i ∉ directions free ↔ free i = false := by
  cases hi : free i <;> simp [directions, hi, List.mem_finRange]

/-- All masks obtained from x by clearing any subset of its set bits at free positions. -/
def faceDown (free x : Bits n) := down (directions free) x

theorem faceDown_nodup (free x : Bits n) : (faceDown free x).Nodup :=
  down_nodup _ (directions_nodup free) x

theorem mem_faceDown {free fixed x : Bits n} (hx : Face free fixed x) (y : Bits n) :
    y ∈ faceDown free x ↔ Included y x ∧ Face free fixed y := by
  rw [faceDown, mem_down]
  constructor
  · rintro ⟨sub, same⟩
    exact ⟨sub, fun i hi => (same i ((outside free i).mpr hi)).trans (hx i hi)⟩
  · rintro ⟨sub, hy⟩
    refine ⟨sub, ?_⟩
    intro i hi
    have e := (outside free i).mp hi
    exact (hy i e).trans (hx i e).symm

/-- The subset zeta transform along free positions with all other bits held fixed. -/
def faceZeta (free : Bits n) (f : Table n) := sweep 1 (directions free) f
/-- The inverse subset transform along free positions with all other bits held fixed. -/
def faceMobius (free : Bits n) (g : Table n) := sweep (-1) (directions free) g

theorem faceZeta_sum (free : Bits n) (f : Table n) (x : Bits n) :
    faceZeta free f x = total (faceDown free x) f := by
  rw [faceZeta, sweep_sum 1 f _ (directions_nodup free)]
  apply total_congr
  intro y _
  rw [one_exp, Int.one_mul]

theorem faceMobius_sum (free : Bits n) (g : Table n) (x : Bits n) :
    faceMobius free g x = total (faceDown free x)
      (fun y => (-1 : Int) ^ gap (directions free) x y * g y) :=
  sweep_sum (-1) g _ (directions_nodup free) x

theorem face_inverse (free : Bits n) (f : Table n) :
    faceMobius free (faceZeta free f) = f ∧ faceZeta free (faceMobius free f) = f :=
  sweep_inverse 1 (directions free) f

/-- The input data need agree with the subset sums only on this face.
In particular values assigned to every other face are immaterial. -/
theorem recover_face {free fixed : Bits n} (f g : Table n)
    (h : ∀ y, Face free fixed y → g y = total (faceDown free y) f)
    (x : Bits n) (hx : Face free fixed x) : faceMobius free g x = f x := by
  calc
    faceMobius free g x = faceMobius free (faceZeta free f) x := by
      rw [faceMobius_sum, faceMobius_sum]
      apply total_congr
      intro y hy
      rw [h y ((mem_faceDown hx y).mp hy).2, faceZeta_sum]
    _ = f x := congrFun (face_inverse free f).1 x

/-! ## Reindex the same face by masks supported on the free sites -/

/-- The restriction of x to the free positions with zeros elsewhere. -/
def freePart (free x : Bits n) : Bits n := fun i => free i && x i

/-- The mask y will be restricted to a subset of free. -/
def attach (free fixed y : Bits n) : Bits n := fun i => (!(free i) && fixed i) || y i

theorem freePart_sub (free x : Bits n) : Included (freePart free x) free := by
  intro i hi
  rw [freePart, Bool.and_eq_true] at hi
  exact hi.1

theorem attach_face {free y : Bits n} (fixed : Bits n) (hy : Included y free) :
    Face free fixed (attach free fixed y) := by
  intro i hi
  have z : y i = false := by
    cases he : y i with
    | false => rfl
    | true => exact Bool.noConfusion (hi.symm.trans (hy i he))
  simp [attach, hi, z]

theorem attach_freePart {free fixed x : Bits n} (hx : Face free fixed x) :
    attach free fixed (freePart free x) = x := by
  funext i
  cases e : free i with
  | false => simp [attach, freePart, e, hx i e]
  | true => simp [attach, freePart, e]

theorem freePart_attach {free y : Bits n} (fixed : Bits n) (hy : Included y free) :
    freePart free (attach free fixed y) = y := by
  funext i
  have aux : ∀ a b c : Bool, (c = true → a = true) →
      (a && ((!a && b) || c)) = c := by decide
  exact aux (free i) (fixed i) (y i) (hy i)

theorem included_trans {x y z : Bits n} (h : Included x y) (g : Included y z) :
    Included x z := fun i hi => g i (h i hi)

/-- The subset sums of the table after adjoining the fixed bits outside the free mask. -/
def encode (free fixed : Bits n) (f : Table n) : Table n :=
  zeta (fun y => f (attach free fixed y))

/-- The inverse subset transform evaluated on the free part of each mask. -/
def decode (free : Bits n) (g : Table n) : Table n :=
  fun x => mobius g (freePart free x)

theorem encode_sum (free fixed : Bits n) (f : Table n) (x : Bits n) :
    encode free fixed f x = total (subsets x) (fun y => f (attach free fixed y)) :=
  zeta_sum _ _

theorem decode_encode {free fixed : Bits n} (f : Table n) (x : Bits n)
    (hx : Face free fixed x) : decode free (encode free fixed f) x = f x := by
  rw [decode, encode, mobius_zeta, attach_freePart hx]

theorem encode_decode {free : Bits n} (fixed : Bits n) (g : Table n) (x : Bits n)
    (hx : Included x free) : encode free fixed (decode free g) x = g x := by
  calc
    encode free fixed (decode free g) x = zeta (mobius g) x := by
      rw [encode_sum, zeta_sum]
      apply total_congr
      intro y hy
      have sub := included_trans ((mem_subsets x y).mp hy) hx
      rw [decode, freePart_attach fixed sub]
    _ = g x := congrFun (zeta_mobius g) x

/-- The transformed inputs may be specified only at X contained in free. -/
theorem recover_forced {free fixed : Bits n} (f g : Table n)
    (h : ∀ X, Included X free → g X = total (subsets X) (fun Y => f (attach free fixed Y)))
    (x : Bits n) (hx : Face free fixed x) : decode free g x = f x := by
  calc
    decode free g x = decode free (encode free fixed f) x := by
      unfold decode
      rw [mobius_sum, mobius_sum]
      apply total_congr
      intro y hy
      have sub := included_trans ((mem_subsets _ _).mp hy) (freePart_sub free x)
      rw [h y sub, encode_sum]
    _ = f x := decode_encode f x hx

/-! ## The first-coordinate fiber used by the six-state transform -/

/-- The complement of the symmetric difference of the row masks. -/
def equalRows (P Q : Bits n) : Bits n := fun i => P i == Q i

/-- The union of Y with the positions where Q is set and P is clear. -/
def firstSet (P Q Y : Bits n) : Bits n := fun i => (Q i && !(P i)) || Y i

theorem legal_face (P Q A : Bits n) :
    Face (equalRows P Q) Q A ↔ ∀ i, P i ≠ Q i → A i = Q i := by
  have test : ∀ p q : Bool, (p == q) = false ↔ p ≠ q := by decide
  exact ⟨fun h i hi => h i ((test _ _).mpr hi), fun h i hi => h i ((test _ _).mp hi)⟩

theorem firstSet_eq (P Q Y : Bits n) :
    firstSet P Q Y = attach (equalRows P Q) Q Y := by
  funext i
  have aux : ∀ p q y : Bool, ((q && !p) || y) = ((!(p == q) && q) || y) := by decide
  exact aux (P i) (Q i) (Y i)

/-- For a fixed pair P,Q, the block data are indexed by X outside
P △ Q. The phase is supplied by the block sign calculation. Only its
square on the valid indices is needed to remove it before inversion. -/
theorem recover_signed (P Q : Bits n) (f block phase : Table n)
    (unit : ∀ X, Included X (equalRows P Q) → phase X * phase X = 1)
    (given : ∀ X, Included X (equalRows P Q) →
      block X = phase X * total (subsets X) (fun Y => f (firstSet P Q Y)))
    (A : Bits n) (legal : ∀ i, P i ≠ Q i → A i = Q i) :
    mobius (fun X => phase X * block X) (freePart (equalRows P Q) A) = f A := by
  refine recover_forced (free := equalRows P Q) (fixed := Q)
    f (fun X => phase X * block X) ?_ A ((legal_face P Q A).mpr legal)
  intro X hx
  rw [given X hx, ← Int.mul_assoc, unit X hx, Int.one_mul]
  apply total_congr
  intro Y _
  rw [firstSet_eq]

/-! ## Exact legal summation domain and signed round trips -/

/-- D consists of all unequal-row positions and the free subset X. -/
def domain (P Q X : Bits n) : Bits n := fun i => !(equalRows P Q i) || X i

theorem domain_iff (P Q X A : Bits n) :
    Included A (domain P Q X) ↔ Included (freePart (equalRows P Q) A) X := by
  have test : ∀ a b c : Bool, (b = true → (!a || c) = true) ↔
      ((a && b) = true → c = true) := by decide
  constructor
  · intro h i
    exact (test (equalRows P Q i) (A i) (X i)).mp (h i)
  · intro h i
    exact (test (equalRows P Q i) (A i) (X i)).mpr (h i)

theorem firstSet_free {P Q Y : Bits n} (hy : Included Y (equalRows P Q)) :
    freePart (equalRows P Q) (firstSet P Q Y) = Y := by
  rw [firstSet_eq, freePart_attach Q hy]

/-- The list of first masks formed by adjoining Q minus P to each submask of X. -/
def firstSets (P Q X : Bits n) : List (Bits n) := (subsets X).map (firstSet P Q)

theorem mem_firstSets {P Q X : Bits n} (hx : Included X (equalRows P Q)) (A : Bits n) :
    A ∈ firstSets P Q X ↔ (∀ i, P i ≠ Q i → A i = Q i) ∧ Included A (domain P Q X) := by
  rw [firstSets, List.mem_map, ← legal_face, domain_iff]
  constructor
  · rintro ⟨Y, hy, rfl⟩
    have sub := (mem_subsets X Y).mp hy
    have good := included_trans sub hx
    rw [firstSet_eq, freePart_attach Q good]
    exact ⟨attach_face Q good, sub⟩
  · rintro ⟨legal, sub⟩
    refine ⟨freePart (equalRows P Q) A, (mem_subsets _ _).mpr sub, ?_⟩
    rw [firstSet_eq, attach_freePart legal]

theorem firstSets_nodup {P Q X : Bits n} (hx : Included X (equalRows P Q)) :
    (firstSets P Q X).Nodup := by
  have aux : ∀ ys : List (Bits n), ys.Nodup → (∀ y ∈ ys, Included y (equalRows P Q)) →
      (ys.map (firstSet P Q)).Nodup := by
    intro ys
    induction ys with
    | nil => exact fun _ _ => List.nodup_nil
    | cons y ys ih =>
      intro nd good
      obtain ⟨fresh, rest⟩ := List.nodup_cons.mp nd
      have gy := good y (List.mem_cons.mpr (Or.inl rfl))
      have tail : ∀ v ∈ ys, Included v (equalRows P Q) :=
        fun v hv => good v (List.mem_cons_of_mem _ hv)
      rw [List.map_cons]
      refine List.nodup_cons.mpr ⟨?_, ih rest tail⟩
      intro hit
      obtain ⟨v, hv, eq⟩ := List.mem_map.mp hit
      have ve : v = y := (firstSet_free (tail v hv)).symm.trans
        ((congrArg (freePart (equalRows P Q)) eq).trans (firstSet_free gy))
      exact fresh (ve ▸ hv)
  exact aux (subsets X) (subsets_nodup X)
    (fun y hy => included_trans ((mem_subsets X y).mp hy) hx)

theorem total_firstSets (P Q X : Bits n) (f : Table n) :
    total (firstSets P Q X) f = encode (equalRows P Q) Q f X := by
  rw [encode_sum]
  unfold firstSets total
  simp only [List.map_map, Function.comp_def, firstSet_eq]

/-- Values outside the indicated face or outside the block index domain
are deliberately unconstrained by the round-trip theorems. -/
def signedEncode (P Q : Bits n) (phase f : Table n) : Table n := fun X =>
  phase X * total (firstSets P Q X) f

/-- The Mobius inverse of phase-weighted data at the mask restricted to sites of agreement. -/
def signedDecode (P Q : Bits n) (phase g : Table n) : Table n :=
  decode (equalRows P Q) (fun X => phase X * g X)

theorem signed_left (P Q : Bits n) (phase f : Table n)
    (unit : ∀ X, Included X (equalRows P Q) → phase X * phase X = 1)
    (A : Bits n) (legal : ∀ i, P i ≠ Q i → A i = Q i) :
    signedDecode P Q phase (signedEncode P Q phase f) A = f A := by
  refine recover_signed P Q f (signedEncode P Q phase f) phase unit ?_ A legal
  intro X _
  simp only [signedEncode, total, firstSets, List.map_map, Function.comp_def]

theorem signed_right (P Q : Bits n) (phase g : Table n)
    (unit : ∀ X, Included X (equalRows P Q) → phase X * phase X = 1)
    (X : Bits n) (hx : Included X (equalRows P Q)) :
    signedEncode P Q phase (signedDecode P Q phase g) X = g X := by
  rw [signedEncode, total_firstSets, signedDecode, encode_decode Q _ X hx]
  rw [← Int.mul_assoc, unit X hx, Int.one_mul]

end ClosureMobius
end
