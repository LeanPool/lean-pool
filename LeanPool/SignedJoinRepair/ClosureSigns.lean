/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureExample

/-!
# Ordered inversion pairs and the signs in the block transform

Masks are characteristic functions on the original ordered bag. In a
block the exterior mask is e and the two interior row masks are b,c.
The sign of an ordinary join is ClosureExample.sign. The sign of a
transformed join is blockSign, including the exterior-to-interior crossing.
All masks may be empty. There is no adjacency assumption on the sites
of the interior mask D.
-/

@[expose] public section
namespace ClosureSigns
open ClosureExample

variable {n : Nat}

/-- A subset of the ordered bag represented by its Boolean membership function. -/
abbrev Mask (n : Nat) := Fin n → Bool

/-- The union of two masks on the same ordered bag. -/
def cup (X Y : Mask n) : Mask n := fun i => X i || Y i
/-- The two masks have no selected site in common. -/
def Apart (X Y : Mask n) : Prop := ∀ i, (X i && Y i) = false
/-- The number of sites selected by the mask. -/
def card (X : Mask n) := total (fun i => bit (X i))
/-- The number of pairs with the site in X strictly later than the site in Y. -/
def inv (X Y : Mask n) := grid (fun i j => bit (X i && Y j))
/-- The integer sign given by the parity of the inversion count from X to Y. -/
def I (X Y : Mask n) : Int := (-1 : Int) ^ inv X Y

theorem apart_symm {X Y : Mask n} (h : Apart X Y) : Apart Y X := by
  have swap : ∀ a b : Bool, (a && b) = (b && a) := by decide
  intro i
  rw [swap, h i]

theorem card_cup {X Y : Mask n} (h : Apart X Y) :
    card (cup X Y) = card X + card Y := by
  have add : ∀ a b : Bool, (a && b) = false → bit (a || b) = bit a + bit b := by decide
  unfold card
  rw [← total_add]
  exact congrArg total (funext fun i => add (X i) (Y i) (h i))

theorem inv_cup_left {X Y : Mask n} (h : Apart X Y) (Z : Mask n) :
    inv (cup X Y) Z = inv X Z + inv Y Z := by
  have add : ∀ a b c : Bool, (a && b) = false →
      bit ((a || b) && c) = bit (a && c) + bit (b && c) := by decide
  unfold inv
  rw [← grid_add]
  exact congrArg grid (funext fun i => funext fun j => add (X i) (Y i) (Z j) (h i))

theorem inv_cup_right (X : Mask n) {Y Z : Mask n} (h : Apart Y Z) :
    inv X (cup Y Z) = inv X Y + inv X Z := by
  have add : ∀ a b c : Bool, (b && c) = false →
      bit (a && (b || c)) = bit (a && b) + bit (a && c) := by decide
  unfold inv
  rw [← grid_add]
  exact congrArg grid (funext fun i => funext fun j => add (X i) (Y j) (Z j) (h j))

theorem total_transpose (f : Fin n → Fin n → Nat) :
    total (fun i => total (fun j => f i j)) = total (fun j => total (fun i => f i j)) := by
  have aux : ∀ xs : List (Fin n), (xs.map (fun i => total (f i))).sum =
      total (fun j => (xs.map (fun i => f i j)).sum) := by
    intro xs
    induction xs with
    | nil => exact ((total_zero (fun _ : Fin n => 0)).mpr (fun _ => rfl)).symm
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih, total_add]
  exact aux (List.finRange n)

theorem total_mul_right (f : Fin n → Nat) (c : Nat) :
    total (fun i => f i * c) = total f * c := by
  have aux : ∀ xs : List (Fin n), (xs.map (fun i => f i * c)).sum = (xs.map f).sum * c := by
    intro xs
    induction xs with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]
  exact aux _

theorem total_mul_left (c : Nat) (f : Fin n → Nat) :
    total (fun i => c * f i) = c * total f := by
  rw [Nat.mul_comm c (total f), ← total_mul_right]
  exact congrArg total (funext fun i => Nat.mul_comm c (f i))

theorem pair_split {i j : Fin n} (a b : Bool) (h : i = j → (a && b) = false) :
    (if j.val < i.val then bit (a && b) else 0) +
    (if i.val < j.val then bit (b && a) else 0) = bit a * bit b := by
  have prod : ∀ x y : Bool, bit (x && y) = bit x * bit y := by decide
  by_cases hi : j.val < i.val
  · have hj : ¬ i.val < j.val := by omega
    rw [ite_eq_left hi, ite_eq_right hj, Nat.add_zero, prod]
  by_cases hj : i.val < j.val
  · rw [ite_eq_right hi, ite_eq_left hj, Nat.zero_add, prod, Nat.mul_comm]
  have eq : i = j := Fin.ext (by omega)
  rw [ite_eq_right hi, ite_eq_right hj, ← prod, h eq] <;> rfl

theorem inv_swap {X Y : Mask n} (h : Apart X Y) :
    inv X Y + inv Y X = card X * card Y := by
  unfold inv grid card
  rw [total_transpose (fun i j : Fin n => if j.val < i.val then bit (Y i && X j) else 0),
    ← total_add, ← total_mul_right]
  apply congrArg total
  funext i
  rw [← total_add, ← total_mul_left]
  apply congrArg total
  funext j
  exact pair_split (i := i) (j := j) (X i) (Y j) (fun e => by subst j; exact h i)

/-! ## The crossing calculation for one family of rows -/

theorem crossing_count {X₁ X₂ E₁ E₂ : Mask n}
    (h₁ : Apart X₁ E₁) (h₂ : Apart X₂ E₂) (hx : Apart X₁ X₂)
    (he : Apart E₁ E₂) (cross : Apart E₁ X₂) :
    inv (cup X₁ E₁) (cup X₂ E₂) + inv (cup X₁ X₂) (cup E₁ E₂) =
      inv X₁ X₂ + inv E₁ E₂ + inv X₁ E₁ + inv X₂ E₂ +
        card E₁ * card X₂ + 2 * inv X₁ E₂ := by
  rw [inv_cup_left h₁, inv_cup_left hx, inv_cup_right X₁ h₂,
    inv_cup_right E₁ h₂, inv_cup_right X₁ he, inv_cup_right X₂ he,
    ← inv_swap cross]
  omega

theorem even_power (k t : Nat) : (-1 : Int) ^ (k + 2*t) = (-1 : Int) ^ k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have sq : (-1 : Int) ^ 2 = 1 := by decide
    rw [Nat.mul_succ, ← Nat.add_assoc, Int.pow_add, ih, sq, Int.mul_one]

theorem crossing_sign {X₁ X₂ E₁ E₂ : Mask n}
    (h₁ : Apart X₁ E₁) (h₂ : Apart X₂ E₂) (hx : Apart X₁ X₂)
    (he : Apart E₁ E₂) (cross : Apart E₁ X₂) :
    I (cup X₁ E₁) (cup X₂ E₂) * I (cup X₁ X₂) (cup E₁ E₂) =
      I X₁ X₂ * I E₁ E₂ * I X₁ E₁ * I X₂ E₂ * (-1 : Int) ^ (card E₁ * card X₂) := by
  unfold I
  simp only [← Int.pow_add]
  rw [crossing_count h₁ h₂ hx he cross, even_power]

/-! ## Block indices and the two row projections -/

/-- A block index consisting of one exterior mask and two interior row masks. -/
structure Block (n : Nat) where
  /-- The exterior mask of the block index. -/
  e : Mask n
  /-- The interior mask for the B row. -/
  b : Mask n
  /-- The interior mask for the C row. -/
  c : Mask n

/-- Take the union of two block indices separately in each mask. -/
def merge (p q : Block n) : Block n := ⟨cup p.e q.e, cup p.b q.b, cup p.c q.c⟩

/-- Test that the two indices have disjoint masks in each corresponding position. -/
def can (p q : Block n) := every fun i =>
  !((p.e i && q.e i) || (p.b i && q.b i) || (p.c i && q.c i))

theorem can_iff (p q : Block n) :
    can p q = true ↔ Apart p.e q.e ∧ Apart p.b q.b ∧ Apart p.c q.c := by
  have tests : ∀ a b c : Bool, (!(a || b || c)) = true ↔
      a = false ∧ b = false ∧ c = false := by decide
  rw [can, every_iff]
  constructor
  · intro h
    have site (i : Fin n) := (tests _ _ _).mp (h i)
    exact ⟨fun i => (site i).1, fun i => (site i).2.1, fun i => (site i).2.2⟩
  · rintro ⟨he, hb, hc⟩ i
    exact (tests _ _ _).mpr ⟨he i, hb i, hc i⟩

/-- The product of the inversion signs from each interior row to the exterior mask. -/
def phase (p : Block n) := I p.b p.e * I p.c p.e

/-- The row inversion signs times the sign of left exterior crossings with right rows. -/
def blockSign (p q : Block n) : Int :=
  I p.b q.b * I p.c q.c * (-1 : Int) ^ (card p.e * (card q.b + card q.c))

/-- The mask of sites where the bag has bit B set. -/
def rowsB (x : Bag n) : Mask n := fun i => B (x i)
/-- The mask of sites where the bag has bit C set. -/
def rowsC (x : Bag n) : Mask n := fun i => C (x i)

theorem inv_rows (x y : Bag n) :
    inversions x y = inv (rowsB x) (rowsB y) + inv (rowsC x) (rowsC y) := by
  unfold inv
  rw [← grid_add] <;> rfl

theorem sign_rows (x y : Bag n) :
    sign x y = I (rowsB x) (rowsB y) * I (rowsC x) (rowsC y) := by
  rw [sign, inv_rows, Int.pow_add] <;> rfl

/-- The sites selected by X that lie in D. -/
def inside (D X : Mask n) : Mask n := fun i => D i && X i
/-- The sites selected by X that lie outside D. -/
def outside (D X : Mask n) : Mask n := fun i => !(D i) && X i

/-- Use B outside D for the exterior mask and B and C inside D for the two rows. -/
def project (D : Mask n) (x : Bag n) : Block n :=
  ⟨outside D (rowsB x), inside D (rowsB x), inside D (rowsC x)⟩

/-- Accept any interior word and require bit A clear and bits B and C equal outside. -/
def shows (d : Bool) (w : Word) := d || (!(A w) && (B w == C w))
/-- Test that each site outside D has bit A clear and equal bits B and C. -/
def visible (D : Mask n) (x : Bag n) := every fun i => shows (D i) (x i)
/-- Test that every site belongs to the seven-state extension excluding word 1. -/
def sevenBag (x : Bag n) := every fun i => seven (x i)

/-- The exterior mask lies outside D and both interior row masks lie inside D. -/
def InBlock (D : Mask n) (p : Block n) : Prop :=
  ∀ i, (D i && p.e i) = false ∧ (!(D i) && p.b i) = false ∧ (!(D i) && p.c i) = false

theorem project_valid (D : Mask n) (x : Bag n) : InBlock D (project D x) := by
  have h : ∀ d b c : Bool, (d && (!d && b)) = false ∧
      (!d && (d && b)) = false ∧ (!d && (d && c)) = false := by decide
  exact fun i => h (D i) (B (x i)) (C (x i))

theorem inBlock_cross {D : Mask n} {p q : Block n} (hp : InBlock D p) (hq : InBlock D q) :
    Apart p.e q.b ∧ Apart p.e q.c := by
  have aux : ∀ d e a : Bool, (d && e) = false → (!d && a) = false → (e && a) = false := by
    decide
  exact ⟨fun i => aux _ _ _ (hp i).1 (hq i).2.1, fun i => aux _ _ _ (hp i).1 (hq i).2.2⟩

theorem split_B (D : Mask n) (x : Bag n) :
    rowsB x = cup (project D x).b (project D x).e := by
  have h : ∀ d b : Bool, b = ((d && b) || (!d && b)) := by decide
  exact funext fun i => h (D i) (B (x i))

theorem split_C {D : Mask n} {x : Bag n} (h : visible D x = true) :
    rowsC x = cup (project D x).c (project D x).e := by
  have aux : ∀ (d : Bool) (w : Word), shows d w = true →
      C w = ((d && C w) || (!d && B w)) := by decide
  exact funext fun i => aux (D i) (x i) ((every_iff _).mp h i)

theorem block_ext {p q : Block n} (he : p.e = q.e) (hb : p.b = q.b) (hc : p.c = q.c) :
    p = q := by
  cases p
  cases q
  simp_all

theorem project_joined (D : Mask n) (x y : Bag n) :
    project D (joined x y) = merge (project D x) (project D y) := by
  have dist : ∀ d a b : Bool, (d && (a || b)) = ((d && a) || (d && b)) := by decide
  apply block_ext <;> funext i <;>
    simp only [project, merge, cup, outside, inside, rowsB, rowsC, joined, Repair.unionB,
      Repair.unionC, dist]

/-- Fold every occurrence of word 6 in a bag onto word 2. -/
def foldBag (x : Bag n) : Bag n := fun i => Repair.rho (x i)

theorem project_fold (D : Mask n) (x : Bag n) :
    project D (foldBag x) = project D x := by
  have hb : ∀ w : Word, B (Repair.rho w) = B w := by decide
  have hc : ∀ w : Word, C (Repair.rho w) = C w := by decide
  have rb : rowsB (foldBag x) = rowsB x := funext fun i => hb (x i)
  have rc : rowsC (foldBag x) = rowsC x := funext fun i => hc (x i)
  rw [project, project, rb, rc]

theorem visible_fold (D : Mask n) (x : Bag n) :
    visible D (foldBag x) = visible D x := by
  have aux : ∀ (d : Bool) (w : Word), shows d (Repair.rho w) = shows d w := by decide
  exact congrArg every (funext fun i => aux (D i) (x i))

theorem project_folded (D : Mask n) (x y : Bag n) :
    project D (folded x y) = merge (project D x) (project D y) :=
  (project_fold D (joined x y)).trans (project_joined D x y)

theorem visible_folded (D : Mask n) (x y : Bag n) :
    visible D (folded x y) = visible D (joined x y) :=
  visible_fold D (joined x y)

/-! ## Compatibility of the two indexing conditions -/

theorem legal_seven {x : Bag n} (hx : legal x = true) : sevenBag x = true :=
  (every_iff _).mpr (fun i => Repair.sub _ (legal_at hx i))

/-- Check B disjointness at this site and require C disjointness only in the interior. -/
def siteCan (d : Bool) (x y : Word) :=
  !(((!d && B x) && (!d && B y)) || ((d && B x) && (d && B y)) ||
    ((d && C x) && (d && C y)))

theorem site_compatibility : ∀ (d : Bool) (x y : Word),
    seven x = true → seven y = true →
    (Source.clear x y = true ∧ shows d (Source.union x y) = true ↔
      shows d x = true ∧ shows d y = true ∧ siteCan d x y = true) := by decide

theorem compatibility {x y : Bag n} (D : Mask n) (hx : sevenBag x = true)
    (hy : sevenBag y = true) :
    compatible x y = true ∧ visible D (joined x y) = true ↔
      visible D x = true ∧ visible D y = true ∧ can (project D x) (project D y) = true := by
  have site (i : Fin n) := site_compatibility (D i) (x i) (y i)
    ((every_iff _).mp hx i) ((every_iff _).mp hy i)
  constructor
  · rintro ⟨hc, hv⟩
    have both (i : Fin n) := (site i).mp ⟨clear_at hc i, (every_iff _).mp hv i⟩
    exact ⟨(every_iff _).mpr (fun i => (both i).1),
      (every_iff _).mpr (fun i => (both i).2.1),
      (every_iff _).mpr (fun i => (both i).2.2)⟩
  · rintro ⟨vx, vy, hc⟩
    have both (i : Fin n) := (site i).mpr
      ⟨(every_iff _).mp vx i, (every_iff _).mp vy i, (every_iff _).mp hc i⟩
    exact ⟨(every_iff _).mpr (fun i => (both i).1), (every_iff _).mpr (fun i => (both i).2)⟩

theorem compatibility_folded {x y : Bag n} (D : Mask n) (hx : legal x = true)
    (hy : legal y = true) :
    compatible x y = true ∧ visible D (folded x y) = true ↔
      visible D x = true ∧ visible D y = true ∧ can (project D x) (project D y) = true := by
  rw [visible_folded]
  exact compatibility D (legal_seven hx) (legal_seven hy)

theorem excluded_site :
    Source.clear 1 2 = true ∧ shows false (Source.union 1 2) = true ∧
      shows false 1 = false ∧ shows false 2 = false := by decide

/-! ## Both row families. The common exterior inversions occur twice. -/

theorem block_phase_count {D : Mask n} {p q : Block n} (hp : InBlock D p)
    (hq : InBlock D q) (hc : can p q = true) :
    (inv (cup p.b p.e) (cup q.b q.e) + inv (cup p.c p.e) (cup q.c q.e)) +
      (inv (cup p.b q.b) (cup p.e q.e) + inv (cup p.c q.c) (cup p.e q.e)) =
    (inv p.b p.e + inv p.c p.e + (inv q.b q.e + inv q.c q.e) +
      (inv p.b q.b + inv p.c q.c + card p.e * (card q.b + card q.c))) +
      2 * (inv p.e q.e + inv p.b q.e + inv p.c q.e) := by
  obtain ⟨he, hb, hr⟩ := (can_iff p q).mp hc
  obtain ⟨pb, pc⟩ := inBlock_cross hp hp
  obtain ⟨qb, qc⟩ := inBlock_cross hq hq
  obtain ⟨eb, ec⟩ := inBlock_cross hp hq
  have b := crossing_count (apart_symm pb) (apart_symm qb) hb he eb
  have c := crossing_count (apart_symm pc) (apart_symm qc) hr he ec
  rw [Nat.mul_add (card p.e)]
  omega

theorem block_phase {D : Mask n} {p q : Block n} (hp : InBlock D p)
    (hq : InBlock D q) (hc : can p q = true) :
    (I (cup p.b p.e) (cup q.b q.e) * I (cup p.c p.e) (cup q.c q.e)) *
      phase (merge p q) = phase p * phase q * blockSign p q := by
  simp only [phase, blockSign, merge, I, ← Int.pow_add]
  rw [block_phase_count hp hq hc, even_power]

theorem phase_identity {D : Mask n} {x y : Bag n} (hx : visible D x = true)
    (hy : visible D y = true) (hc : can (project D x) (project D y) = true) :
    sign x y * phase (project D (joined x y)) =
      phase (project D x) * phase (project D y) * blockSign (project D x) (project D y) := by
  rw [sign_rows, split_B D x, split_B D y, split_C hx, split_C hy, project_joined]
  exact block_phase (project_valid D x) (project_valid D y) hc

theorem phase_folded {D : Mask n} {x y : Bag n} (hx : visible D x = true)
    (hy : visible D y = true) (hc : can (project D x) (project D y) = true) :
    sign x y * phase (project D (folded x y)) =
      phase (project D x) * phase (project D y) * blockSign (project D x) (project D y) := by
  rw [project_folded, ← project_joined]
  exact phase_identity hx hy hc

theorem phase_square (p : Block n) : phase p * phase p = 1 := by
  have h := even_power 0 (inv p.b p.e + inv p.c p.e)
  have dup (a : Nat) : 2*a = a+a := by omega
  rw [Nat.zero_add, dup] at h
  simp only [phase, I, ← Int.pow_add]
  exact h

/-! ## A basis-level interface. A rejected term is zero, not a zero label. -/

/-- A formal zero or an integer-weighted basis term indexed by a block. -/
inductive BlockTerm (n : Nat) where
  /-- The formal zero block term, distinct from any weighted basis term. -/
  | zero
  /-- A basis term with the specified integer weight and block index. -/
  | basis (weight : Int) (index : Block n)

/-- Project visible terms with the block phase and send invisible terms to zero. -/
def image (D : Mask n) : Term n → BlockTerm n
  | .zero => .zero
  | .basis w x =>
    if visible D x then .basis (w * phase (project D x)) (project D x) else .zero

/-- Multiply compatible block terms by signed union and give zero on a mask conflict. -/
def times : BlockTerm n → BlockTerm n → BlockTerm n
  | .basis w p, .basis v q =>
    if can p q then .basis (w * v * blockSign p q) (merge p q) else .zero
  | _, _ => .zero

/-- The term is the formal zero or its bag avoids word 1 at every site. -/
def OnSeven : Term n → Prop
  | .zero => True
  | .basis _ x => sevenBag x = true

theorem supported_seven {p : Term n} (h : Supported p) : OnSeven p := by
  cases p with
  | zero => exact True.intro
  | basis _ x => exact legal_seven (x := x) h

theorem image_fold (D : Mask n) (t : Term n) : image D (foldTerm t) = image D t := by
  cases t with
  | zero => rfl
  | basis w x =>
    change image D (.basis w (foldBag x)) = _
    rw [image, visible_fold, project_fold] <;> rfl

theorem times_zero_left (p : BlockTerm n) : times .zero p = .zero := by cases p <;> rfl
theorem times_zero_right (p : BlockTerm n) : times p .zero = .zero := by cases p <;> rfl

theorem image_raw_basis (D : Mask n) (x y : Bag n) (w v : Int) :
    image D (source13 (.basis w x) (.basis v y)) =
      if compatible x y = true ∧ visible D (joined x y) = true then
        .basis (w * v * sign x y * phase (project D (joined x y))) (project D (joined x y))
      else .zero := by
  cases h : compatible x y <;> simp [source13, h, monomial, image]

theorem times_image_basis (D : Mask n) (x y : Bag n) (w v : Int) :
    times (image D (.basis w x)) (image D (.basis v y)) =
      if visible D x = true ∧ visible D y = true ∧ can (project D x) (project D y) = true then
        .basis ((w * phase (project D x)) * (v * phase (project D y)) *
          blockSign (project D x) (project D y)) (merge (project D x) (project D y))
      else .zero := by
  cases hx : visible D x <;> cases hy : visible D y <;> simp [image, times, hx, hy]

theorem weight_phase (w v s t a b c : Int) (h : s * t = a * b * c) :
    w * v * s * t = (w * a) * (v * b) * c := by
  rw [Int.mul_assoc (w * v) s t, h, ← Int.mul_assoc (w * v) (a * b) c,
    Int.mul_assoc w v (a * b), Int.mul_left_comm v a b, ← Int.mul_assoc w a (v * b)]

theorem image_basis {x y : Bag n} (D : Mask n) (w v : Int)
    (hx : sevenBag x = true) (hy : sevenBag y = true) :
    image D (source13 (.basis w x) (.basis v y)) =
      times (image D (.basis w x)) (image D (.basis v y)) := by
  rw [image_raw_basis, times_image_basis]
  by_cases h : visible D x = true ∧ visible D y = true ∧ can (project D x) (project D y) = true
  · have eq := phase_identity h.1 h.2.1 h.2.2
    have good := (compatibility D hx hy).mpr h
    rw [ite_eq_left good, ite_eq_left h, weight_phase w v _ _ _ _ _ eq, project_joined]
  · have bad : ¬ (compatible x y = true ∧ visible D (joined x y) = true) :=
      fun a => h ((compatibility D hx hy).mp a)
    rw [ite_eq_right bad, ite_eq_right h]

theorem image_source13 (D : Mask n) {p q : Term n} (hp : OnSeven p) (hq : OnSeven q) :
    image D (source13 p q) = times (image D p) (image D q) := by
  cases p with
  | zero =>
    have h := (times_zero_left (image D q)).symm
    cases q <;> exact h
  | basis w x =>
    cases q with
    | zero => exact (times_zero_right (image D (.basis w x))).symm
    | basis v y => exact image_basis (x := x) (y := y) D w v hp hq

theorem image_product (D : Mask n) {p q : Term n} (hp : Supported p) (hq : Supported q) :
    image D (product p q) = times (image D p) (image D q) := by
  rw [product_is_fold, image_fold]
  exact image_source13 D (supported_seven hp) (supported_seven hq)

/-! ## The block product is associative, including failed joins -/

theorem merge_valid {D : Mask n} {p q : Block n} (hp : InBlock D p) (hq : InBlock D q) :
    InBlock D (merge p q) := by
  have aux : ∀ d a b : Bool, (d && a) = false → (d && b) = false →
      (d && (a || b)) = false := by decide
  intro i
  exact ⟨aux _ _ _ (hp i).1 (hq i).1, aux _ _ _ (hp i).2.1 (hq i).2.1,
    aux _ _ _ (hp i).2.2 (hq i).2.2⟩

theorem merge_assoc (p q r : Block n) : merge (merge p q) r = merge p (merge q r) := by
  have aux : ∀ a b c : Bool, ((a || b) || c) = (a || (b || c)) := by decide
  apply block_ext <;> funext i <;> simp only [merge, cup, aux]

theorem apart_cup_left (X Y Z : Mask n) :
    Apart (cup X Y) Z ↔ Apart X Z ∧ Apart Y Z := by
  have aux : ∀ a b c : Bool, ((a || b) && c) = false ↔
      (a && c) = false ∧ (b && c) = false := by decide
  constructor
  · intro h
    have pair (i : Fin n) := (aux (X i) (Y i) (Z i)).mp (h i)
    exact ⟨fun i => (pair i).1, fun i => (pair i).2⟩
  · rintro ⟨ha, hb⟩ i
    exact (aux (X i) (Y i) (Z i)).mpr ⟨ha i, hb i⟩

theorem can_comm (p q : Block n) : can p q = true ↔ can q p = true := by
  rw [can_iff, can_iff]
  exact ⟨fun h => ⟨apart_symm h.1, apart_symm h.2.1, apart_symm h.2.2⟩,
    fun h => ⟨apart_symm h.1, apart_symm h.2.1, apart_symm h.2.2⟩⟩

theorem can_left (p q r : Block n) :
    can (merge p q) r = true ↔ can p r = true ∧ can q r = true := by
  simp only [can_iff, merge, apart_cup_left]
  constructor
  · rintro ⟨⟨pe, qe⟩, ⟨pb, qb⟩, ⟨pc, qc⟩⟩
    exact ⟨⟨pe, pb, pc⟩, ⟨qe, qb, qc⟩⟩
  · rintro ⟨⟨pe, pb, pc⟩, ⟨qe, qb, qc⟩⟩
    exact ⟨⟨pe, qe⟩, ⟨pb, qb⟩, ⟨pc, qc⟩⟩

theorem can_right (p q r : Block n) :
    can p (merge q r) = true ↔ can p q = true ∧ can p r = true := by
  rw [can_comm p (merge q r), can_left, can_comm q p, can_comm r p]

/-- The sum of row inversions and the left exterior size times the sum of right row sizes. -/
def blockCount (p q : Block n) :=
  inv p.b q.b + inv p.c q.c + card p.e * (card q.b + card q.c)

theorem blockSign_eq (p q : Block n) : blockSign p q = (-1 : Int) ^ blockCount p q := by
  simp only [blockSign, blockCount, I, ← Int.pow_add]

theorem count_left {p q : Block n} (h : can p q = true) (r : Block n) :
    blockCount (merge p q) r = blockCount p r + blockCount q r := by
  obtain ⟨he, hb, hc⟩ := (can_iff p q).mp h
  simp only [blockCount, merge, inv_cup_left hb, inv_cup_left hc, card_cup he, Nat.add_mul]
  omega

theorem count_right (p : Block n) {q r : Block n} (h : can q r = true) :
    blockCount p (merge q r) = blockCount p q + blockCount p r := by
  obtain ⟨_, hb, hc⟩ := (can_iff q r).mp h
  simp only [blockCount, merge, inv_cup_right p.b hb, inv_cup_right p.c hc,
    card_cup hb, card_cup hc, Nat.mul_add]
  omega

theorem block_cocycle {p q r : Block n} (hpq : can p q = true) (hqr : can q r = true) :
    blockSign p q * blockSign (merge p q) r = blockSign q r * blockSign p (merge q r) := by
  have count : blockCount p q + blockCount (merge p q) r =
      blockCount q r + blockCount p (merge q r) := by
    rw [count_left hpq, count_right _ hqr]
    omega
  simp only [blockSign_eq, ← Int.pow_add, count]

theorem block_weights {p q r : Block n} (a b c : Int) (hpq : can p q = true)
    (hqr : can q r = true) :
    a * b * blockSign p q * c * blockSign (merge p q) r =
      a * (b * c * blockSign q r) * blockSign p (merge q r) := by
  rw [Int.mul_assoc (a * b) (blockSign p q) c, Int.mul_comm (blockSign p q) c,
    ← Int.mul_assoc (a * b) c, Int.mul_assoc (a * b * c), block_cocycle hpq hqr]
  simp only [Int.mul_assoc]

theorem times_basis_assoc (p q r : Block n) (a b c : Int) :
    times (times (.basis a p) (.basis b q)) (.basis c r) =
      times (.basis a p) (times (.basis b q) (.basis c r)) := by
  by_cases h : can p q = true ∧ can p r = true ∧ can q r = true
  · obtain ⟨hpq, hpr, hqr⟩ := h
    have hl := (can_left p q r).mpr ⟨hpr, hqr⟩
    have hr := (can_right p q r).mpr ⟨hpq, hpr⟩
    simp only [times, hpq, hqr, hl, hr, ite_true]
    rw [block_weights a b c hpq hqr, merge_assoc]
  · have hl : times (times (.basis a p) (.basis b q)) (.basis c r) = .zero := by
      by_cases hpq : can p q = true
      · have no : ¬ can (merge p q) r = true :=
          fun e => h ⟨hpq, (can_left p q r).mp e⟩
        simp only [times, ite_eq_left hpq, ite_eq_right no]
      · simp only [times, ite_eq_right hpq]
    rw [hl]
    by_cases hqr : can q r = true
    · have no : ¬ can p (merge q r) = true := by
        intro e
        obtain ⟨hpq, hpr⟩ := (can_right p q r).mp e
        exact h ⟨hpq, hpr, hqr⟩
      simp only [times, ite_eq_left hqr, ite_eq_right no]
    · simp only [times, ite_eq_right hqr]

theorem times_assoc (p q r : BlockTerm n) : times (times p q) r = times p (times q r) := by
  cases p with
  | zero => simp only [times_zero_left]
  | basis a x =>
    cases q with
    | zero => simp only [times_zero_left, times_zero_right]
    | basis b y =>
      cases r with
      | zero => simp only [times_zero_right]
      | basis c z => exact times_basis_assoc x y z a b c

/-! ## The empty label and a sign check with both operand orders -/

/-- The mask selecting no site of an ordered bag of size m. -/
def emptyMask (m : Nat) : Mask m := fun _ => false
/-- The bag of size m with word 0 at every site. -/
def emptyBag (m : Nat) : Bag m := fun _ => 0
/-- The block index with all three masks empty. -/
def unitBlock (m : Nat) : Block m := ⟨emptyMask m, emptyMask m, emptyMask m⟩
/-- The multiplicative unit with weight one at the block of three empty masks. -/
def unitTerm (m : Nat) : BlockTerm m := .basis 1 (unitBlock m)

theorem card_empty (m : Nat) : card (emptyMask m) = 0 := by
  unfold card
  exact (total_zero _).mpr (fun _ => rfl)

theorem inv_empty_left (X : Mask n) : inv (emptyMask n) X = 0 := by
  unfold inv grid
  apply (total_zero _).mpr
  intro i
  apply (total_zero _).mpr
  intro j
  simp [emptyMask, bit]

theorem inv_empty_right (X : Mask n) : inv X (emptyMask n) = 0 := by
  unfold inv grid
  apply (total_zero _).mpr
  intro i
  apply (total_zero _).mpr
  intro j
  simp [emptyMask, bit]

theorem can_unit_left (p : Block n) : can (unitBlock n) p = true := by
  simp [can_iff, unitBlock, Apart, emptyMask]

theorem can_unit_right (p : Block n) : can p (unitBlock n) = true :=
  (can_comm _ _).mpr (can_unit_left p)

theorem merge_unit_left (p : Block n) : merge (unitBlock n) p = p := by
  apply block_ext <;> funext i <;> simp [merge, cup, unitBlock, emptyMask]

theorem merge_unit_right (p : Block n) : merge p (unitBlock n) = p := by
  apply block_ext <;> funext i <;> simp [merge, cup, unitBlock, emptyMask]

theorem blockSign_unit_left (p : Block n) : blockSign (unitBlock n) p = 1 := by
  simp [blockSign, unitBlock, I, inv_empty_left, card_empty]

theorem blockSign_unit_right (p : Block n) : blockSign p (unitBlock n) = 1 := by
  simp [blockSign, unitBlock, I, inv_empty_right, card_empty]

theorem times_unit_left (t : BlockTerm n) : times (unitTerm n) t = t := by
  cases t with
  | zero => rfl
  | basis w p => simp [unitTerm, times, can_unit_left, blockSign_unit_left, merge_unit_left]

theorem times_unit_right (t : BlockTerm n) : times t (unitTerm n) = t := by
  cases t with
  | zero => rfl
  | basis w p => simp [unitTerm, times, can_unit_right, blockSign_unit_right, merge_unit_right]

theorem image_unit (D : Mask n) : image D (.basis 1 (emptyBag n)) = unitTerm n := by
  have localBits : ∀ d : Bool, shows d 0 = true ∧ (!d && B 0) = false ∧
      (d && B 0) = false ∧ (d && C 0) = false := by decide
  have vis : visible D (emptyBag n) = true :=
    (every_iff _).mpr (fun i => (localBits (D i)).1)
  have proj : project D (emptyBag n) = unitBlock n :=
    block_ext (funext fun i => (localBits (D i)).2.1)
      (funext fun i => (localBits (D i)).2.2.1) (funext fun i => (localBits (D i)).2.2.2)
  rw [image, ite_eq_left vis, proj]
  simp [unitTerm, phase, unitBlock, I, inv_empty_left]

/-- The exterior row is at 0, the interior B-row at 1. The source
    inversion and the block crossing swap roles on reversing the pair. -/
theorem crossing_example :
    let D : Mask 2 := fun i => i == 1
    let x := two 3 0
    let y := two 0 2
    visible D x = true ∧ visible D y = true ∧ can (project D x) (project D y) = true ∧
    sign x y = 1 ∧ sign y x = -1 ∧ phase (project D (joined x y)) = -1 ∧
    blockSign (project D x) (project D y) = -1 ∧ blockSign (project D y) (project D x) = 1 := by
  decide

end ClosureSigns
end
