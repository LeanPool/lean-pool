/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Common

/-!
# Central binary twists giving Bol loops
-/

@[expose] public section

namespace BolDistance

/-- The last `k` binary coordinates, written as nested pairs. -/
abbrev Tail : Nat → Type
  | 0 => Unit
  | k + 1 => Bool × Tail k

instance tailDecEq : (k : Nat) → DecidableEq (Tail k)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | k + 1 => @instDecidableEqProd Bool (Tail k) inferInstance (tailDecEq k)

/-- Binary coordinate vectors with a distinguished first coordinate. -/
abbrev V (k : Nat) := Bool × Tail k
/-- The carrier of the binary twist, with its last coordinate used for the central factor. -/
abbrev Q (k : Nat) := V k × Bool

/-- The all-zero tail with the given number of binary coordinates. -/
def zeroTail : (k : Nat) → Tail k
  | 0 => ()
  | k + 1 => (false, zeroTail k)

/-- Coordinatewise exclusive-or on the tail. -/
def addTail : (k : Nat) → Tail k → Tail k → Tail k
  | 0, _, _ => ()
  | k + 1, x, y => (x.1 ^^ y.1, addTail k x.2 y.2)

/-- The zero vector in the base of the central extension. -/
def zeroV {k : Nat} : V k := (false, zeroTail k)
/-- Coordinatewise exclusive-or on base vectors. -/
def addV {k : Nat} (x y : V k) : V k := (x.1 ^^ y.1, addTail k x.2 y.2)
/-- The identity element shared by the normalized twists. -/
def identity {k : Nat} : Q k := (zeroV, false)

/-- The first basis vector of the base. -/
def p {k : Nat} : V k := (true, zeroTail k)
/-- The sum of the first two basis vectors of the base. -/
def q {k : Nat} : V (k+1) := (true, true, zeroTail k)

/-- The twist coefficient supported at one base vector. -/
def single {k : Nat} (t x : V k) : Bool := decide (x = t)
/-- The twist coefficient supported on the union of two singleton sets. -/
def double {k : Nat} (t u x : V k) : Bool := single t x || single u x

/-- A central binary twist of vector addition, using the first coordinate of the right input. -/
def twist {k : Nat} (h : V k → Bool) (x y : Q k) : Q k :=
  (addV x.1 y.1, (x.2 ^^ y.2) ^^ (h x.1 && y.1.1))

private theorem tail_zero_add (k) (t : Tail k) : addTail k (zeroTail k) t = t := by
  induction k with
  | zero => rfl
  | succ k ih => exact Prod.ext (Bool.false_xor _) (ih t.2)

private theorem tail_add_zero (k) (t : Tail k) : addTail k t (zeroTail k) = t := by
  induction k with
  | zero => rfl
  | succ k ih => exact Prod.ext (Bool.xor_false _) (ih t.2)

private theorem tail_add_self (k) (t : Tail k) : addTail k t t = zeroTail k := by
  induction k with
  | zero => rfl
  | succ k ih => exact Prod.ext (Bool.xor_self _) (ih t.2)

private theorem tail_cancel_left (k) (x y : Tail k) : addTail k x (addTail k x y) = y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact Prod.ext ((by decide : ∀ a b : Bool, (a ^^ (a ^^ b)) = b) x.1 y.1) (ih x.2 y.2)

private theorem tail_cancel_right (k) (x y : Tail k) : addTail k (addTail k x y) y = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact Prod.ext ((by decide : ∀ a b : Bool, ((a ^^ b) ^^ b) = a) x.1 y.1) (ih x.2 y.2)

private theorem tail_bol_aux (k) (x y z : Tail k) :
    addTail k x (addTail k y (addTail k x z)) = addTail k y z := by
  induction k with
  | zero => rfl
  | succ k ih =>
    exact Prod.ext ((by decide : ∀ a b c : Bool, (a ^^ (b ^^ (a ^^ c))) = (b ^^ c))
      x.1 y.1 z.1) (ih x.2 y.2 z.2)

@[simp] theorem zero_addV {k} (x : V k) : addV zeroV x = x :=
  Prod.ext (Bool.false_xor _) (tail_zero_add _ _)
@[simp] theorem addV_zero {k} (x : V k) : addV x zeroV = x :=
  Prod.ext (Bool.xor_false _) (tail_add_zero _ _)
@[simp] theorem addV_self {k} (x : V k) : addV x x = zeroV :=
  Prod.ext (Bool.xor_self _) (tail_add_self _ _)

private theorem vcancel_left {k} (x y : V k) : addV x (addV x y) = y :=
  Prod.ext ((by decide : ∀ a b : Bool, (a ^^ (a ^^ b)) = b) x.1 y.1) (tail_cancel_left _ _ _)
private theorem vcancel_right {k} (x y : V k) : addV (addV x y) y = x :=
  Prod.ext ((by decide : ∀ a b : Bool, ((a ^^ b) ^^ b) = a) x.1 y.1) (tail_cancel_right _ _ _)
private theorem vbol {k} (x y z : V k) : addV x (addV y (addV x z)) = addV y z :=
  Prod.ext ((by decide : ∀ a b c : Bool, (a ^^ (b ^^ (a ^^ c))) = (b ^^ c)) x.1 y.1 z.1)
    (tail_bol_aux _ _ _ _)
private theorem vreflect {k} (x y : V k) : addV x (addV y x) = y := by
  simpa only [addV_zero] using vbol x y zeroV

theorem twist_left_id {k} (h : V k → Bool) (hz : h zeroV = false) (x : Q k) :
    twist h identity x = x := by
  apply Prod.ext (zero_addV _)
  simp [twist, identity, hz]

theorem twist_right_id {k} (h : V k → Bool) (x : Q k) : twist h x identity = x := by
  apply Prod.ext (addV_zero _)
  simp [twist, identity, zeroV]

private def leftDivide {k} (h : V k → Bool) (x z : Q k) : Q k :=
  let y := addV x.1 z.1
  (y, (x.2 ^^ z.2) ^^ (h x.1 && y.1))

private def rightDivide {k} (h : V k → Bool) (y z : Q k) : Q k :=
  let x := addV z.1 y.1
  (x, (z.2 ^^ y.2) ^^ (h x && y.1.1))

private theorem left_div_left {k} (h : V k → Bool) (x z : Q k) :
    twist h x (leftDivide h x z) = z := by
  apply Prod.ext (vcancel_left _ _)
  exact (by decide : ∀ a b c : Bool, ((a ^^ ((a ^^ b) ^^ c)) ^^ c) = b) _ _ _

private theorem left_div_right {k} (h : V k → Bool) (x y : Q k) :
    leftDivide h x (twist h x y) = y := by
  apply Prod.ext (vcancel_left _ _)
  simp only [leftDivide, twist, vcancel_left]
  exact (by decide : ∀ a b c : Bool, ((a ^^ ((a ^^ b) ^^ c)) ^^ c) = b) _ _ _

private theorem right_div_left {k} (h : V k → Bool) (y z : Q k) :
    twist h (rightDivide h y z) y = z := by
  apply Prod.ext (vcancel_right _ _)
  exact (by decide : ∀ a b c : Bool, ((((a ^^ b) ^^ c) ^^ b) ^^ c) = a) _ _ _

private theorem right_div_right {k} (h : V k → Bool) (y x : Q k) :
    rightDivide h y (twist h x y) = x := by
  apply Prod.ext (vcancel_right _ _)
  simp only [rightDivide, twist, vcancel_right]
  exact (by decide : ∀ a b c : Bool, ((((a ^^ b) ^^ c) ^^ b) ^^ c) = a) _ _ _

theorem twist_isLoop {k} (h : V k → Bool) (hz : h zeroV = false) : IsLoop (twist h) := by
  refine ⟨⟨identity, twist_left_id h hz, twist_right_id h⟩, ?_, ?_⟩
  · intro x z
    exact ⟨leftDivide h x z, left_div_left h x z, fun t ht =>
      (left_div_right h x t).symm.trans (congrArg (leftDivide h x) ht)⟩
  · intro y z
    exact ⟨rightDivide h y z, right_div_left h y z, fun t ht =>
      (right_div_right h y t).symm.trans (congrArg (rightDivide h y) ht)⟩

private theorem xor_cancel_left (a b : Bool) : (a ^^ (a ^^ b)) = b := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem bit_bol : ∀ a b c x y z hx hy : Bool,
    ((a ^^ ((b ^^ ((a ^^ c) ^^ (hx && z))) ^^ (hy && (x ^^ z)))) ^^
        (hx && (y ^^ (x ^^ z)))) =
    ((((a ^^ ((b ^^ a) ^^ (hy && x))) ^^ (hx && (y ^^ x))) ^^ c) ^^ (hy && z)) := by
  intro a b c x y z hx hy
  simp only [Bool.and_xor_distrib_left, Bool.xor_assoc, Bool.xor_left_comm,
    Bool.xor_comm, xor_cancel_left]

theorem twist_isLeftBol {k} (h : V k → Bool) (hz : h zeroV = false) : IsLeftBol (twist h) := by
  refine ⟨twist_isLoop _ hz, ?_⟩
  intro X Y Z
  apply Prod.ext
  · simp only [twist, vbol, vreflect]
  · simp only [twist, vreflect]
    exact bit_bol _ _ _ _ _ _ _ _

@[simp] theorem single_zeroV {k} : single (p : V k) zeroV = false := by
  simp [single, zeroV, p]

@[simp] theorem double_zeroV {k} : double (p : V (k+1)) q zeroV = false := by
  simp [double, single, zeroV, p, q]

theorem base_leftBol {k} : IsLeftBol (twist (fun _ : V k => false)) := twist_isLeftBol _ rfl
theorem single_leftBol {k} : IsLeftBol (twist (single (p : V k))) := twist_isLeftBol _ single_zeroV
theorem double_leftBol {k} : IsLeftBol (twist (double (p : V (k+1)) q)) :=
  twist_isLeftBol _ double_zeroV

theorem twist_square {k} (h : V k → Bool) (x : Q k) :
    twist h x x = (zeroV, h x.1 && x.1.1) := by
  simp [twist]

private theorem map_identity {k} {h g : V k → Bool} (hg : g zeroV = false)
    {φ : Q k → Q k} (surj : ∀ y, ∃ x, φ x = y)
    (hom : ∀ x y, φ (twist h x y) = twist g (φ x) (φ y)) : φ identity = identity := by
  obtain ⟨x, hx⟩ := surj identity
  have hxi := hom x identity
  rw [twist_right_id, hx, twist_left_id _ hg] at hxi
  exact hxi.symm

/-- In the untwisted loop every square is the identity. The twist at p changes its square. -/
theorem base_single_not_isomorphic {k} :
    ¬ Isomorphic (twist (fun _ : V k => false)) (twist (single p)) := by
  rintro ⟨φ, _, surj, hom⟩
  have hi := map_identity single_zeroV surj hom
  obtain ⟨x, hx⟩ := surj (p, false)
  have hs := hom x x
  rw [twist_square, show ((zeroV, false && x.1.1) : Q k) = identity by rfl, hi, hx,
    twist_square] at hs
  simpa [identity, single, p] using congrArg Prod.snd hs

private def offSupport {k} : V (k+2) := (false, false, true, zeroTail k)

/-- The flexibility identity fails at the pair consisting of p and the third basis vector. -/
private theorem inflexible_of_values {k} (h : V (k+2) → Bool)
    (hp : h p = true) (hr : h offSupport = false) (hpr : h (addV p offSupport) = false) :
    ¬ FlexibleOp (twist h) := by
  intro ha
  have contra := congrArg Prod.snd (ha (p, false) (offSupport, false))
  simp only [twist, hp, hr, hpr] at contra
  simp [addV, p, offSupport] at contra

theorem single_inflexible {k} :
    ¬ FlexibleOp (twist (single (p : V (k+2)))) := by
  apply inflexible_of_values <;>
    simp [single, addV, addTail, p, offSupport, zeroTail]

theorem double_inflexible {k} :
    ¬ FlexibleOp (twist (double (p : V (k+2)) q)) := by
  apply inflexible_of_values <;>
    simp [double, single, addV, addTail, p, q, offSupport, zeroTail]

theorem single_not_associative {k} :
    ¬ AssociativeOp (twist (single (p : V (k+2)))) :=
  fun ha => single_inflexible (fun x y => ha x y x)

theorem double_not_associative {k} :
    ¬ AssociativeOp (twist (double (p : V (k+2)) q)) :=
  fun ha => double_inflexible (fun x y => ha x y x)

private theorem over_p_of_square {k} (x : Q k)
    (hs : twist (single p) x x ≠ identity) : x.1 = p := by
  by_cases hn : x.1 = p
  · exact hn
  · exact False.elim (hs (by simp [twist_square, single, hn, identity]))

private theorem repeat_bit : ∀ a b c : Bool, a = b ∨ a = c ∨ b = c := by decide

/-- Three elements have nonidentity square in the two-point twist, whereas all such elements
in the single-point twist lie in the two-element fiber over p. -/
theorem single_double_not_isomorphic {k} :
    ¬ Isomorphic (twist (single (p : V (k+1)))) (twist (double p q)) := by
  rintro ⟨φ, _, surj, hom⟩
  have hi := map_identity double_zeroV surj hom
  have fiber (x : Q (k+1)) (hx : twist (double p q) (φ x) (φ x) ≠ identity) : x.1 = p := by
    apply over_p_of_square
    intro e
    exact hx (by rw [← hom, e, hi])
  obtain ⟨x, hx⟩ := surj (p, false)
  obtain ⟨y, hy⟩ := surj (p, true)
  obtain ⟨z, hz⟩ := surj (q, false)
  have fx := fiber x (by simp [hx, twist_square, double, single, p, identity])
  have fy := fiber y (by simp [hy, twist_square, double, single, p, identity])
  have fz := fiber z (by simp [hz, twist_square, double, single, q, identity])
  rcases repeat_bit x.2 y.2 z.2 with h | h | h
  · have e := congrArg φ (Prod.ext (fx.trans fy.symm) h)
    simp [hx, hy] at e
  · have e := congrArg φ (Prod.ext (fx.trans fz.symm) h)
    simp [hx, hz, p, q, zeroTail] at e
  · have e := congrArg φ (Prod.ext (fy.trans fz.symm) h)
    simp [hy, hz] at e

end BolDistance
