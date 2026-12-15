/-
Copyright (c) 2026 Yi Taifeng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yi Taifeng
-/

-- Modified for Lean Pool.

module

public import LeanPool.BolMoufangDistance.Algebra

/-!
# Exact table distances for the binary twists
-/

@[expose] public section

namespace BolDistance

private theorem nodup_map_injective (f : α → β) (hf : ∀ x y, f x = f y → x = y)
    {xs : List α} (hx : xs.Nodup) : (xs.map f).Nodup :=
  List.Pairwise.map f (fun x y hxy h => hxy (hf x y h)) hx

/-- Enumerate pairs with each possible leading bit and a tail in the given list. -/
def prependBit (xs : List α) : List (Bool × α) :=
  xs.map (fun x => (false, x)) ++ xs.map (fun x => (true, x))

private theorem prependBit_isEnumeration {xs : List α} (hx : IsEnumeration xs) :
    IsEnumeration (prependBit xs) := by
  constructor
  · apply List.nodup_append.mpr
    refine ⟨nodup_map_injective _ (fun _ _ => congrArg Prod.snd) hx.1,
      nodup_map_injective _ (fun _ _ => congrArg Prod.snd) hx.1, ?_⟩
    simp
  · intro ⟨b, x⟩
    cases b <;> simp [prependBit, hx.2 x]

private theorem prependBit_length (xs : List α) :
    (prependBit xs).length = xs.length * 2 := by
  simp [prependBit, Nat.mul_two]

/-- Binary vectors are enumerated by appending the two blocks with leading bits zero and one. -/
def tailEnum : (k : Nat) → List (Tail k)
  | 0 => [()]
  | k+1 => prependBit (tailEnum k)

private theorem tailEnum_isEnumeration (k : Nat) : IsEnumeration (tailEnum k) := by
  induction k with
  | zero =>
    constructor
    · exact List.nodup_cons.mpr ⟨List.not_mem_nil, List.nodup_nil⟩
    · intro x; cases x; exact List.Mem.head _
  | succ k ih => exact prependBit_isEnumeration ih

private theorem tailEnum_length (k : Nat) : (tailEnum k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (prependBit (tailEnum k)).length = 2^(k+1)
    rw [prependBit_length, ih, Nat.pow_succ]

/-- An enumeration of base vectors in order of their first coordinate. -/
def vectorEnum (k : Nat) : List (V k) := prependBit (tailEnum k)

private theorem vectorEnum_isEnumeration (k : Nat) : IsEnumeration (vectorEnum k) :=
  prependBit_isEnumeration (tailEnum_isEnumeration k)

/-- Each loop element occurs once, in the block specified by its final bit. -/
def loopEnum (k : Nat) : List (Q k) :=
  (prependBit (vectorEnum k)).map Prod.swap

theorem loopEnum_isEnumeration (k : Nat) : IsEnumeration (loopEnum k) := by
  have h := prependBit_isEnumeration (vectorEnum_isEnumeration k)
  refine ⟨nodup_map_injective _ (fun _ _ hxy => ?_) h.1, ?_⟩
  · simpa using congrArg Prod.swap hxy
  · intro ⟨x, b⟩
    exact List.mem_map.mpr ⟨(b, x), h.2 _, rfl⟩

theorem loopEnum_length (k : Nat) : (loopEnum k).length = 2^(k+2) := by
  simp [loopEnum, vectorEnum, prependBit_length, tailEnum_length, Nat.pow_succ]

private theorem count_unique [DecidableEq α] {xs : List α} (hx : IsEnumeration xs) (t : α) :
    xs.countP (fun x => decide (x = t)) = 1 := by
  have heq : xs.countP (fun x => decide (x = t)) = xs.count t := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    simp
  rw [heq, hx.1.count, ite_eq_left (hx.2 t)]

private theorem rows_at_vector (k : Nat) (t : V k) :
    (loopEnum k).countP (fun x => decide (x.1 = t)) = 2 := by
  have h := count_unique (vectorEnum_isEnumeration k) t
  simp [loopEnum, prependBit, Function.comp_def, h]

private theorem columns_with_first_bit (k : Nat) :
    (loopEnum k).countP (fun y => y.1.1) = 2^k * 2 := by
  simp [loopEnum, vectorEnum, prependBit, Function.comp_def, tailEnum_length, Nat.mul_two,
    Function.const]

private def countPairs (xs : List α) (ys : List β) (pred : α → β → Bool) : Nat :=
  (xs.map fun x => ys.countP (pred x)).sum

private theorem countPairs_rectangle (xs : List α) (ys : List β) (r : α → Bool) (c : β → Bool) :
    countPairs xs ys (fun x y => r x && c y) = xs.countP r * ys.countP c := by
  induction xs with
  | nil => simp [countPairs]
  | cons a xs ih =>
    simp only [countPairs, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.countP_cons]
    cases h : r a <;> simp [Function.const, Nat.add_mul, Nat.add_comm]

private theorem sum_map_add (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem countP_as_sum (xs : List α) (p : α → Bool) :
    (xs.map (fun x => if p x then 1 else 0)).sum = xs.countP p := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons, List.sum_cons, ih, List.countP_cons]; omega

private theorem countPairs_transpose (xs : List α) (ys : List β) (pred : α → β → Bool) :
    countPairs xs ys pred = countPairs ys xs (fun y x => pred x y) := by
  induction xs with
  | nil => simp [countPairs, List.map_const', List.sum_replicate_nat]
  | cons a xs ih =>
    simp only [countPairs, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    rw [ih, sum_map_add, countP_as_sum, Nat.add_comm]

/-- Transposition interchanges rows and columns and preserves the number of unequal cells. -/
theorem tableDistance_transpose [DecidableEq α] (xs : List α) (f g : α → α → α) :
    tableDistance xs (fun x y => f y x) (fun x y => g y x) = tableDistance xs f g :=
  countPairs_transpose xs xs (fun x y => decide (f y x ≠ g y x))

/-- If precisely the rows over one vector differ in the columns with first bit one,
the distance equals the loop order. -/
theorem distance_of_changed_vector (k : Nat) (f g : Q k → Q k → Q k) (t : V k)
    (diff : ∀ x y, (f x y ≠ g x y) ↔ x.1 = t ∧ y.1.1 = true) :
    tableDistance (loopEnum k) f g = (loopEnum k).length := by
  have predEq : (fun x y => decide (f x y ≠ g x y)) =
      (fun x y => decide (x.1 = t) && y.1.1) := by
    funext x y
    apply Bool.eq_iff_iff.mpr
    simp [diff]
  change countPairs _ _ _ = _
  rw [predEq, countPairs_rectangle, rows_at_vector, columns_with_first_bit, loopEnum_length]
  simp [Nat.pow_succ, Nat.mul_comm]

private theorem twist_ne_iff {k} (f g : V k → Bool) (x y : Q k) :
    twist f x y ≠ twist g x y ↔ f x.1 ≠ g x.1 ∧ y.1.1 = true := by
  cases hf : f x.1 <;> cases hg : g x.1 <;> cases hy : y.1.1 <;>
    cases hs : x.2 ^^ y.2 <;> simp [twist, hf, hg, hy, hs]

theorem distance_zero_single (k : Nat) :
    tableDistance (loopEnum k) (twist (fun _ => false)) (twist (single p)) =
      (loopEnum k).length := by
  apply distance_of_changed_vector _ _ _ p
  intro x y
  simp [twist_ne_iff, single]

theorem distance_single_double (k : Nat) :
    tableDistance (loopEnum (k+1)) (twist (single p)) (twist (double p q)) =
      (loopEnum (k+1)).length := by
  apply distance_of_changed_vector _ _ _ q
  intro x y
  rw [twist_ne_iff]
  have hpq : (p : V (k+1)) ≠ q := by
    intro h
    have : false = true := congrArg (fun v : V (k+1) => v.2.1) h
    contradiction
  by_cases hp : x.1 = p
  · simp [single, double, hp, hpq]
  · simp [single, double, hp]

end BolDistance
