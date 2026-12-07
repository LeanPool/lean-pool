/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

-- Modified for Lean Pool's toolchain and module layout.

module

public import LeanPool.FiniteStateNormality.Agafonov.Holzer.ComplexityStatement
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Group

/-!
# Barrington Forward Algebra
-/

@[expose] public section

namespace Agafonov.Holzer

/-- Barrington's five slots, as used in Holzer, Theorem 5(2). -/
abbrev BarringtonPerm := Equiv.Perm (Fin 5)

/-- The cycle (0 1 2 3 4). Permutation multiplication acts
on the right argument first. -/
def barringtonCycleS : BarringtonPerm :=
  Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 3 4

/-- The cycle (0 1 3 4 2). -/
def barringtonCycleT : BarringtonPerm :=
  Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 2 3 * Equiv.swap 3 4

/-- The commutator in the order corresponding to execution of
the four blocks P, Q, inverse P, inverse Q. -/
def barringtonComm (p q : BarringtonPerm) : BarringtonPerm :=
  q⁻¹ * p⁻¹ * q * p

/-- The distinguished cycle is (0 4 2 1 3). -/
def barringtonCycle : BarringtonPerm :=
  barringtonComm barringtonCycleS barringtonCycleT

/-- Conjugates of the distinguished cycle are the targets of the
induction in Barrington's theorem. -/
def barringtonTarget (a : BarringtonPerm) : BarringtonPerm :=
  a * barringtonCycle * a⁻¹

/-- First fixed conjugating permutation in the Barrington commutator. -/
def barringtonConjugatorS : BarringtonPerm :=
  Equiv.swap 1 3 * Equiv.swap 3 4

/-- Second fixed conjugating permutation in the Barrington commutator. -/
def barringtonConjugatorT : BarringtonPerm :=
  Equiv.swap 1 4 * Equiv.swap 2 3

private theorem barringtonConjugateS :
    barringtonTarget barringtonConjugatorS = barringtonCycleS := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

private theorem barringtonConjugateT :
    barringtonTarget barringtonConjugatorT = barringtonCycleT := by
  apply Equiv.ext
  intro i
  fin_cases i <;> decide

/-- The distinguished acceptance target moves the start slot. -/
theorem barringtonTarget_moves :
    barringtonTarget 1 0 ≠ 0 := by
  decide

private theorem barringtonTarget_mul (a b : BarringtonPerm) :
    barringtonTarget (a * b) = a * barringtonTarget b * a⁻¹ := by
  unfold barringtonTarget
  group

/-- For every target in the conjugacy orbit there are two targets
in the same orbit whose commutator is the prescribed target.
Only the two concrete conjugation identities are needed. -/
theorem barringtonTarget_comm (a : BarringtonPerm) :
    barringtonComm (barringtonTarget (a * barringtonConjugatorS))
      (barringtonTarget (a * barringtonConjugatorT)) = barringtonTarget a := by
  rw [barringtonTarget_mul, barringtonTarget_mul,
    barringtonConjugateS, barringtonConjugateT]
  simp only [barringtonTarget, barringtonCycle, barringtonComm]
  group

/-- The constant case is a relay, so there is an instruction
even at input length zero (Holzer, Theorem 5(2)). -/
inductive BarringtonInstruction (n : ℕ) where
  | fixedPermutation (p : BarringtonPerm)
  | query (i : Fin n) (z o : BarringtonPerm)

/-- Evaluate the instruction's selected permutation on the input. -/
def barringtonInstructionValue {n : ℕ} (x : Fin n → Bool) :
    BarringtonInstruction n → BarringtonPerm
  | .fixedPermutation p => p
  | .query i z o => if x i then o else z

/-- The product of the instructions in execution order.
Later instructions act on the left of earlier ones. -/
def barringtonValue {n : ℕ} (x : Fin n → Bool) :
    List (BarringtonInstruction n) → BarringtonPerm
  | [] => 1
  | i :: p => barringtonValue x p * barringtonInstructionValue x i

theorem barringtonValue_append {n : ℕ} (x : Fin n → Bool)
    (p q : List (BarringtonInstruction n)) :
    barringtonValue x (p ++ q) = barringtonValue x q * barringtonValue x p := by
  induction p with
  | nil => simp [barringtonValue]
  | cons i p ih =>
      simp only [List.cons_append, barringtonValue, ih, mul_assoc]

/-- Invert each branch of an instruction without changing its input query. -/
def barringtonInstructionInv {n : ℕ} :
    BarringtonInstruction n → BarringtonInstruction n
  | .fixedPermutation p => .fixedPermutation p⁻¹
  | .query i z o => .query i z⁻¹ o⁻¹

theorem barringtonInstructionValue_inv {n : ℕ} (x : Fin n → Bool)
    (i : BarringtonInstruction n) :
    barringtonInstructionValue x (barringtonInstructionInv i) =
      (barringtonInstructionValue x i)⁻¹ := by
  cases i with
  | fixedPermutation p => rfl
  | query j z o =>
      simp only [barringtonInstructionInv, barringtonInstructionValue]
      cases x j <;> rfl

/-- Reverse the instruction list and invert each permutation. -/
def barringtonInverse {n : ℕ} (p : List (BarringtonInstruction n)) :
    List (BarringtonInstruction n) :=
  p.reverse.map barringtonInstructionInv

theorem barringtonInverse_length {n : ℕ} (p : List (BarringtonInstruction n)) :
    (barringtonInverse p).length = p.length := by
  simp [barringtonInverse]

theorem barringtonValue_inverse {n : ℕ} (x : Fin n → Bool)
    (p : List (BarringtonInstruction n)) :
    barringtonValue x (barringtonInverse p) = (barringtonValue x p)⁻¹ := by
  induction p with
  | nil => simp [barringtonInverse, barringtonValue]
  | cons i p ih =>
      have h : barringtonInverse (i :: p) =
          barringtonInverse p ++ [barringtonInstructionInv i] := by
        simp [barringtonInverse, List.reverse_cons]
      rw [h, barringtonValue_append, ih]
      simp only [barringtonValue, barringtonInstructionValue_inv, one_mul]
      group

/-- Right-multiply each possible output of one instruction
by a constant permutation. -/
def barringtonInstructionShift {n : ℕ} (c : BarringtonPerm) :
    BarringtonInstruction n → BarringtonInstruction n
  | .fixedPermutation p => .fixedPermutation (p * c)
  | .query i z o => .query i (z * c) (o * c)

theorem barringtonInstructionValue_shift {n : ℕ} (x : Fin n → Bool)
    (c : BarringtonPerm) (i : BarringtonInstruction n) :
    barringtonInstructionValue x (barringtonInstructionShift c i) =
      barringtonInstructionValue x i * c := by
  cases i with
  | fixedPermutation p => rfl
  | query j z o =>
      simp only [barringtonInstructionShift, barringtonInstructionValue]
      cases x j <;> rfl

/-- Right multiplication of the entire program value by c.
The constant is absorbed into the first instruction if possible. -/
def barringtonShift {n : ℕ} (c : BarringtonPerm) :
    List (BarringtonInstruction n) → List (BarringtonInstruction n)
  | [] => [.fixedPermutation c]
  | i :: p => barringtonInstructionShift c i :: p

theorem barringtonValue_shift {n : ℕ} (x : Fin n → Bool)
    (c : BarringtonPerm) (p : List (BarringtonInstruction n)) :
    barringtonValue x (barringtonShift c p) = barringtonValue x p * c := by
  cases p with
  | nil => simp [barringtonShift, barringtonValue, barringtonInstructionValue]
  | cons i p =>
      simp only [barringtonShift, barringtonValue,
        barringtonInstructionValue_shift, mul_assoc]

theorem barringtonShift_length {n : ℕ} (c : BarringtonPerm)
    (p : List (BarringtonInstruction n)) {M : ℕ}
    (hM : 1 ≤ M) (hp : p.length ≤ M) :
    (barringtonShift c p).length ≤ M := by
  cases p with
  | nil => exact hM
  | cons i p => exact hp

/-- If a program selects between 1 and c, inversion followed
by right multiplication by c complements its Boolean value. -/
def barringtonComplement {n : ℕ} (c : BarringtonPerm)
    (p : List (BarringtonInstruction n)) : List (BarringtonInstruction n) :=
  barringtonShift c (barringtonInverse p)

theorem barringtonComplement_length {n : ℕ} (c : BarringtonPerm)
    (p : List (BarringtonInstruction n)) {M : ℕ}
    (hM : 1 ≤ M) (hp : p.length ≤ M) :
    (barringtonComplement c p).length ≤ M := by
  unfold barringtonComplement
  apply barringtonShift_length c _ hM
  rw [barringtonInverse_length]
  exact hp

theorem barringtonComplement_correct {n : ℕ} (c : BarringtonPerm)
    (p : List (BarringtonInstruction n)) (f : (Fin n → Bool) → Bool)
    (hp : ∀ x, barringtonValue x p = if f x then c else 1) :
    ∀ x, barringtonValue x (barringtonComplement c p) =
      if !f x then c else 1 := by
  intro x
  rw [barringtonComplement, barringtonValue_shift, barringtonValue_inverse, hp x]
  cases f x <;> simp

/-- The four-block conjunction construction of Barrington's theorem. -/
def barringtonConjoin {n : ℕ} (p q : List (BarringtonInstruction n)) :
    List (BarringtonInstruction n) :=
  p ++ q ++ barringtonInverse p ++ barringtonInverse q

theorem barringtonConjoin_length {n d : ℕ}
    (p q : List (BarringtonInstruction n))
    (hp : p.length ≤ (4 : ℕ) ^ d) (hq : q.length ≤ (4 : ℕ) ^ d) :
    (barringtonConjoin p q).length ≤ (4 : ℕ) ^ (d + 1) := by
  rw [pow_succ]
  simp only [barringtonConjoin, List.length_append, barringtonInverse_length]
  omega

theorem barringtonConjoin_value {n : ℕ} (x : Fin n → Bool)
    (p q : List (BarringtonInstruction n)) :
    barringtonValue x (barringtonConjoin p q) =
      barringtonComm (barringtonValue x p) (barringtonValue x q) := by
  simp only [barringtonConjoin, barringtonValue_append, barringtonValue_inverse,
    barringtonComm, mul_assoc]

/-- An identity in either input makes the commutator the identity;
two selected conjugates produce the required target. -/
theorem barringtonConjoin_correct {n : ℕ} (a : BarringtonPerm)
    (p q : List (BarringtonInstruction n)) (f g : (Fin n → Bool) → Bool)
    (hp : ∀ x, barringtonValue x p =
      if f x then barringtonTarget (a * barringtonConjugatorS) else 1)
    (hq : ∀ x, barringtonValue x q =
      if g x then barringtonTarget (a * barringtonConjugatorT) else 1) :
    ∀ x, barringtonValue x (barringtonConjoin p q) =
      if f x && g x then barringtonTarget a else 1 := by
  intro x
  rw [barringtonConjoin_value, hp x, hq x]
  cases f x <;> cases g x
  · change barringtonComm 1 1 = 1
    simp [barringtonComm]
  · change barringtonComm 1 (barringtonTarget (a * barringtonConjugatorT)) = 1
    simp [barringtonComm]
  · change barringtonComm (barringtonTarget (a * barringtonConjugatorS)) 1 = 1
    simp [barringtonComm]
  · exact barringtonTarget_comm a

/-- Barrington's target-or-identity invariant for the actual frozen
formula grammar. The primitive disjunction does not incur an extra
factor for complementation. -/
theorem barringtonFormula_exists {n : ℕ} (f : HolzerFormula n) :
    ∀ a : BarringtonPerm, ∃ p : List (BarringtonInstruction n),
      p.length ≤ (4 : ℕ) ^ f.depth ∧
      ∀ x, barringtonValue x p = if f.eval x then barringtonTarget a else 1 := by
  induction f with
  | const b =>
      intro a
      refine ⟨[.fixedPermutation (if b then barringtonTarget a else 1)], ?_, ?_⟩
      · simp [HolzerFormula.depth]
      · intro x
        cases b <;> simp [barringtonValue, barringtonInstructionValue, HolzerFormula.eval]
  | var i =>
      intro a
      refine ⟨[.query i 1 (barringtonTarget a)], ?_, ?_⟩
      · simp [HolzerFormula.depth]
      · intro x
        cases hx : x i <;> simp [barringtonValue, barringtonInstructionValue, HolzerFormula.eval,
          hx]
  | neg f ih =>
      intro a
      obtain ⟨p, hp, hv⟩ := ih a
      have hM : 1 ≤ (4 : ℕ) ^ f.depth :=
        Nat.one_le_pow _ _ (by decide)
      refine ⟨barringtonComplement (barringtonTarget a) p, ?_, ?_⟩
      · change (barringtonComplement (barringtonTarget a) p).length ≤
          (4 : ℕ) ^ (f.depth + 1)
        exact (barringtonComplement_length _ _ hM hp).trans
          (Nat.pow_le_pow_of_le (by decide : 1 < (4 : ℕ)) (Nat.le_succ _))
      · exact barringtonComplement_correct _ _ (fun x => f.eval x) hv
  | conj f g ihf ihg =>
      intro a
      obtain ⟨p, hp, hvp⟩ := ihf (a * barringtonConjugatorS)
      obtain ⟨q, hq, hvq⟩ := ihg (a * barringtonConjugatorT)
      refine ⟨barringtonConjoin p q, ?_, ?_⟩
      · change (barringtonConjoin p q).length ≤
          (4 : ℕ) ^ (max f.depth g.depth + 1)
        apply barringtonConjoin_length
        · exact hp.trans
            (Nat.pow_le_pow_of_le (by decide : 1 < (4 : ℕ)) (le_max_left _ _))
        · exact hq.trans
            (Nat.pow_le_pow_of_le (by decide : 1 < (4 : ℕ)) (le_max_right _ _))
      · exact barringtonConjoin_correct a p q (fun x => f.eval x)
          (fun x => g.eval x) hvp hvq
  | disj f g ihf ihg =>
      intro a
      obtain ⟨p, hp, hvp⟩ := ihf (a * barringtonConjugatorS)
      obtain ⟨q, hq, hvq⟩ := ihg (a * barringtonConjugatorT)
      let u := barringtonComplement (barringtonTarget (a * barringtonConjugatorS)) p
      let v := barringtonComplement (barringtonTarget (a * barringtonConjugatorT)) q
      let r := barringtonConjoin u v
      have hu : u.length ≤ (4 : ℕ) ^ f.depth :=
        barringtonComplement_length _ _ (Nat.one_le_pow _ _ (by decide)) hp
      have hv : v.length ≤ (4 : ℕ) ^ g.depth :=
        barringtonComplement_length _ _ (Nat.one_le_pow _ _ (by decide)) hq
      have hr : r.length ≤ (4 : ℕ) ^ (max f.depth g.depth + 1) :=
        barringtonConjoin_length u v
          (hu.trans (Nat.pow_le_pow_of_le (by decide : 1 < (4 : ℕ)) (le_max_left _ _)))
          (hv.trans (Nat.pow_le_pow_of_le (by decide : 1 < (4 : ℕ)) (le_max_right _ _)))
      have hru : ∀ x, barringtonValue x u =
          if !f.eval x then barringtonTarget (a * barringtonConjugatorS) else 1 :=
        barringtonComplement_correct _ _ (fun x => f.eval x) hvp
      have hrv : ∀ x, barringtonValue x v =
          if !g.eval x then barringtonTarget (a * barringtonConjugatorT) else 1 :=
        barringtonComplement_correct _ _ (fun x => g.eval x) hvq
      have hrc : ∀ x, barringtonValue x r =
          if (!f.eval x) && (!g.eval x) then barringtonTarget a else 1 :=
        barringtonConjoin_correct a u v (fun x => !f.eval x) (fun x => !g.eval x)
          hru hrv
      refine ⟨barringtonComplement (barringtonTarget a) r, ?_, ?_⟩
      · change (barringtonComplement (barringtonTarget a) r).length ≤
          (4 : ℕ) ^ (max f.depth g.depth + 1)
        exact barringtonComplement_length _ _ (Nat.one_le_pow _ _ (by decide)) hr
      · intro x
        change barringtonValue x (barringtonComplement (barringtonTarget a) r) =
          if f.eval x || g.eval x then barringtonTarget a else 1
        rw [barringtonComplement_correct _ _ _ hrc x]
        cases f.eval x <;> cases g.eval x <;> rfl


end Agafonov.Holzer
