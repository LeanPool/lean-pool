/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module
public import LeanPool.ConservedThermalRegister.C200CompactSolveMeter

/-! # Explicit container accesses for the native dense monic quotient -/
@[expose] public section
namespace C200.Protected.ArrayCore

/-- Reference polynomial reduction uses exactly the native coefficient
offset and leaves the low part unchanged. -/
def lowerReference (op : Ops A) {k t : Nat} (e : Vector A t) (v : Vector A ((k + 1) + t)) :
    Vector A (k + t) :=
  Vector.ofFn fun i =>
    if h : k ≤ i.val then
      op.sub (v[i.val]'(by omega)) (op.mul (v[k + t]'(by omega)) (e[i.val - k]'(by omega)))
    else v[i.val]'(by omega)

/-- Tape lowering of one quotient row, given the single already charged lead
read. Every coefficient sampled is paid, and each destination is materialized. -/
def lowerWords (w : Nat) (op : Ops A) {k t : Nat} (lead : A)
    (e : Vector A t) (v : Vector A ((k + 1) + t)) : Vector A (k + t) × Nat :=
  assemble w (k + t) fun i =>
    let a := read w v ⟨i.val, by omega⟩ op.zero
    if h : k ≤ i.val then
      let b := read w e ⟨i.val - k, by omega⟩ op.zero
      (op.sub a.1 (op.mul lead b.1), a.2 + b.2 + 2 * (k + t + 1))
    else (a.1, a.2 + 2 * (k + t + 1))

/-- Size bound for the complete monic lower-row pass. -/
def lowerCap (w k t : Nat) : Nat :=
  let n := k + t
  n * (readCap w (n + 1) + readCap w t + 2 * (n + 1) + w + 2) + 1 + n * (w + 2) + n * (n + 1)

theorem lowerWords_ok (w : Nat) (op : Ops A) {k t : Nat} (e : Vector A t) (v : Vector A ((k + 1) +
  t)) :
    (lowerWords w op (v[k + t]'(by omega)) e v).1 = lowerReference op e v ∧
    (lowerWords w op (v[k + t]'(by omega)) e v).2 ≤ lowerCap w k t := by
  constructor
  · unfold lowerWords lowerReference
    rw [assemble_data]
    congr 1
    funext i
    by_cases h : k ≤ i.val <;> simp [h, (read_ok ..).1]
  · have eq : (k + 1) + t = (k + t) + 1 := by omega
    have cap : (k + t) * (readCap w ((k + 1) + t) + readCap w t + 2 * (k + t + 1) + w + 2) + 1 +
        (k + t) * (w + 2) + (k + t) * (k + t + 1) = lowerCap w k t := by simp [lowerCap, eq]
    rw [← cap]
    apply assemble_cost
    intro i
    dsimp only
    have a := (read_ok w v ⟨i.val, by omega⟩ op.zero).2
    split
    · rename_i h
      have b := (read_ok w e ⟨i.val - k, by omega⟩ op.zero).2
      omega
    · omega

/-- Add the recovered highest coefficient to the paid output tape. -/
def appendWords (w : Nat) (op : Ops A) (x : Vector A n) (lead : A) : Vector A (n + 1) × Nat :=
  assemble w (n + 1) fun i => if h : i.val < n then read w x ⟨i.val, h⟩ op.zero else (lead, 0)

theorem appendWords_ok (w : Nat) (op : Ops A) (x : Vector A n) (lead : A) :
    (appendWords w op x lead).1 = Vector.ofFn (fun i : Fin (n + 1) =>
      if h : i.val < n then x[i.val] else lead) ∧ (appendWords w op x lead).2 ≤ copyCap w (n + 1)
        n := by
  constructor
  · rw [appendWords, assemble_data]
    congr 1
    funext i
    by_cases h : i.val < n <;> simp [h, (read_ok ..).1]
  · apply assemble_cost
    intro i
    split
    · exact (read_ok ..).2
    · exact Nat.zero_le _

/-- Reference next coefficient and recursive monic quotient, with no
black-box polynomial division. -/
def quotientReference (op : Ops A) {t : Nat} (e : Vector A t) :
    (k : Nat) → Vector A (k + t) → Vector A k
  | 0, _ => #v[]
  | k + 1, v =>
    let lo := quotientReference op e k (lowerReference op e v)
    Vector.ofFn fun i => if h : i.val < k then lo[i.val] else v[k + t]'(by omega)

/-- Actual addressed quotient. All vector slots read and copied by the
independent tape model. The cost is additional to the native field meter. -/
def quotientWords (w : Nat) (op : Ops A) {t : Nat} (e : Vector A t) :
    (k : Nat) → Vector A (k + t) → Vector A k × Nat
  | 0, _ => (#v[], 0)
  | k + 1, v =>
    let lead := read w v ⟨k + t, by omega⟩ op.zero
    let low := lowerWords w op lead.1 e v
    let c := quotientWords w op e k low.1
    let ans := appendWords w op c.1 lead.1
    (ans.1, lead.2 + low.2 + c.2 + ans.2)

/-- Upper bound per quotient reduction when k coefficients remain below. -/
def quotStageCap (w k t : Nat) : Nat :=
  readCap w ((k + 1) + t) + lowerCap w k t + copyCap w (k + 1) k

/-- Exact-length memory envelope for the whole division. -/
def quotCap (w t : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => quotCap w t k + quotStageCap w k t

theorem quotientWords_ok (w : Nat) (op : Ops A) {t : Nat} (e : Vector A t)
    (k : Nat) (v : Vector A (k + t)) : (quotientWords w op e k v).1 = quotientReference op e k v ∧
      (quotientWords w op e k v).2 ≤ quotCap w t k := by
  induction k with
  | zero => simp [quotientWords, quotientReference, quotCap]
  | succ k ih =>
    let lead := read w v ⟨k + t, by omega⟩ op.zero
    let low := lowerWords w op lead.1 e v
    let c := quotientWords w op e k low.1
    have r := read_ok w v ⟨k + t, by omega⟩ op.zero
    have l : low.1 = lowerReference op e v ∧ low.2 ≤ lowerCap w k t := by
      unfold low lead
      rw [r.1]
      exact lowerWords_ok w op e v
    have ar := appendWords_ok w op c.1 lead.1
    have cr := ih low.1
    constructor
    · change (appendWords w op c.1 lead.1).1 = _
      rw [ar.1]
      have ref : c.1 = quotientReference op e k (lowerReference op e v) := by
        unfold c; rw [cr.1, l.1]
      rw [ref]
      have top : lead.1 = v[k + t]'(by omega) := r.1
      rw [top]
      rfl
    · have cc := cr.2
      have cl := l.2
      have ca := ar.2
      have ct : lead.2 ≤ readCap w ((k + 1) + t) := r.2
      change lead.2 + low.2 + c.2 + (appendWords w op c.1 lead.1).2 ≤ _
      change c.2 ≤ _ at cc
      simp only [quotCap, quotStageCap]
      omega

private theorem quotStage_mono (w t : Nat) {k m : Nat} (km : k ≤ m) :
    quotStageCap w k t ≤ quotStageCap w m t := by
  have hn := Nat.add_le_add_right km t
  have hs := Nat.add_le_add_right km 1
  have hp := Nat.add_le_add_right hn 1
  have cr := capRead_mono w (Nat.add_le_add_right hs t)
  have d := capRead_mono w hp
  have double := Nat.mul_le_mul_left 2 hp
  have mac := Nat.mul_le_mul hn (show readCap w (k + t + 1) + readCap w t + 2 * (k + t + 1) + w +
    2 ≤
    readCap w (m + t + 1) + readCap w t + 2 * (m + t + 1) + w + 2 by omega)
  have copy := copy_mono w hs km
  have light := Nat.mul_le_mul_right (w + 2) hn
  have ad := Nat.mul_le_mul hn hp
  unfold quotStageCap lowerCap
  dsimp only
  omega

theorem quotCap_poly (w t k : Nat) : quotCap w t k ≤ k * quotStageCap w k t := by
  induction k with
  | zero => simp [quotCap]
  | succ k ih =>
    have h := quotStage_mono w t (Nat.le_succ k)
    have wide := Nat.mul_le_mul_left k h
    simp only [Nat.succ_eq_add_one] at h wide
    simp only [quotCap, Nat.add_mul, Nat.one_mul]
    omega

/-- Exact monic coefficient output; total extra memory cost is one displayed
polynomial in field-word width and the two actual polynomial lengths. -/
theorem monic_memory_paid (w : Nat) (op : Ops A) {t : Nat} (e : Vector A t)
    (k : Nat) (v : Vector A (k + t)) :
    (quotientWords w op e k v).1 = quotientReference op e k v ∧
    (quotientWords w op e k v).2 ≤ k * quotStageCap w k t := by
  have h := quotientWords_ok w op e k v
  exact ⟨h.1, Nat.le_trans h.2 (quotCap_poly w t k)⟩

end C200.Protected.ArrayCore
end
