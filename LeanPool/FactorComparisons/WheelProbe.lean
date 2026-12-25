/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.WheelTree

/-!
# Addressing a reference cycle

A suitable second address selects a cycle and an initial phase. A common suffix makes the
right factor constant over a block.
-/

@[expose] public section

namespace FactorBound.Unanimity

variable {k t : ℕ} (p : Fin (t + 1) → ℕ) (hk : 2 ≤ k)

lemma address (i : Fin (t + 1)) (e : ℕ) (hp : 2 ≤ p i) :
    ∃ x, node p hk x = wheel p i (-↑e) := by
  have route_reach (j : ℕ) (h : j ≤ t) : ∃ x, node p hk x = route p j := by
    induction j with
    | zero => exact ⟨1, at_one p hk⟩
    | succ j ih =>
      obtain ⟨x, hx⟩ := ih (by omega)
      rw [route, dite_eq_left (show j < t by omega)] at hx
      let d : Fin k := ⟨1, by omega⟩
      exact ⟨_, (next p hk x d).trans (by rw [hx]; rfl)⟩
  have entry : ∃ (x : ℕ) (z : ZMod (p i)), node p hk x = wheel p i z := by
    obtain ⟨x, hx⟩ := route_reach i.val (by omega)
    by_cases h : i.val < t
    · rw [route, dite_eq_left h] at hx
      let d : Fin k := ⟨0, by omega⟩
      refine ⟨x * k + d.val, -↑(i.val + 1), ?_⟩
      rw [next, hx]
      rfl
    · have : i = Fin.last t := by apply Fin.ext; simp; omega
      subst i
      rw [route, dite_eq_right h] at hx
      exact ⟨x, _, hx⟩
  obtain ⟨x, z, hx⟩ := entry
  have walk (r : ℕ) : ∃ y, node p hk y = wheel p i (z - ↑r) := by
    induction r with
    | zero => exact ⟨x, by simpa using hx⟩
    | succ r ih =>
      obtain ⟨y, hy⟩ := ih
      let d : Fin k := ⟨0, by omega⟩
      refine ⟨y * k + d.val, ?_⟩
      rw [next, hy, Nat.cast_succ, ← sub_sub]
      rfl
  have : NeZero (p i) := ⟨by omega⟩
  obtain ⟨y, h⟩ := walk (z + ↑e).val
  rw [ZMod.natCast_zmod_val, sub_add_cancel_left] at h
  exact ⟨y, h⟩

include hk in
lemma encode_aux (r a b n : ℕ) (ha : a < k ^ r) (hb : b < k ^ r) (hn : n < k ^ r) :
    ∃ w : List (Col k), w.foldl extend initial = ⟨fun u => if u then b else a, n⟩ := by
  induction r generalizing a b n with
  | zero =>
    simp only [pow_zero] at ha hb hn
    rw [show a = 0 by omega, show b = 0 by omega, show n = 0 by omega]
    exact ⟨[], by simp [initial]⟩
  | succ r ih =>
    have small {i : ℕ} (hi : i < k ^ (r + 1)) : i / k < k ^ r :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ])
    obtain ⟨w, hw⟩ := ih _ _ _ (small ha) (small hb) (small hn)
    let digit (x : ℕ) : Fin k := ⟨x % k, Nat.mod_lt x (by omega)⟩
    let c : Col k := (fun u => if u then digit b else digit a, digit n)
    refine ⟨w++[c], ?_⟩
    have recov (x : ℕ) : x / k * k + x % k = x := by
      rw [Nat.mul_comm, Nat.div_add_mod]
    rw [List.foldl_append, hw]
    simp only [List.foldl_cons, List.foldl_nil, extend, c, digit, recov]
    congr 1
    funext u
    cases u <;> simp [recov]

include hk in
lemma encode (a b n : ℕ) :
    ∃ w : List (Col k), w.foldl extend initial = ⟨fun u => if u then b else a, n⟩ := by
  have big (x : ℕ) : x < k ^ x := Nat.lt_pow_self hk
  have e := big (a + b + n)
  exact encode_aux hk (a + b + n) a b n (by omega) (by omega) (by omega)

/-- A word of zero columns of the indicated length. -/
def zeros (n : ℕ) : List (Col k) :=
  let z : Fin k := ⟨0, by omega⟩
  List.replicate n (fun _ => z, z)

lemma test (i : Fin (t + 1)) (e b : ℕ)
    (h : node p hk b = wheel p i (-↑e)) (w : List (Col k))
    (hw : w.foldl extend initial = ⟨fun u => if u then b else 1, 1⟩)
    (r : ℕ) (hr : t ≤ r) :
    equalAt (seq p hk) ((w ++ zeros hk r).foldl extend initial) ↔
    ∀ l, decide (p l ∣ r) = decide (p i ∣ e + r) := by
  have read (a : ℕ) : (w ++ zeros hk a).foldl extend initial =
      ⟨fun u => (if u then b else 1) * k ^ a, k ^ a⟩ := by
    induction a with
    | zero => simpa [zeros] using hw
    | succ a ih =>
      simp only [zeros] at ih ⊢
      rw [List.replicate_succ', ← List.append_assoc, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, extend, Nat.add_zero, Nat.mul_assoc, pow_succ]
  rw [read]
  have right : solid p hk b r (decide (p i ∣ e + r)) :=
    (wheel_solid p hk _ _ _ _ h _).mpr rfl
  have left := route_solid p hk 1 0 r (at_one p hk) (Nat.zero_le _) (by omega)
    (decide (p i ∣ e + r))
  simp only [Nat.zero_add, Nat.zero_le, true_implies] at left
  rw [← left]
  simp only [equalAt, solid, Bool.false_eq_true, ite_false, ite_true]
  exact forall_congr' fun u => forall_congr' fun hu => by rw [right u hu]

end FactorBound.Unanimity
