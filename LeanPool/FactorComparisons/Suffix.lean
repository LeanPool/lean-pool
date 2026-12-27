/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.Absence

/-!
# Padded suffixes for the two marker tests

Realizing both marker tests by synchronous suffixes.
-/

@[expose] public section

namespace FactorBound.PowerTests

variable {k : ℕ} (hk : 2 ≤ k)

-- Query encoding shared with the fixed-base factor lower bound.
include hk in
lemma encode_aux (r a b n : ℕ) (ha : a < k ^ r) (hb : b < k ^ r) (hn : n < k ^ r) :
    ∃ w : List (Col k), w.foldl extend initial = ⟨fun u => if u then b else a, n⟩ := by
  induction r generalizing a b n with
  | zero =>
    simp only [pow_zero] at ha hb hn
    rw [show a = 0 by omega, show b = 0 by omega, show n = 0 by omega]
    exact ⟨[], by simp [initial]⟩
  | succ r ih =>
    have small {i : ℕ} (hi : i < k^(r+1)) : i/k < k^r :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [← pow_succ])
    obtain ⟨w, hw⟩ := ih _ _ _ (small ha) (small hb) (small hn)
    let digit (x : ℕ) : Fin k := ⟨x%k, Nat.mod_lt x (by omega)⟩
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
  have big (x : ℕ) : x < k^x := Nat.lt_pow_self hk
  have e := big (a+b+n)
  exact encode_aux hk (a+b+n) a b n (by omega) (by omega) (by omega)

/-- Add r zero columns and then one address probe with zero length digit. -/
def probe (r x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) : List (Col k) :=
  let z : Fin k := ⟨0, by omega⟩
  List.replicate r (fun _ => z, z) ++
    [(fun i => if i then ⟨y, by omega⟩ else ⟨x, by omega⟩, z)]

lemma probe_query {a b n : ℕ} (w : List (Col k))
    (hw : w.foldl extend initial = ⟨fun u => if u then b else a, n⟩)
    (r x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    (w ++ probe hk r x y hx hy).foldl extend initial =
    ⟨fun i => if i then k ^ (r + 1) * b + y else k ^ (r + 1) * a + x, k ^ (r + 1) * n⟩ := by
  let z : Fin k := ⟨0, by omega⟩
  have step (j : ℕ) :
      (w ++ List.replicate j (fun _ => z, z)).foldl extend initial =
      ⟨fun i => (if i then b else a)*k^j, n*k^j⟩ := by
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [List.replicate_succ', ←List.append_assoc, List.foldl_append, ih]
      simp only [List.foldl_cons, List.foldl_nil, extend, z, Nat.add_zero, Nat.mul_assoc, pow_succ]
  unfold probe
  dsimp only
  rw [←List.append_assoc, List.foldl_append, step]
  simp only [List.foldl_cons, List.foldl_nil, extend, Nat.add_zero, Nat.mul_assoc, pow_succ]
  congr 1
  · funext i
    cases i <;> simp <;> ac_rfl
  · ac_rfl

lemma probe_power {a b n s l : ℕ} (w : List (Col k))
    (hw : w.foldl extend initial = ⟨fun u => if u then b else a, n⟩)
    (hn : 0 < n) (hl : l < s) (x y : ℕ) (hx : x ≤ 1) (hy : y ≤ 1) :
    equalAt (mark (k ^ s)) ((w ++ probe hk (s - l - 1) x y hx hy).foldl extend initial)
    ↔ acceptsAt (k ^ l) a b n x y := by
  have part : k^s = k^(s-l-1+1)*k^l := by
    rw [←pow_add, show s-l-1+1+l = s by omega]
  have big : 1 < k^(s-l-1+1) := Nat.one_lt_pow (by omega) hk
  rw [probe_query _ _ hw, part]
  exact read_test big (Nat.pow_pos (by omega : 0 < k)) hx hy hn a b

end FactorBound.PowerTests
