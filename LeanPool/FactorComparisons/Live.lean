/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.FactorComparisons.FactorialInput

/-!
# Completing a partial comparator for a purely periodic word

Partial comparators for purely periodic words can be made total at no cost.
-/

@[expose] public section

namespace FactorBound.Live

variable {k n p : ℕ} {A : Type} (hk : 2 ≤ k)

include hk in
lemma pad (r x y : ℕ) (hx : x < k ^ r) (hy : y < k ^ r) :
    ∃ v : List (Col k), ∀ q : Query,
      (v.foldl extend q).pos false = q.pos false * k ^ r + x ∧
      (v.foldl extend q).pos true = q.pos true * k ^ r + y := by
  induction r generalizing x y with
  | zero =>
    simp only [pow_zero] at hx hy
    refine ⟨[], fun q => ?_⟩
    simp [show x = 0 by omega, show y = 0 by omega]
  | succ r ih =>
    have small {a : ℕ} (ha : a < k^(r+1)) : a/k < k^r :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by rwa [←pow_succ])
    obtain ⟨v, hv⟩ := ih _ _ (small hx) (small hy)
    let digit (a : ℕ) : Fin k := ⟨a%k, Nat.mod_lt a (by omega)⟩
    let d : Col k := (fun i => if i then digit y else digit x, digit 0)
    have recover (a b : ℕ) :
        (b*k^r+a/k)*k+a%k = b*k^(r+1)+a := by
      rw [Nat.add_mul, Nat.mul_assoc b, ←pow_succ, Nat.add_assoc,
        Nat.mul_comm (a/k), Nat.div_add_mod]
    refine ⟨v++[d], fun q => ?_⟩
    obtain ⟨u, w⟩ := hv q
    simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, extend, u, w, d,
      Bool.false_eq_true, ite_false, ite_true, digit, recover, and_self]

include hk in
theorem extendible (h : ℕ → A) (hp : 0 < p) (per : ∀ i, h (i + p) = h i)
    (w : List (Col k)) :
    ∃ v : List (Col k), equalAt h ((w++v).foldl extend initial) := by
  let q := w.foldl extend initial
  have periodic (a b : ℕ) : h (a+b*p) = h a := by
    induction b with
    | zero => simp
    | succ b ih => rw [Nat.succ_mul, ←Nat.add_assoc, per, ih]
  have value (a : ℕ) : h a = h (a%p) := by
    have e := periodic (a%p) (a/p)
    rwa [Nat.mul_comm (a/p), Nat.mod_add_div] at e
  have big : p < k^p := Nat.lt_pow_self hk
  let a := q.pos false * k^p
  let b := q.pos true * k^p
  obtain ⟨v, hv⟩ := pad hk p (b%p) (a%p)
    ((Nat.mod_lt _ hp).trans big) ((Nat.mod_lt _ hp).trans big)
  refine ⟨v, ?_⟩
  rw [List.foldl_append]
  obtain ⟨u, z⟩ := hv q
  intro i _
  rw [u, z]
  change h (a + b%p + i) = h (b + a%p + i)
  have eq : (a + b%p) ≡ (b + a%p) [MOD p] := by
    unfold Nat.ModEq
    rw [Nat.add_mod_mod, Nat.add_mod_mod, Nat.add_comm a]
  exact (value _).trans ((congrArg h (show (a + b%p+i)%p = (b + a%p+i)%p from
    eq.add_right i)).trans (value _).symm)

include hk in
theorem totalize (h : ℕ → A) (hp : 0 < p) (per : ∀ i, h (i + p) = h i)
    (start : Fin n) (f : Fin n → Col k → Option (Fin n)) (out : Fin n → Bool)
    (correct : ∀ w, accepts start f out w ↔ equalAt h (w.foldl extend initial)) :
    ∃ g : Fin n → Col k → Fin n,
      (∀ u d z, f u d = some z → g u d = z) ∧
      ∀ w : List (Col k), out (w.foldl g start) = true ↔ equalAt h (w.foldl extend initial) := by
  let step (u : Option (Fin n)) (d : Col k) := u.bind (fun z => f z d)
  let run (w : List (Col k)) := w.foldl step (some start)
  have dead (v : List (Col k)) : v.foldl step none = none := by
    induction v with
    | nil => rfl
    | cons _ _ ih => exact ih
  have live (w : List (Col k)) : run w ≠ none := by
    obtain ⟨v, yes⟩ := extendible hk h hp per w
    have acc := (correct _).mpr yes
    change ((w++v).foldl step (some start)).any out = true at acc
    rw [List.foldl_append] at acc
    intro no
    unfold run at no
    rw [no, dead] at acc
    contradiction
  let g (u : Fin n) (d : Col k) := (f u d).getD start
  have agrees (u d z) (e : f u d = some z) : g u d = z := by simp [g, e]
  have eq (w : List (Col k)) : run w = some (w.foldl g start) := by
    induction w using List.reverseRecOn with
    | nil => rfl
    | append_singleton w d ih =>
      have h := live (w++[d])
      unfold run at h ih ⊢
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, ih, step,
        Option.bind_some] at h ⊢
      cases e : f (w.foldl g start) d with
      | none => exact (h e).elim
      | some z => rw [agrees _ _ _ e]
  refine ⟨g, agrees, fun w => ?_⟩
  rw [←correct]
  change _ ↔ (run w).any out = true
  rw [eq]
  rfl

end FactorBound.Live
