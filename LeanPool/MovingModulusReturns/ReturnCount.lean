/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDefs

public section

/-!
# Short gaps and translated counting windows

Both endpoints of a HitList are inclusive.  No completeness assumption
on the list of hits is needed, only strict ordering and membership.
-/

namespace ReturnWindow
open CarryBridge

private theorem shortGap {s t q K x : Int} {ys : List Int}
    (hits : HitList s t q K (x :: ys)) (pos : 1 ≤ ys.length) :
    ∃ b u g : Int, x < b ∧ b ≤ t ∧ x ≤ u ∧ 1 ≤ g ∧ u+g ≤ b ∧
      Near q K b ∧ Near q K u ∧ Near q K (u+g) ∧
      (ys.length : Int)*g ≤ b-x := by
  induction ys generalizing x with
  | nil => simp at pos
  | cons y ys ih =>
    have pair := List.pairwise_cons.mp hits.1
    have xy : x < y := pair.1 y List.mem_cons_self
    have nx := (hits.2 x List.mem_cons_self).2.2
    have rest : HitList s t q K (y :: ys) :=
      ⟨pair.2, fun i hi => hits.2 i (List.mem_cons_of_mem x hi)⟩
    have hy := rest.2 y List.mem_cons_self
    have nxy : Near q K (x + (y-x)) := by
      rw [show x + (y-x) = y by omega]
      exact hy.2.2
    by_cases noTail : ys = []
    · subst ys
      refine ⟨y, x, y-x, xy, hy.2.1, by omega, by omega, by omega,
        hy.2.2, nx, nxy, ?_⟩
      change (1 : Int) * (y-x) ≤ y-x
      rw [Int.one_mul] <;> omega
    · have tailPos : 1 ≤ ys.length := by
        cases ys with
        | nil => exact False.elim (noTail rfl)
        | cons z zs => rw [List.length_cons]; omega
      obtain ⟨b, u, g, yb, bt, yu, gp, ub, nb, nu, nug, bound⟩ := ih rest tailPos
      by_cases smaller : g ≤ y-x
      · refine ⟨b, u, g, by omega, bt, by omega, gp, ub, nb, nu, nug, ?_⟩
        rw [List.length_cons, Int.natCast_add_one, Int.add_mul, Int.one_mul]
        omega
      · have le := Int.mul_le_mul_of_nonneg_left (show y-x ≤ g by omega)
          (show 0 ≤ (ys.length : Int) by omega)
        refine ⟨b, x, y-x, by omega, bt, by omega, by omega, by omega,
          nb, nx, nxy, ?_⟩
        rw [List.length_cons, Int.natCast_add_one, Int.add_mul, Int.one_mul]
        omega

/-- The first and last hits enclose a pair at distance at most the mean gap. -/
theorem many {s t q K : Int} {xs : List Int} (hits : HitList s t q K xs)
    (two : 2 ≤ xs.length) :
    ∃ a b u : Int, ∃ h : Nat, s ≤ a ∧ a < b ∧ b ≤ t ∧ a ≤ u ∧
      1 ≤ h ∧ u+h ≤ b ∧ Near q K a ∧ Near q K b ∧
      Near q K u ∧ Near q K (u+h) ∧ ((xs.length:Int)-1)*h ≤ b-a := by
  cases xs with
  | nil => simp at two
  | cons x ys =>
    rw [List.length_cons] at two
    obtain ⟨b, u, g, xb, bt, xu, gp, ub, nb, nu, nug, bound⟩ :=
      shortGap hits (by omega)
    have hx := hits.2 x List.mem_cons_self
    have cg : (g.toNat : Int) = g := by omega
    refine ⟨x, b, u, g.toNat, hx.1, xb, bt, xu, by omega, by omega,
      hx.2.2, nb, nu, ?_, ?_⟩
    · rw [cg]
      exact nug
    · rw [cg, show ((x :: ys).length : Int) - 1 = (ys.length : Int) by
          rw [List.length_cons]; omega]
      exact bound

private theorem countSpan {s t q K : Int} {xs : List Int}
    (hits : HitList s t q K xs) : xs.length ≤ (t+1-s).toNat := by
  induction xs generalizing s with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := hits.2 x List.mem_cons_self
    have pair := List.pairwise_cons.mp hits.1
    have rest : HitList (x+1) t q K xs := by
      refine ⟨pair.2, ?_⟩
      intro i hi
      have xi : x < i := pair.1 i hi
      exact ⟨by omega, (hits.2 i (List.mem_cons_of_mem x hi)).2⟩
    have smaller := ih rest
    rw [List.length_cons]
    omega

private theorem splitLength (xs : List Int) (p : Int → Bool) :
    xs.length = (xs.filter p).length + (xs.filter (fun i => !(p i))).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases hp : p x <;> simp [hp] <;> omega

private theorem cutHits {s t q K : Int} {xs : List Int}
    (hits : HitList s t q K xs) (c : Int) :
    ∃ ys zs : List Int, HitList s c q K ys ∧
      HitList (max s (c+1)) t q K zs ∧ xs.length = ys.length + zs.length := by
  let p : Int → Bool := fun i => decide (i ≤ c)
  refine ⟨xs.filter p, xs.filter (fun i => !(p i)),
    ⟨List.Pairwise.filter p hits.1, ?_⟩,
    ⟨List.Pairwise.filter (fun i => !(p i)) hits.1, ?_⟩, splitLength xs p⟩
  · intro i hi
    obtain ⟨mem, test⟩ := List.mem_filter.mp hi
    have h := hits.2 i mem
    have le : i ≤ c := by simpa [p] using test
    exact ⟨h.1, le, h.2.2⟩
  · intro i hi
    obtain ⟨mem, test⟩ := List.mem_filter.mp hi
    have h := hits.2 i mem
    have gt : ¬ i ≤ c := by simpa [p] using test
    exact ⟨by omega, h.2⟩

/-- Successive full windows may cover a final partial window as well. -/
private theorem tailBlocks {q K : Int} {A w C : Nat}
    (window : ∀ (a : Int) (ys : List Int), (A : Int) ≤ a →
      HitList a (a+(w:Int)) q K ys → ys.length ≤ C)
    (blocks : Nat) {s t : Int} {xs : List Int}
    (late : (A : Int) ≤ s) (cover : t < s + (((w+1)*blocks : Nat) : Int))
    (hits : HitList s t q K xs) : xs.length ≤ C*blocks := by
  induction blocks generalizing s xs with
  | zero =>
    rw [Nat.mul_zero] at cover
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      have hx := hits.2 x List.mem_cons_self
      omega
  | succ n ih =>
    obtain ⟨ys, zs, left, right, len⟩ := cutHits hits (s+(w:Int))
    have firstBound := window s ys late left
    rw [Nat.mul_succ] at cover
    have laterStart : (A:Int) ≤ max s (s+(w:Int)+1) := by omega
    have smaller : t < max s (s+(w:Int)+1) + (((w+1)*n : Nat) : Int) := by
      omega
    have rest := ih laterStart smaller right
    rw [Nat.mul_succ]
    omega

/-- A translated interval of at most X nonnegative integers contains
at most A early points and at most C points per remaining block.
The quotient (X+w)/(w+1) is the ceiling of X/(w+1) on naturals. -/
theorem blockCountOfSpan {s t q K : Int} {A w C X : Nat} {xs : List Int}
    (window : ∀ (a : Int) (ys : List Int), (A : Int) ≤ a →
      HitList a (a+(w:Int)) q K ys → ys.length ≤ C)
    (start : 0 ≤ s) (span : t < s+(X:Int)) (hits : HitList s t q K xs) :
    xs.length ≤ A+C*((X+w)/(w+1)) := by
  obtain ⟨ys, zs, early, late, len⟩ := cutHits hits ((A:Int)-1)
  have short := countSpan early
  have capacity : X ≤ (w+1)*((X+w)/(w+1)) := by
    have eq := Nat.mod_add_div (X+w) (w+1)
    have small := Nat.mod_lt (X+w) (show 0 < w+1 by omega)
    omega
  have laterStart : (A:Int) ≤ max s ((A:Int)-1+1) := by omega
  have cover : t < max s ((A:Int)-1+1) +
      (((w+1)*((X+w)/(w+1)) : Nat) : Int) := by omega
  have rest := tailBlocks window ((X+w)/(w+1)) laterStart cover late
  omega

/-- Inclusive-endpoint version for exactly X consecutive nonnegative integers. -/
theorem blockCount {s q K : Int} {A w C X : Nat} {xs : List Int}
    (window : ∀ (a : Int) (ys : List Int), (A : Int) ≤ a →
      HitList a (a+(w:Int)) q K ys → ys.length ≤ C)
    (start : 0 ≤ s) (hits : HitList s (s+(X:Int)-1) q K xs) :
    xs.length ≤ A+C*((X+w)/(w+1)) := by
  exact blockCountOfSpan (X := X) (t := s+(X:Int)-1) window start (by omega) hits

end ReturnWindow
