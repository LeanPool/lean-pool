/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.MovingModulusReturns.ReturnDensity

public section

/-!
# Counting actual occurrences in a translated interval

Each eligible index is counted once, even if several grid points are close.
-/
namespace ReturnWindow
open CarryBridge

/-- The `X` consecutive integers starting at `s`, in increasing order. -/
@[expose] def interval (s : Int) (X : Nat) : List Int :=
  Nat.rec (motive := fun _n => Int → List Int)
    (fun _s => []) (fun _n tail a => a :: tail (a+1)) X s

/-- Test whether some numerator from zero through `q` satisfies the grid inequality at `i`. -/
@[expose] def gridAt (q K : Nat) (i : Int) : Bool :=
  (List.range (q+1)).any (fun r =>
    decide (-((q:Int)*K) ≤ (q:Int)*seq i - i*r ∧
            (q:Int)*seq i - i*r ≤ (q:Int)*K))

/-- Count grid hits in `[s, s + X)`, counting each index once even when several bands overlap. -/
@[expose] def visits (s X q K : Nat) : Nat :=
  ((interval s X).filter (gridAt q K)).length

/-- Count the indices in `[s, s + X)` at which the sequence equals `k`. -/
@[expose] def occurrences (s X k : Nat) : Nat :=
  ((interval s X).filter (fun i => decide (seq i = (k:Int)))).length

theorem intervalSucc (s : Int) (n : Nat) :
    interval s (n+1) = s :: interval (s+1) n := rfl

theorem memInterval {s i : Int} {X : Nat} :
    i ∈ interval s X ↔ s ≤ i ∧ i < s + (X:Int) := by
  induction X generalizing s with
  | zero =>
    rw [show interval s 0 = [] by rfl]
    simp
  | succ n ih =>
    rw [intervalSucc, List.mem_cons, ih]
    omega

theorem sortedInterval (s : Int) (X : Nat) :
    (interval s X).Pairwise (· < ·) := by
  induction X generalizing s with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    rw [intervalSucc, List.pairwise_cons]
    exact ⟨fun i hi => by have h := memInterval.mp hi; omega, ih (s+1)⟩

theorem gridAtIff (q K : Nat) (i : Int) : gridAt q K i = true ↔ Near q K i := by
  simp only [gridAt,List.any_eq_true,List.mem_range,decide_eq_true_eq,Near]
  constructor
  · rintro ⟨r,hr,e⟩
    exact ⟨r,by omega,by omega,e⟩
  · rintro ⟨r,h₀,h₁,e⟩
    refine ⟨r.toNat,by omega,?_⟩
    rw [Int.toNat_of_nonneg h₀]
    exact e

theorem gridHits (s X q K : Nat) :
    HitList s ((s:Int)+X-1) q K ((interval s X).filter (gridAt q K)) := by
  refine ⟨(sortedInterval s X).filter _, ?_⟩
  intro i hi
  obtain ⟨hx,hg⟩ := List.mem_filter.mp hi
  obtain ⟨a,b⟩ := memInterval.mp hx
  exact ⟨a,by omega,(gridAtIff q K i).mp hg⟩

end ReturnWindow
