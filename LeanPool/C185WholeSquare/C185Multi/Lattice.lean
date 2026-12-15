/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/
module

public import LeanPool.C185WholeSquare.C185Multi.Cascade

/-!
# Lattice in multi
-/

@[expose] public section
noncomputable section
open MeasureTheory Set C185Square C185Collar C185Screen
namespace C185Multi
/-- The number of admissible start positions per coordinate for a full 41-edge window. -/
def width (N : ℕ) := N+1-41
/-- Indices for window starts with first-coordinate stride q and unrestricted second coordinate. -/
abbrev Slot (N q : ℕ) := Fin (width N / q) × Fin (width N)
/-- Place a full window at the start indexed by its lattice slot. -/
def aligned (N q : ℕ) (hq : 0 < q) (j : Slot N q) : Cut N :=
  (⟨j.1.val*q,by
    have H := Nat.mul_le_mul_right q (Nat.succ_le_of_lt j.1.isLt)
    have G := Nat.div_mul_le_self (width N) q
    rw [Nat.succ_mul] at H
    change _<width N; omega⟩,j.2)
theorem aligned_clear (N q : ℕ) (hq : 21 ≤ q) (u v : Slot N q) (ne : v ≠ u) :
    center (aligned N q (by omega) v) ∉ range (edge N 41 (aligned N q (by omega) u)) := by
  rintro ⟨j,h⟩
  have x := congrArg (fun z : Edge N => z.1.val) h
  have y := congrArg (fun z : Edge N => z.2.val) h
  change u.1.val*q + j.val = v.1.val*q+20 at x
  change u.2.val + (41-(j.val+1)) = v.2.val+20 at y
  have eqx : u.1.val=v.1.val := by
    rcases lt_trichotomy u.1.val v.1.val with lt|eq|gt
    · have g := Nat.mul_le_mul_right q (Nat.succ_le_of_lt lt)
      rw [Nat.succ_mul] at g; omega
    · exact eq
    · have g := Nat.mul_le_mul_right q (Nat.succ_le_of_lt gt)
      rw [Nat.succ_mul] at g; omega
  exact ne (Prod.ext (Fin.ext eqx.symm) (Fin.ext (by rw [eqx] at x; omega)))
theorem ordered_aligned (N q : ℕ) (hq : 21 ≤ q) (U : List (Slot N q)) (hn : U.Nodup) :
    Ordered (U.map (aligned N q (by omega))) := by
  induction U with
  | nil => trivial
  | cons a L ih =>
    rw [List.nodup_cons] at hn
    refine ⟨?_,ih hn.2⟩
    intro b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hb
    exact aligned_clear N q hq a v (fun eq => hn.1 (eq ▸ hv))
/-- Enumerate the full windows on the stride-q grid of start positions. -/
def lattice (N q : ℕ) (hq : 21 ≤ q) :=
  (Finset.univ : Finset (Slot N q)).toList.map (aligned N q (by omega))
theorem lattice_size (N q : ℕ) (hq : 21 ≤ q) :
    (lattice N q hq).length = (width N/q)*width N := by simp [lattice,Slot]
theorem lattice_reverse (N q : ℕ) (hq : 21 ≤ q)
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] [NullSingletonClass ν]
    {c r d t s : ℝ} (H : C185Physical.LinearTail μ c r) (K : C185Physical.LinearTail ν d t)
    (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : s ≤ t) :
    C185Poisson.tv (fullMass N ν s) (C185Fine.runK (mass (lattice N q hq) ν s)
      (cascade μ s (lattice N q hq))) ≤ ((width N/q)*width N : ℕ) *
      (err d s + 2*C185Poisson.tv (window ν s) (window μ s)) := by
  simpa only [lattice_size] using telescope (lattice N q hq)
    (ordered_aligned N q hq _ (Finset.nodup_toList _)) H K hs h1 ht
end C185Multi
