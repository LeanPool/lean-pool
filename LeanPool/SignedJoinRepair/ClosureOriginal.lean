/-
Copyright (c) 2026 Ran Baixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ran Baixin
-/
module

public import LeanPool.SignedJoinRepair.ClosureBlockProof

/-!
# Exact obstruction to closure and the quotient computed by the inverse

The raw product takes ordinary union in the first mask. The two signed
row masks are still required to be disjoint in their respective pairs.
All sums are over the full domains of integer tables.
-/

@[expose] public section
namespace ClosureOriginal
open ClosureBlockSpec

variable {n : Nat}

/-- The signed union product with separate P and Q disjointness tests and no fold. -/
def raw (f g : Table n) : Table n := fun u =>
  isum (bags n) (fun x => isum (bags n) (fun y =>
    if compatible x y && hit (joined x y) u
    then f x * g y * sourceSign x y else 0))

/-- Sum the coefficients of all bags with the same image under the fold rho. -/
def foldTable (f : Table n) : Table n := fun u =>
  isum (bags n) (fun x => if hit (rho x) u then f x else 0)

/-- The raw product of any two clean tables on m positions is clean. -/
def Closed (m : Nat) : Prop :=
  ∀ f g : Table m, Clean f → Clean g → Clean (raw f g)

/-- Raw closes exactly at size zero and folds to star, recovered on clean inputs by blocks. -/
def ExactRepair : Prop :=
  ∀ m : Nat, (Closed m ↔ m = 0) ∧
    (∀ f g : Table m, foldTable (raw f g) = star f g) ∧
    (∀ f g : Table m, Clean f → Clean g → viaBlocks f g = foldTable (raw f g))

open ClosureBlockAlign

theorem raw_eq (f g : Table n) : raw f g = ClosureArrays.raw f g := by
  funext u
  simp only [raw, bags_eq, sign_eq] <;> rfl

theorem fold_eq (f : Table n) : foldTable f = ClosureArrays.push f := by
  funext u
  rw [foldTable, bags_eq]
  rfl

theorem folded_eq (f g : Table n) : foldTable (raw f g) = star f g := by
  rw [fold_eq, raw_eq, star_eq, ClosureArrays.star_is_push]

private theorem unit_clean (x : Bag n) (hx : ClosureExample.legal x = true) :
    Clean (ClosureArrays.point 1 x) := by
  intro y hy
  have h : x = y := Classical.byContradiction fun ne => hy (ClosureArrays.point_away 1 ne)
  exact h ▸ hx

private theorem minus_nonzero (k : Nat) : (-1 : Int) ^ k ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Int.pow_succ, Int.mul_neg_one]
    omega

theorem closed_iff (m : Nat) : Closed m ↔ m = 0 := by
  constructor
  · intro cl
    by_cases hz : m = 0
    · exact hz
    let x : Bag m := fun _ => 4
    let y : Bag m := fun _ => 2
    have hx : ClosureExample.legal x = true :=
      (ClosureExample.every_iff _).mpr (fun _ => rfl)
    have hy : ClosureExample.legal y = true :=
      (ClosureExample.every_iff _).mpr (fun _ => rfl)
    have hc : ClosureExample.compatible x y = true :=
      (ClosureExample.every_iff _).mpr (fun _ =>
        (by decide : ClosureExample.Source.clear 4 2 = true))
    let w := ClosureExample.joined x y
    have nz : raw (ClosureArrays.point 1 x) (ClosureArrays.point 1 y) w ≠ 0 := by
      rw [raw_eq, ClosureArrays.raw, ClosureArrays.conv_point]
      change (if ClosureExample.compatible x y && ClosureArrays.hit w w
        then (1:Int) * 1 * ClosureExample.sign x y else 0) ≠ 0
      rw [hc, (ClosureArrays.hit_iff w w).mpr rfl]
      simpa only [Bool.and_self, ite_true, Int.one_mul, ClosureExample.sign] using
        minus_nonzero (ClosureExample.inversions x y)
    have hw : ClosureExample.legal w = true :=
      cl _ _ (unit_clean x hx) (unit_clean y hy) w nz
    have h0 := (ClosureExample.every_iff _).mp hw ⟨0, by omega⟩
    have imp : ClosureExample.allowed (ClosureExample.Source.union 4 2) ≠ true := by decide
    exact False.elim (imp h0)
  · rintro rfl f g _ _ x _
    rfl

theorem exact_repair : ExactRepair := by
  intro m
  refine ⟨closed_iff m, fun f g => folded_eq f g, ?_⟩
  intro f g hf hg
  rw [folded_eq, ClosureBlockProof.via_blocks hf hg]

end ClosureOriginal
end
