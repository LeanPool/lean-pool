/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.LayerChain
public import LeanPool.EffectiveBGT.GlobalSeries
public import Mathlib.Tactic.Group

/-! Testing the upper central series on a generating set. A
commutator of the last possible weight is an additive coordinate. -/

@[expose] public noncomputable section
namespace BGT.Layers
open Subgroup
open scoped Pointwise commutatorElement

variable {W : Type} [Group W] {S : Finset W} {i : ℕ} {x y s : W}

open Classical in
theorem generators (gen : closure (S : Set W) = ⊤)
    (test : ∀ s ∈ S, ⁅x, s⁆ ∈ upperCentralSeries W i) :
    x ∈ upperCentralSeries W (i + 1) := by
  let f := QuotientGroup.mk' (upperCentralSeries W i)
  have h : closure (S : Set W) ≤ (centralizer {f x}).comap f := by
    apply (Subgroup.closure_le _).mpr
    intro a ha
    exact mem_centralizer_singleton_iff.mpr (Global.comm_mem.mp (test a ha)).symm
  rw [gen] at h
  apply mem_upperCentralSeries_succ_iff.mpr
  intro y
  exact Global.comm_mem.mpr (mem_centralizer_singleton_iff.mp (mem_comap.mp (h (mem_top y)))).symm

open Classical in
/-- A tuple of `i` letters of the alphabet indexing an iterated commutator. -/
def Path (S : Finset W) : ℕ → Type
  | 0 => Unit
  | i + 1 => ↥S × Path S i

open Classical in
/-- The iterated commutator of an element against the letters of a path. -/
def test (S : Finset W) : (i : ℕ) → W → Path S i → W
  | 0, x, _ => x
  | i + 1, x, p => test S i ⁅x, p.1.val⁆ p.2

open Classical in
theorem detect (gen : closure (S : Set W) = ⊤) :
    (∀ p, test S i x p = 1) ↔ x ∈ upperCentralSeries W i := by
  induction i generalizing x with
  | zero =>
    constructor
    · exact fun h => h ()
    exact fun h _ => h
  | succ i ih =>
    constructor
    · intro h
      exact generators gen (fun s hs => ih.mp (fun p => h (⟨s, hs⟩, p)))
    intro h p
    exact ih.mpr (mem_upperCentralSeries_succ_iff.mp h p.1.val) p.2

open Classical in
theorem central (h : x ∈ upperCentralSeries W (i + 1)) (p : Path S i) :
    test S i x p ∈ center W := by
  induction i generalizing x with
  | zero => rw [← upperCentralSeries_one]; exact h
  | succ i ih => exact ih (mem_upperCentralSeries_succ_iff.mp h p.1.val) p.2

open Classical in
theorem comm_mul (x y s : W) :
    ⁅x * y, s⁆ = x*⁅y, s⁆*x⁻¹*⁅x, s⁆ := by
  simp only [commutatorElement_def]
  group

open Classical in
theorem mapped (x : W) {z : W} (h : z ∈ upperCentralSeries W (i + 1)) :
    let f := QuotientGroup.mk' (upperCentralSeries W i)
    f x * f z = f z * f x :=
  (Global.comm_mem.mp (mem_upperCentralSeries_succ_iff.mp h x)).symm

open Classical in
theorem test_eq (h : x * y⁻¹ ∈ upperCentralSeries W i) (p : Path S i) :
    test S i x p = test S i y p := by
  induction i generalizing x y with
  | zero =>
    change x * y⁻¹ = 1 at h
    exact mul_inv_eq_one.mp h
  | succ i ih =>
    apply ih (x := ⁅x, p.1.val⁆) (y := ⁅y, p.1.val⁆) _ p.2
    let f := QuotientGroup.mk' (upperCentralSeries W i)
    let z := x * y⁻¹
    have e : x = z * y := (inv_mul_cancel_right _ _).symm
    have a : f ⁅z, p.1.val⁆ = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (mem_upperCentralSeries_succ_iff.mp h _)
    apply (QuotientGroup.eq_one_iff _).mp
    change f _ = 1
    rw [e, comm_mul, map_mul, map_mul, map_mul, map_mul, map_inv,
      ← mapped ⁅y, p.1.val⁆ (z := z) h, a]
    rw [mul_inv_cancel_right, mul_one, ← map_mul, mul_inv_cancel, map_one]

open Classical in
theorem test_step (a : ⁅x, s⁆ ∈ upperCentralSeries W (i + 1))
    (b : ⁅y, s⁆ ∈ upperCentralSeries W (i + 1)) (p : Path S i) :
    test S i ⁅x * y, s⁆ p = test S i (⁅x, s⁆*⁅y, s⁆) p := by
  apply test_eq
  let f := QuotientGroup.mk' (upperCentralSeries W i)
  apply (QuotientGroup.eq_one_iff _).mp
  change f _ = 1
  rw [map_mul, map_inv, mul_inv_eq_one, comm_mul, map_mul, map_mul, map_mul, map_inv,
    mapped x b, mul_inv_cancel_right, map_mul, mapped ⁅y, s⁆ a]

open Classical in
theorem test_mul (a : x ∈ upperCentralSeries W (i + 1)) (b : y ∈ upperCentralSeries W (i + 1))
    (p : Path S i) :
    test S i (x * y) p = test S i x p * test S i y p := by
  induction i generalizing x y with
  | zero => rfl
  | succ i ih =>
    have u : ⁅x, p.1.val⁆ ∈ upperCentralSeries W (i + 1) :=
      mem_upperCentralSeries_succ_iff.mp a p.1.val
    have v : ⁅y, p.1.val⁆ ∈ upperCentralSeries W (i + 1) :=
      mem_upperCentralSeries_succ_iff.mp b p.1.val
    exact (test_step u v p.2).trans (ih u v p.2)

end BGT.Layers
