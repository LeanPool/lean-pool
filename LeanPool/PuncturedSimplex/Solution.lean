/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finiteness
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import LeanPool.PuncturedSimplex.SimplexFifteenProjective
public import LeanPool.PuncturedSimplex.SimplexCosetSpectrum

/-!
# Covering radius, farthest cosets and the boundary spectrum

The first theorem uses the coordinate functionals of the code itself. The second
varies the deleted set within a fixed binary vector space.
-/

@[expose] public section

open Finset
namespace PuncturedSimplex

variable {I : Type*} [Fintype I] {r k : ℕ}

open Classical in
/-- Covering radius, number of farthest cosets and number of farthest words
for projective binary codes of dimension at least 15 and length 2^r - k. -/
theorem exact_counts (C : Submodule (ZMod 2) (I → ZMod 2))
    (nz : ∀ i : I, (LinearMap.proj i).comp C.subtype ≠ 0)
    (inj : Function.Injective (fun i : I => (LinearMap.proj i).comp C.subtype))
    (rank : Module.finrank (ZMod 2) C = r) (hr : 15 ≤ r)
    (hk : 1 ≤ k) (few : k ≤ r) (length : Fintype.card I = 2 ^ r - k) :
    let N := 2 ^ r
    let q := N / 2 - k
    let _ := Fintype.ofFinite C
    let _ := ThreeWeight.General.IntegralWalsh.allForms (V := C)
    let T := (univ : Finset (C →ₗ[ZMod 2] ZMod 2)) \
      insert 0 (univ.image fun i : I => (LinearMap.proj i).comp C.subtype)
    let h := Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (↑T : Set (C →ₗ[ZMod 2] ZMod 2)))
    let m := if k = r then
      if LinearIndependent (ZMod 2) (fun x : T => x.val) then 1 + 5 * (N / 4)
      else if h = r - 2 ∧ (∑ x ∈ T, x) = 0 then 1 + 3 * (N / 4) ^ 2 else 1
      else 1
    let W := univ.filter fun y : I → ZMod 2 =>
      ∀ x ∈ C, q ≤ (univ.filter fun i => y i ≠ x i).card
    ((∀ y : I → ZMod 2, ∃ x ∈ C, (univ.filter fun i => y i ≠ x i).card ≤ q) ∧
      ∃ y : I → ZMod 2, ∀ x ∈ C, q ≤ (univ.filter fun i => y i ≠ x i).card) ∧
      (W.image fun y => {w | w - y ∈ C}).card = m ∧ W.card = N * m :=
  ThreeWeight.General.IntegralWalsh.Fifteen.all_lengths C nz inj rank hr hk few length

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

-- Expand cosets and distance before instantiating the coordinate type.

open Classical in
/-- Count cosets of the evaluation code whose minimum weight is at least q. -/
noncomputable def fromWords {I : Type*} [Fintype I] (g : I → V) (q : ℕ) : ℕ :=
  let C : Set (I → ZMod 2) :=
    Set.range (fun a : V →ₗ[ZMod 2] ZMod 2 => fun i => a (g i))
  let W := univ.filter fun y : I → ZMod 2 =>
    ∀ x ∈ C, q ≤ (univ.filter fun i => y i ≠ x i).card
  (W.image fun y => {w : I → ZMod 2 | w - y ∈ C}).card

open ThreeWeight.General.IntegralWalsh
open ThreeWeight.General.IntegralWalsh.Farthest

omit [Fintype V] in
theorem read_cosets {I : Type*} [Fintype I] (g : I → V) (q : ℕ) :
    (farCosets (code g) q).card = fromWords g q := rfl

open Classical in
/-- The three coset counts are exhaustive and each is attained in the given space. -/
theorem check_spectrum (r m : ℕ) (rank : Module.finrank (ZMod 2) V = r) (hr : 15 ≤ r) :
    (∃ T : Finset V, 0 ∉ T ∧ T.card = r - 1 ∧
      fromWords (Subtype.val : (univ \ insert 0 T : Finset V) → V) (2 ^ r / 2 - r) = m) ↔
    m = 1 ∨ m = 1 + 5 * (2 ^ r / 4) ∨ m = 1 + 3 * (2 ^ r / 4) ^ 2 := by
  have h := spectrum_iff rank hr m
  simp_rw [read_cosets] at h
  exact h

end PuncturedSimplex
