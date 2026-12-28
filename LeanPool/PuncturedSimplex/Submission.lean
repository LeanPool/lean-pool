/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.Solution
meta import LeanPoolLinters.Challenge

/-!
# Farthest cosets of punctured binary simplex codes

Count in fixed coordinates first. Then vary the missing nonzero columns to obtain
the spectrum at the boundary length.
-/

challenge_pair

open Finset PuncturedSimplex

attribute [local instance low] Classical.propDecidable

public theorem problem_exact_counts :
    ∀ {I : Type*} [Fintype I] {r k : ℕ}
      (C : Submodule (ZMod 2) (I → ZMod 2))
      (_nz : ∀ i : I, (LinearMap.proj i).comp C.subtype ≠ 0)
      (_inj : Function.Injective (fun i : I => (LinearMap.proj i).comp C.subtype))
      (_rank : Module.finrank (ZMod 2) C = r) (_hr : 15 ≤ r)
      (_hk : 1 ≤ k) (_few : k ≤ r) (_length : Fintype.card I = 2 ^ r - k),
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
      (W.image fun y => {w : I → ZMod 2 | w - y ∈ C}).card = m ∧ W.card = N * m :=
  PuncturedSimplex.exact_counts

public theorem problem_check_spectrum :
    ∀ {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
      (r m : ℕ) (_rank : Module.finrank (ZMod 2) V = r) (_hr : 15 ≤ r),
    (∃ T : Finset V, 0 ∉ T ∧ T.card = r - 1 ∧
      fromWords (Subtype.val : (univ \ insert 0 T : Finset V) → V) (2 ^ r / 2 - r) = m) ↔
    m = 1 ∨ m = 1 + 5 * (2 ^ r / 4) ∨ m = 1 + 3 * (2 ^ r / 4) ^ 2 :=
  PuncturedSimplex.check_spectrum
