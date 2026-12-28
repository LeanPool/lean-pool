/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.PuncturedSimplex.SimplexCosetCount
public import LeanPool.PuncturedSimplex.SimplexCode
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! The count for a binary linear code in its own coordinates. -/

@[expose] public section

namespace ThreeWeight.General.IntegralWalsh.Farthest
open Finset
noncomputable section

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
variable {I : Type*} [Fintype I] {g : I → V} {r : ℕ}

open Classical in
/-- A farthest word at covering radius q, defined using the code itself. -/
def farWords (C : Binary I) (q : ℕ) : Finset (I → ZMod 2) :=
  univ.filter fun y => ∀ x ∈ C, q ≤ separation x y

/-- A coset is the full translated set of codewords, not an orbit of
the automorphism group. -/
def translate (C : Binary I) (y : I → ZMod 2) : Set (I → ZMod 2) :=
  {w | w - y ∈ C}

/-- Cosets represented by words at distance at least q from C. -/
def farCosets (C : Binary I) (q : ℕ) : Finset (Set (I → ZMod 2)) :=
  (farWords C q).image (translate C)

omit [Fintype V] in
theorem farWords_code (g : I → V) (q : ℕ) : farWords (code g) q = words g q := by
  ext y
  simp only [farWords, words, mem_filter, mem_univ, true_and]
  constructor
  · exact fun h a => h _ ⟨a, rfl⟩
  · rintro h _ ⟨a, rfl⟩
    exact h a

omit [Fintype I] [Fintype V] in
theorem translate_code (g : I → V) : translate (code g) = coset g := by
  funext y
  ext w
  constructor
  · rintro ⟨a, h⟩
    change send g a = w - y at h
    have e : w = y + send g a := (sub_eq_iff_eq_add'.mp h.symm)
    exact ⟨a, fun i => congrFun e i⟩
  · rintro ⟨a, h⟩
    exact ⟨a, (sub_eq_iff_eq_add'.mpr (show w = y + send g a from funext h)).symm⟩

omit [Fintype V] in
theorem farCosets_code (g : I → V) (q : ℕ) : farCosets (code g) q = cosets g q := by
  rw [farCosets, farWords_code, translate_code]
  rfl

open Classical in
/-- A formula in terms of the actual puncture set T and the size N
of the ambient binary vector space. -/
def formula (T : Finset V) (r N : ℕ) : ℕ :=
  if LinearIndependent (ZMod 2) (fun x : T => x.val) then 1 + 5 * (N / 4)
  else if Module.finrank (ZMod 2) (flipHull T) = r - 2 ∧ (∑ v ∈ T, v) = 0 then
    1 + 3 * (N / 4) ^ 2
  else 1

omit [Fintype V] in
theorem independent_iff {T : Finset V} (omitted : T.card = r - 1) :
    LinearIndependent (ZMod 2) (fun x : T => x.val) ↔
    Module.finrank (ZMod 2) (flipHull T) = r - 1 := by
  have range : Set.range (fun x : T => x.val) = (↑T : Set V) := by
    ext x
    exact ⟨by rintro ⟨u, rfl⟩; exact u.property, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  have e := (Finsupp.linearCombination (ZMod 2) (fun x : T => x.val)).finrank_range_add_finrank_ker
  rw [Finsupp.range_linearCombination, range, Module.finrank_finsupp_self,
    Fintype.card_coe, omitted] at e
  rw [linearIndependent_iff_ker, ← Submodule.finrank_eq_zero]
  unfold flipHull
  omega

theorem number_formula (hr : 2 ≤ r) (omitted : (missing g).card = r - 1) :
    number g r = formula (missing g) r (2 ^ r) := by
  have e := pow_add (2 : ℕ) (r - 2) 2
  rw [Nat.sub_add_cancel hr, show (2 : ℕ) ^ 2 = 4 by decide] at e
  have q : (2 : ℕ) ^ r / 4 = 2 ^ (r - 2) := by omega
  unfold number formula
  simp only [independent_iff omitted, q]

theorem code_counts (pg : projective g) (rank : Module.finrank (ZMod 2) V = r)
    (hr : 15 ≤ r) (omitted : (missing g).card = r - 1) :
    let N := 2 ^ r
    let q := N / 2 - r
    let m := formula (missing g) r N
    covering (code g) q ∧ (farCosets (code g) q).card = m ∧
      (farWords (code g) q).card = N * m := by
  have h := threshold_counts pg rank hr omitted
  have e : (2 : ℕ) ^ r = 2 ^ (r - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ r by omega)]
  dsimp only
  rw [farCosets_code, farWords_code, ← radius_cover, ← number_formula (by omega) omitted,
    show (2 : ℕ) ^ r / 2 = 2 ^ (r - 1) by omega]
  exact h

/-- Intrinsic formulation for any binary linear code. The hypotheses
say precisely that its coordinate functionals are nonzero and distinct,
its dimension is r and its length is 2^r-r. -/
theorem intrinsic_counts (C : Binary I) (nz : ∀ i, columns C i ≠ 0)
    (inj : Function.Injective (columns C)) (rank : Module.finrank (ZMod 2) C = r)
    (hr : 15 ≤ r) (len : Fintype.card I = 2 ^ r - r) :
    let N := 2 ^ r
    let q := N / 2 - r
    let _ := Fintype.ofFinite C
    let _ := allForms (V := C)
    let m := formula (missing (columns C)) r N
    covering C q ∧ (farCosets C q).card = m ∧ (farWords C q).card = N * m := by
  let _ := Fintype.ofFinite C
  let _ := allForms (V := C)
  have pg : projective (columns C) := ⟨⟨column_full C, nz⟩, inj⟩
  have rank' := (column_dim C).trans rank
  have size : Fintype.card (Form C) = 2 ^ r := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card, rank']
  have count := missing_count pg
  have growth : r < 2 ^ r := Nat.lt_two_pow_self
  have omitted : (missing (columns C)).card = r - 1 := by omega
  have h := code_counts pg rank' hr omitted
  rw [column_code] at h
  exact h

end
end ThreeWeight.General.IntegralWalsh.Farthest
