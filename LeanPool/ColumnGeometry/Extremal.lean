/-
Copyright (c) 2026 Ranbaixin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ranbaixin
-/
module

public import LeanPool.ColumnGeometry.Four
import all LeanPool.ColumnGeometry.Energy
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# A common full-support witness

The eight rows specify the original generator matrix. Splitting the same finite check
by four message bits bounds the size of each kernel reduction.
-/

@[expose] public section

namespace LeanPool.ColumnGeometry.Sharp

/-- Eight binary coefficients of the witness generator. -/
abbrev Message := Fin 8 → ZMod 2

/-- Rows of the binary generator matrix in the original coordinate order. -/
def rows : Fin 8 → Word :=
  ![![1, 1, 0, 0, 1, 1, 1, 1, 1, 1, 0, 1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 0,
      1, 0, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1, 1, 0, 1, 1, 1, 0, 1, 0, 0, 1],
    ![1, 1, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 1, 1, 1, 0, 0, 1, 1, 0,
      1, 0, 1, 0, 1, 0, 1, 1, 1, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1, 1,
      1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 0, 1, 0, 1, 0, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0,
      1, 1, 0, 0, 1, 1, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0,
      0, 0, 1, 1, 1, 1, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1,
      1, 1, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1,
      1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]]

/-- The linear combination of the eight rows with the given coefficients. -/
def encode (x : Message) : Word :=
  x 0 • rows 0 + x 1 • rows 1 + x 2 • rows 2 + x 3 • rows 3 +
  x 4 • rows 4 + x 5 • rows 5 + x 6 • rows 6 + x 7 • rows 7

/-- The linear encoding map whose range is the extremal code. -/
def generator : Message →ₗ[ZMod 2] Word where
  toFun := encode
  map_add' x y := by
    simp only [encode, Pi.add_apply, add_smul]
    ac_rfl
  map_smul' a x := by simp only [encode, Pi.smul_apply, smul_add, smul_assoc, RingHom.id_apply]

/-- The weight predicate of the original finite check for one message. -/
private abbrev WeightTest (x : Message) : Prop :=
  x ≠ 0 → weight (encode x) = 20 ∨ weight (encode x) = 24 ∨ weight (encode x) = 28

/-- One group of sixteen messages with a fixed initial segment. -/
private abbrev Batch (a b c d : ZMod 2) : Prop :=
  ∀ e f g h : ZMod 2, WeightTest ![a, b, c, d, e, f, g, h]

private theorem batch0000 : Batch 0 0 0 0 := by decide +kernel
private theorem batch0001 : Batch 0 0 0 1 := by decide +kernel
private theorem batch0010 : Batch 0 0 1 0 := by decide +kernel
private theorem batch0011 : Batch 0 0 1 1 := by decide +kernel
private theorem batch0100 : Batch 0 1 0 0 := by decide +kernel
private theorem batch0101 : Batch 0 1 0 1 := by decide +kernel
private theorem batch0110 : Batch 0 1 1 0 := by decide +kernel
private theorem batch0111 : Batch 0 1 1 1 := by decide +kernel
private theorem batch1000 : Batch 1 0 0 0 := by decide +kernel
private theorem batch1001 : Batch 1 0 0 1 := by decide +kernel
private theorem batch1010 : Batch 1 0 1 0 := by decide +kernel
private theorem batch1011 : Batch 1 0 1 1 := by decide +kernel
private theorem batch1100 : Batch 1 1 0 0 := by decide +kernel
private theorem batch1101 : Batch 1 1 0 1 := by decide +kernel
private theorem batch1110 : Batch 1 1 1 0 := by decide +kernel
private theorem batch1111 : Batch 1 1 1 1 := by decide +kernel

private theorem checkBit (P : ZMod 2 → Prop) (z : P 0) (o : P 1) : ∀ b, P b := by
  intro b
  have casesBit : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  rcases casesBit b with rfl | rfl
  · exact z
  · exact o

private theorem allBatches : ∀ a b c d : ZMod 2, Batch a b c d := by
  refine checkBit _ ?_ ?_ <;> refine checkBit _ ?_ ?_ <;> refine checkBit _ ?_ ?_
  · exact checkBit (Batch 0 0 0) batch0000 batch0001
  · exact checkBit (Batch 0 0 1) batch0010 batch0011
  · exact checkBit (Batch 0 1 0) batch0100 batch0101
  · exact checkBit (Batch 0 1 1) batch0110 batch0111
  · exact checkBit (Batch 1 0 0) batch1000 batch1001
  · exact checkBit (Batch 1 0 1) batch1010 batch1011
  · exact checkBit (Batch 1 1 0) batch1100 batch1101
  · exact checkBit (Batch 1 1 1) batch1110 batch1111

private theorem weights : ∀ x : Message, x ≠ 0 →
    weight (encode x) = 20 ∨ weight (encode x) = 24 ∨ weight (encode x) = 28 := by
  intro x
  have eta : ![x 0, x 1, x 2, x 3, x 4, x 5, x 6, x 7] = x := by
    funext i
    fin_cases i <;> rfl
  have h := allBatches (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) (x 7)
  rw [eta] at h
  exact h

private theorem inj : Function.Injective generator := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra h
  have w := weights x h
  change encode x = 0 at hx
  simp [hx, weight] at w

theorem spec :
    Module.finrank (ZMod 2) generator.range = 8 ∧ FullSupport generator.range ∧
    AllowedWeights generator.range := by
  refine ⟨?_, ?_, ?_⟩
  · rw [LinearMap.finrank_range_of_inj inj, Module.finrank_fin_fun]
  · have occupied : ∀ i : Position, ∃ t : Fin 8, rows t i ≠ 0 := by decide +kernel
    have unit : ∀ t : Fin 8, encode (fun j => if t = j then 1 else 0) = rows t := by
      decide +kernel
    intro i
    obtain ⟨t, ht⟩ := occupied i
    exact ⟨⟨rows t, (fun j => if t = j then 1 else 0), unit t⟩, ht⟩
  · rintro ⟨_, x, rfl⟩ h
    exact weights x (by intro he; subst x; exact h (Subtype.ext (map_zero _)))

open Finset PairEnergy

noncomputable section

open scoped Classical in
private theorem large : 4 ≤ count generator.range 0 := by
  let C := generator.range
  let f (i j : Position) := if i < j ∧ col C i + col C j = 0 then (1 : ℤ) else 0
  have nonneg (i j : Position) : 0 ≤ f i j := by unfold f; split <;> decide
  let s : Finset Position := {0, 2, 4, 6}
  have row (i : Position) (hi : i ∈ s) : (1 : ℤ) ≤ ∑ j, f i j := by
    have rel : ∀ k ∈ s, k < k + 1 ∧ ∀ r, rows r k = rows r (k + 1) := by decide +kernel
    have ok : col C i + col C (i + 1) = 0 := by
      apply AddMonoidHom.ext
      rintro ⟨_, x, rfl⟩
      change encode x i + encode x (i + 1) = 0
      simp only [encode, Pi.add_apply, Pi.smul_apply, (rel i hi).2]
      exact (by decide : ∀ u : ZMod 2, u + u = 0) _
    have eq : f i (i + 1) = 1 := ite_eq_left ⟨(rel i hi).1, ok⟩
    exact eq.ge.trans (single_le_sum (f := f i) (fun j _ => nonneg i j) (mem_univ _))
  have t : (∑ _i ∈ s, (1 : ℤ)) = 4 := by decide +kernel
  exact t.ge.trans ((sum_le_sum row).trans (sum_le_sum_of_subset_of_nonneg
    (subset_univ s) (fun i _ _ => sum_nonneg (fun j _ => nonneg i j))))

open scoped Classical in
theorem attain (C : Code) [Fintype C] (eq : C = generator.range) :
    (∑ i : Position, ∑ j : Position, if i < j ∧ (∀ x : C, x.val i = x.val j)
      then (1 : ℤ) else 0) = 4 ∧
    (univ.filter fun x : C => weight x.val = 24).card = 67 := by
  let : Fintype (Label C) := Fintype.ofInjective (fun l : Label C => (l : C → ZMod 2))
    DFunLike.coe_injective
  have dim : Module.finrank (ZMod 2) C = 8 := eq.symm ▸ spec.1
  have hw : AllowedWeights C := eq.symm ▸ spec.2.2
  have size : Fintype.card C = 256 := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2), dim, ZMod.card]
    decide
  have p : count C 0 = 4 := le_antisymm (equal_pairs_le_four C dim hw) (by rw [eq]; exact large)
  have z := central C size hw
  refine ⟨?_, by omega⟩
  have e (i j) : col C i + col C j = 0 ↔ ∀ x : C, x.val i = x.val j := by
    constructor
    · intro t x
      exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ (DFunLike.congr_fun t x)
    · intro l
      apply AddMonoidHom.ext
      intro x
      change x.val i + x.val j = 0
      rw [l x]
      exact (by decide : ∀ a : ZMod 2, a + a = 0) _
  simpa only [count, e] using p

end

end LeanPool.ColumnGeometry.Sharp
