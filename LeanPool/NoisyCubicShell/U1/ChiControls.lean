/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.NoisyCubicShell.U1.ChiPrediction
public import Mathlib.Tactic.FinCases
public import Mathlib.Data.ZMod.Basic

/-! # Chi Controls -/

@[expose] public section
namespace U1.Chi
open Finset
noncomputable section
variable {G I H : Type*} [AddCommGroup G] [Fintype G] [Fintype I] [DecidableEq I] [Fintype H]
/-- At zero detector bias there is no discrepancy even when heat is revealed. -/
theorem zero_bias_joint (μ : H → ℝ) (L : I → AddChar G ℝ) (c : AddChar G ℝ) (hc : c + c = 0)
    (cn : c ≠ 0) (h : H → I → Bool) (z : H → Bool) :
    pearson (withHeat μ (fun τ => shell 0 L (h τ))) (withHeat μ (fun _ _ => fair I)) = 0 ∧
      pearson (withHeat μ (fun τ => target 0 L c (h τ) (z τ)))
          (withHeat μ (fun _ _ => fair I / 2)) =
        0 :=
  by
  constructor <;>
    simp only [heat_disintegrate, conditional_shell, conditional_target _ _ _ hc cn, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, W_zero_bias, add_zero, mul_zero,
      sum_const_zero]

omit [Fintype G] in
/-- A nonempty subset of the one-site test dictionary is exactly its singleton. -/
theorem singleton_enumerator (a c : AddChar G ℝ) (u : ℝ) :
    W (fun _ : Unit => a) c u = (if a = c then u else 0) := by
  classical
  have eu : (univ : Finset (Finset Unit)).erase ∅ = {{()}} :=
    by
    ext s
    simp only [mem_erase, mem_univ, and_true, mem_singleton]
    constructor
    · intro hs
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr hs
      cases x; ext i; cases i; simp [hx]
    · rintro rfl; simp
  simp [W, eu, term]

/-- A concrete nontrivial true character on a two-phase Haar space. -/
def testChar : AddChar (ZMod 2) ℝ
    where
  toFun := fun x => if x = 0 then 1 else -1
  map_zero_eq_one' := by simp
  map_add_eq_mul' :=
    by
    have dis (x : ZMod 2) : x = 0 ∨ x = 1 := by
      fin_cases x <;>
        first
        | exact Or.inl rfl
        | exact Or.inr rfl
    intro x y;
    rcases dis x with rfl | rfl <;> rcases dis y with rfl | rfl <;>
        simp only [show (1 : ZMod 2) + 1 = 0 by decide, zero_add, add_zero, one_ne_zero,
          ite_false, ite_true] <;>
      norm_num

theorem testChar_binary : testChar + testChar = 0 :=
  by
  apply AddChar.ext; intro g
  change (if g = 0 then (1 : ℝ) else -1) * (if g = 0 then 1 else -1) = 1
  split <;> norm_num
theorem testChar_nonzero : testChar ≠ 0 :=
  by
  intro hh
  have k := congrArg (fun f : AddChar (ZMod 2) ℝ => f 1) hh
  norm_num [testChar] at k

/-- The single matched shell label is a normalization control, not an assertion about
the cubic shell geometry. The noiseless target supplies no additional power of d. -/
theorem single_match_control (d : ℝ) (h : Unit → Bool) (z : Bool) :
    let L := fun _ : Unit => testChar
    pearson (shell d L h) (fun _ => fair Unit) = 0 ∧
      pearson (target d L testChar h z) (fun _ => fair Unit / 2) = d ^ 2 :=
  by
  dsimp only
  simp only [conditional_shell, conditional_target _ _ _ testChar_binary testChar_nonzero,
    singleton_enumerator, testChar_nonzero, ite_false, ite_true, zero_add, and_self]
end
end U1.Chi
