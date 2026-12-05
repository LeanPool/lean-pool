/-
Copyright (c) 2026 Mark Gladden. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden
-/

module
public import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-! Native character algebra for the literal two-coordinate periodic
square torus. No orthogonality or Plancherel premise is supplied. -/

@[expose] public section

noncomputable section
open Finset Complex AddChar
open scoped ComplexConjugate
namespace C183Gradient

/-- A site of the square torus with side length `L`. -/
abbrev Site (L : ℕ) := ZMod L × ZMod L
variable {L : ℕ} [NeZero L]

/-- The standard complex additive character of the cyclic group. -/
def chi (k : ZMod L) : ℂ := ZMod.stdAddChar k
/-- The two-dimensional Fourier mode at frequency `k` evaluated at site `x`. -/
def mode (k x : Site L) : ℂ := chi (k.1*x.1)*chi (k.2*x.2)

theorem chi_add (a b : ZMod L) : chi (a+b)=chi a*chi b :=
  (ZMod.stdAddChar (N:=L)).map_add_eq_mul _ _

theorem chi_zero : chi (0:ZMod L)=1 := (ZMod.stdAddChar (N:=L)).map_zero_eq_one
theorem chi_one_iff (a : ZMod L) : chi a=1 ↔ a=0 := by
  rw [←chi_zero (L:=L)]
  exact ZMod.injective_stdAddChar.eq_iff

theorem chi_neg (a : ZMod L) : chi (-a)=conj (chi a) := by
  rw [chi, (ZMod.stdAddChar (N:=L)).map_neg_eq_inv]
  change (ZMod.stdAddChar a)⁻¹=conj (ZMod.stdAddChar a)
  rw [ZMod.stdAddChar_apply,←Circle.coe_inv,Circle.coe_inv_eq_conj]

theorem chi_sum (k : ZMod L) : (∑ x : ZMod L,chi (k*x))=if k=0 then (L:ℂ) else 0 := by
  classical
  by_cases e : k=0
  · simp [e,chi_zero,ZMod.card]
  · rw [ite_eq_right e]
    exact sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar L e)

theorem mode_zero (x : Site L) : mode 0 x=1 := by simp [mode,chi_zero]

theorem mode_symm (k x : Site L) : mode k x=mode x k := by simp [mode,mul_comm]

theorem mode_add_left (a b x : Site L) : mode (a+b) x=mode a x*mode b x := by
  simp only [mode,Prod.fst_add,Prod.snd_add,add_mul,chi_add]
  ring

theorem mode_add_right (k x y : Site L) : mode k (x+y)=mode k x*mode k y := by
  rw [mode_symm k (x+y),mode_add_left,mode_symm x k,mode_symm y k]

theorem mode_neg_left (k x : Site L) : mode (-k) x=conj (mode k x) := by
  simp [mode,chi_neg]

theorem mode_sum (k : Site L) : (∑ x : Site L,mode k x)=if k=0 then (L:ℂ)^2 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  simp only [mode,←mul_sum,←sum_mul,chi_sum]
  rcases k with ⟨k,l⟩
  by_cases a : k=0 <;> by_cases b : l=0 <;> simp [a,b,Prod.mk_eq_zero,pow_two]

theorem mode_pair (k l x : Site L) : conj (mode k x)*mode l x=mode (l-k) x := by
  rw [sub_eq_add_neg,mode_add_left,mode_neg_left,mul_comm]

/-- The unnormalized Fourier synthesis of a coefficient array. -/
def synthesise (q : Site L → ℂ) (x : Site L) : ℂ := ∑ k, q k*mode k x

theorem synthesise_energy_raw (q : Site L → ℂ) :
    (∑ x : Site L, normSq (synthesise q x))=(L:ℝ)^2*∑ k, normSq (q k) := by
  classical
  apply Complex.ofReal_injective
  push_cast
  have identity (x : Site L) :
      (normSq (synthesise q x):ℂ)=∑ k,∑ l,conj (q k)*q l*mode (l-k) x := by
    rw [normSq_eq_conj_mul_self]
    unfold synthesise
    simp only [map_sum,map_mul,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply sum_congr rfl
    intro k _
    apply sum_congr rfl
    intro l _
    rw [←mode_pair]
    ring
  simp_rw [identity]
  rw [Finset.sum_comm]
  have inner (k : Site L) : (∑ x : Site L,∑ l,conj (q k)*q l*mode (l-k) x)=
      ∑ l,conj (q k)*q l*(if l=k then (L:ℂ)^2 else 0) := by
    rw [Finset.sum_comm]
    simp_rw [←mul_sum, mode_sum, sub_eq_zero]
  simp_rw [inner]
  simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true,
    ←normSq_eq_conj_mul_self]
  rw [←sum_mul,mul_comm]

end C183Gradient
