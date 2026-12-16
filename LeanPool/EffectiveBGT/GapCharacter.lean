/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.GapAlphabet
public import Mathlib.CategoryTheory.Category.Init

/-! The integral character module and its action by conjugation. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Finset Module
open scoped Pointwise

open Classical in
/-- Integer-valued additive characters of the group written additively. -/
abbrev Characters (K : Type) [Group K] := Additive K →+ ℤ

namespace Characters
variable {K : Type} [Group K]

open Classical in
/-- Evaluate an additive character at a group element. -/
def val (f : Characters K) (x : K) := f (Additive.ofMul x)

@[simp] theorem one (f : Characters K) : val f 1 = 0 := map_zero f

@[simp] theorem mul (f : Characters K) (x y : K) : val f (x * y) = val f x + val f y :=
  map_add f (Additive.ofMul x) (Additive.ofMul y)

@[simp] theorem inv (f : Characters K) (x : K) : val f x⁻¹ = -val f x :=
  map_neg f (Additive.ofMul x)

@[simp] theorem pow (f : Characters K) (x : K) (n : ℕ) : val f (x ^ n) = n * val f x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, mul, ih, Nat.cast_succ, add_mul, one_mul]

@[simp] theorem zero (x : K) : val (0 : Characters K) x = 0 := rfl
@[simp] theorem add (f g : Characters K) (x : K) : val (f + g) x = val f x + val g x := rfl
@[simp] theorem sub (f g : Characters K) (x : K) : val (f - g) x = val f x - val g x := rfl

@[simp] theorem smul (z : ℤ) (f : Characters K) (x : K) :
    val (z • f) x = z * val f x := by rw [val, AddMonoidHom.zsmul_apply, smul_eq_mul, val]

open Classical in
theorem ext {f g : Characters K} (e : ∀ x, val f x = val g x) : f = g :=
  AddMonoidHom.ext fun x => e x.toMul

open Classical in
/-- The linear operation on characters obtained by precomposing with an automorphism. -/
def action (σ : MulAut K) : Module.End ℤ (Characters K) where
  toFun f := f.comp (MulEquiv.toAdditive σ).toAddMonoidHom
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
theorem action_apply (σ : MulAut K) (f : Characters K) (x : K) :
    val (action σ f) x = val f (σ x) := rfl

open Classical in
theorem action_injective (σ : MulAut K) : Function.Injective (action σ) := by
  intro f g e
  apply ext
  intro x
  obtain ⟨y, rfl⟩ := σ.surjective x
  exact congrArg (fun c => val c y) e

open Classical in
theorem action_pow (σ : MulAut K) (n : ℕ) (f : Characters K) (x : K) :
    val ((action σ ^ n) f) x = val f ((σ ^ n) x) := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ (action σ), mul_apply_eq_comp, ih, action_apply, pow_succ' σ, MulAut.mul_apply]

variable {G : Type} [Group G] {N : Subgroup G} {F : Finset G} {g : G}

open Classical in
/-- The automorphism of the subgroup given by conjugation by a normalizing element. -/
def turn (h : g ∈ Subgroup.normalizer N) : MulAut N := N.normalizerMonoidHom ⟨g, h⟩

open Classical in
theorem turn_pow (h : g ∈ Subgroup.normalizer N) (i : ℕ) (x : N) :
    ((turn h ^ i) x).val = g ^ i * x.val * (g ^ i)⁻¹ := by
  rw [turn, ← map_pow]
  rfl

open Classical in
/-- The linear map recording a character's evaluations on a finite subset. -/
def eval (inc : ∀ x ∈ F, x ∈ N) : Characters N →ₗ[ℤ] (↥F → ℤ) where
  toFun f x := val f ⟨x.val, inc _ x.property⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

open Classical in
theorem eval_inj (inc : ∀ x ∈ F, x ∈ N) {p : ℕ} (pos : 0 < p)
    (test : ∀ x ∈ N, x ^ p ∈ gen F) : Function.Injective (eval inc) := by
  apply LinearMap.ker_eq_bot.mp
  rw [Submodule.eq_bot_iff]
  intro f hf
  let h : N →* Multiplicative ℤ := AddMonoidHom.toMultiplicative f
  have t : gen F ≤ h.ker.map N.subtype := by
    refine gen_le.mpr ?_
    intro x hx
    exact ⟨⟨x, inc _ hx⟩, congrFun (LinearMap.mem_ker.mp hf) ⟨x, hx⟩, rfl⟩
  apply ext
  intro x
  obtain ⟨y, hy, e⟩ := t (test x x.property)
  have eq : y = x ^ p := Subtype.ext e
  have z : val f y = 0 := hy
  rw [eq, pow] at z
  exact (mul_eq_zero.mp z).resolve_left (by positivity)

end Characters
end BGT.Gap
