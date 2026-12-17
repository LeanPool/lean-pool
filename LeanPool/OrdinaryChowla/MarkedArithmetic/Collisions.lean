/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Progressions.Estimates.BooleanCubeProduct
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Collisions -/

@[expose] public section
noncomputable section
open Finset
namespace Chowla.MarkedArithmetic

open OAI.Erdos3
open scoped BigOperators

variable {s D : ℕ} [NeZero D]

/-- Boolean vertex of a cube of dimension `s`. -/
abbrev Vertex (s : ℕ) := Fin s → Bool

lemma card_vertex (s : ℕ) : Fintype.card (Vertex s) = 2 ^ s := by
  simp [Vertex]

lemma cube_add {G : Type} [AddCommGroup G] (h k : Fin s → G) (ω : Vertex s) :
    cubeShift (h + k) ω = cubeShift h ω + cubeShift k ω := by
  unfold cubeShift
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  simp only [Pi.add_apply]
  split <;> simp

lemma cube_one {G : Type} [AddCommGroup G] (i : Fin s) (t : G) (ω : Vertex s) :
    cubeShift (Pi.single i t) ω = if ω i then t else 0 := by
  unfold cubeShift
  rw [sum_eq_single i]
  · simp
  · intro j _ h
    simp [Pi.single_eq_of_ne h]
  · simp

/-- Indicator that two different vertices give the same shift. -/
def clash (ω η : Vertex s) (h : Fin s → ZMod D) : ℝ :=
  if ω ≠ η ∧ cubeShift h ω = cubeShift h η then 1 else 0

lemma shift_clash {ω η : Vertex s} {i : Fin s} (hi : ω i ≠ η i) (h : Fin s → ZMod D) :
    (𝔼 t : ZMod D, clash ω η (h + Pi.single i t)) = (D : ℝ)⁻¹ := by
  have hn : ω ≠ η := fun he => hi (congrFun he i)
  rw [Fintype.expect_eq_sum_div_card, ZMod.card]
  simp only [clash, hn, ne_eq, not_false_eq_true, true_and, cube_add, cube_one]
  cases hω : ω i <;> cases hη : η i
  · exact (hi (hω.trans hη.symm)).elim
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ← sub_eq_iff_eq_add']
    simp [one_div]
  · simp only [Bool.false_eq_true, ↓reduceIte, add_zero, ← eq_sub_iff_add_eq']
    simp [one_div]
  · exact (hi (hω.trans hη.symm)).elim

lemma mean_translate {G B : Type} [AddCommGroup G] [Fintype G] [Fintype B] [Nonempty B]
    (f : G → ℝ) (v : B → G) (c : ℝ) (h : ∀ x, (𝔼 b, f (x + v b)) = c) :
    (𝔼 x, f x) = c := by
  have he (b : B) : (𝔼 x, f (x + v b)) = 𝔼 x, f x :=
    Fintype.expect_equiv (Equiv.addRight (v b)) (fun x => f (x + v b)) f (fun _ => rfl)
  have he' : (𝔼 b, 𝔼 x, f (x + v b)) = c := by
    rw [expect_comm]
    simp only [h, Fintype.expect_const]
  simpa only [he, Fintype.expect_const] using he'

lemma expect_clash (ω η : Vertex s) :
    (𝔼 h : Fin s → ZMod D, clash ω η h) ≤ (D : ℝ)⁻¹ := by
  by_cases he : ω = η
  · subst η
    simp [clash]
  · obtain ⟨i, hi⟩ : ∃ i, ω i ≠ η i := by
      by_contra! h
      exact he (funext h)
    exact (mean_translate (fun h : Fin s → ZMod D => clash ω η h)
      (fun t : ZMod D => Pi.single i t) _ (shift_clash hi)).le

/-- Number of ordered pairs of distinct vertices producing equal shifts. -/
def collisions (h : Fin s → ZMod D) : ℝ :=
  ∑ ω : Vertex s, ∑ η : Vertex s, clash ω η h

omit [NeZero D] in
lemma collisions_nonneg (h : Fin s → ZMod D) : 0 ≤ collisions h :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold clash; split <;> simp

omit [NeZero D] in
lemma collision_one {h : Fin s → ZMod D} (hbad : ¬ Function.Injective (cubeShift h)) :
    1 ≤ collisions h := by
  unfold Function.Injective at hbad
  push Not at hbad
  obtain ⟨ω, η, he, hn⟩ := hbad
  have hc (ω η : Vertex s) : 0 ≤ clash ω η h := by unfold clash; split <;> simp
  exact (show 1 ≤ clash ω η h by simp [clash, hn, he]).trans
    ((single_le_sum (fun η _ => hc ω η) (mem_univ η)).trans
      (single_le_sum (fun ω _ => sum_nonneg fun η _ => hc ω η) (mem_univ ω)))

lemma expect_collisions (s D : ℕ) [NeZero D] :
    (𝔼 h : Fin s → ZMod D, collisions h) ≤ (2 : ℝ) ^ s * (2 ^ s * (D : ℝ)⁻¹) := by
  unfold collisions
  simp only [expect_sum_comm]
  apply (sum_le_sum (fun ω _ => sum_le_sum (fun η _ => expect_clash (D:=D) ω η))).trans
  simp

end Chowla.MarkedArithmetic
