/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.RelativeLift
public import LeanPool.EffectiveBGT.Fibers
public import LeanPool.EffectiveBGT.TotalGroup

/-! A qualitative conclusion from a single regular coordinate system.
It suffices that the generators be small. Their number is unrestricted. -/

@[expose] public noncomputable section
namespace BGT.Gap
open Subgroup
open BGT.Local.Paths
open scoped Pointwise commutatorElement

variable {G : Type} [Group G] {S T V : Finset G}

open Classical in
theorem generator_comm (s : Alphabet S) (t : Alphabet T)
    (test : ∀ x ∈ S, ∀ y ∈ T, ⁅x, y⁆ ∈ gen V)
    (left : ∀ x ∈ S, ∀ y ∈ V, ⁅x, y⁆ ∈ gen V)
    (right : ∀ x ∈ T, ∀ y ∈ V, ⁅x, y⁆ ∈ gen V) :
    ⁅gen S, gen T⁆ ≤ gen V := by
  have act {X : Finset G} (step : ∀ x ∈ X, ∀ y ∈ V, ⁅x, y⁆ ∈ gen V) :
      ∀ x ∈ X, ∀ y ∈ gen V, x * y * x⁻¹ ∈ gen V := by
    intro x hx a ha
    apply conj_gen _ ha
    intro y hy
    simpa [commutatorElement_def] using (gen V).mul_mem (step x hx y hy) (letter hy)
  apply commutator_le.mpr
  intro x hx y hy
  apply lift_comm s (act left) _ hx
  intro z hz
  rw [← commutatorElement_inv]
  apply (gen V).inv_mem
  apply lift_comm t (act right) _ hy
  intro a ha
  rw [← commutatorElement_inv]
  exact (gen V).inv_mem (test z hz a ha)

namespace Small
variable {A : Finset G} {K : Local.Budget} (h : (Global.total G).Covered K A)
    (R : Regular (Global.total G) A K) {x y : G} {a : ℝ}

include h

open Classical in
theorem shrink (hx : x ∈ R.inner (1 / 100)) (hy : y ∈ R.inner a) (lo : a ≤ 1 / 100) :
    ⁅x, y⁆ ∈ R.inner (a / 2) := by
  let z := ⁅x, y⁆
  have a0 := R.nn (R.near h hx)
  have b0 := R.nn (R.near h hy)
  have px := R.four hx
  have py := R.four hy
  have yb : y ∈ R.inner (1 / 100) := R.mono lo hy
  have p : x * y ∈ R.inner (1 / 10) :=
    R.combine h hx yb (show (Global.total G).mul x y (x * y) from rfl) (by norm_num) (by norm_num)
  have q : y * x ∈ R.inner (1 / 10) :=
    R.combine h yb hx (show (Global.total G).mul y x (y * x) from rfl) (by norm_num) (by norm_num)
  have r : z ∈ R.inner 1 := by
    apply R.combine h p (R.inverse h q) _ (by norm_num) (by norm_num)
    change x * y * (y * x)⁻¹ = ⁅x, y⁆
    rw [commutatorElement_def]; group
  have z0 := R.nn (R.near h r)
  have d : R.t z ≤ 2 * R.t x * R.t y / 1000000 + R.t z * R.t (y * x) / 1000000 := by
    have := R.nn (R.near h q)
    apply R.sup (by positivity)
    intro i
    have p1 := R.error px py (show (Global.total G).mul x y (x * y) from rfl) i
    have q1 := R.error py px (show (Global.total G).mul y x (y * x) from rfl) i
    have e : (Global.total G).mul z (y * x) (x * y) := by
      change ⁅x, y⁆*(y * x) = x * y
      rw [commutatorElement_def]; group
    have t1 := R.error (R.four r) (R.four q) e i
    rw [abs_le] at p1 q1 t1 ⊢
    constructor <;> linarith only [p1, q1, t1]
  refine ⟨r.1,?_⟩
  change R.t z ≤ _
  linarith only [d, mul_le_mul_of_nonneg_left q.2 z0,
    mul_le_mul_of_nonneg_right hx.2 b0, hy.2, b0]

open Classical in
/-- The inner regular ball as a finite set. -/
def innerSet (a : ℝ) : Finset G := (R.inner_finite h a).toFinset

@[simp] theorem mem_innerSet : x ∈ innerSet h R a ↔ x ∈ R.inner a := Set.Finite.mem_toFinset _

open Classical in
theorem alpha (ap : 0 ≤ a) : Alphabet (innerSet h R a) := by
  refine ⟨(mem_innerSet h R).mpr (R.unit h ap),?_⟩
  intro x hx
  exact (mem_innerSet h R).mpr (R.inverse h ((mem_innerSet h R).mp hx))

open Classical in
theorem step (s : Alphabet S) (small : ∀ x ∈ S, x ∈ R.inner (1 / 100))
    (ap : 0 ≤ a) (lo : a ≤ 1 / 100) :
    ⁅gen S, gen (innerSet h R a)⁆ ≤ gen (innerSet h R (a / 2)) := by
  apply generator_comm s (alpha h R ap)
  · intro x hx y hy
    exact letter ((mem_innerSet h R).mpr (shrink h R (small _ hx) ((mem_innerSet h R).mp hy) lo))
  · intro x hx y hy
    exact letter ((mem_innerSet h R).mpr (shrink h R (small _ hx)
      (R.mono (by linarith : a / 2 ≤ a) ((mem_innerSet h R).mp hy)) lo))
  intro x hx y hy
  exact letter ((mem_innerSet h R).mpr (shrink h R (R.mono lo ((mem_innerSet h R).mp hx))
    (R.mono (by linarith : a / 2 ≤ a) ((mem_innerSet h R).mp hy)) lo))

open Classical in
theorem reaches_zero : ∃ n : ℕ, R.inner ((1 / 100) * (1 / 2) ^ n) ⊆ R.inner 0 := by
  let W := (innerSet h R (1 / 100)).filter (fun x => 0 < R.t x)
  by_cases e : W.Nonempty
  · obtain ⟨x, hx, t⟩ := Finset.exists_min_image W R.t e
    have p : 0 < R.t x := (Finset.mem_filter.mp hx).2
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one p (by norm_num : (1 : ℝ) / 2 < 1)
    have l := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := n)
    refine ⟨n, fun y hy => ⟨hy.1,?_⟩⟩
    by_contra! pos
    have b : y ∈ W := Finset.mem_filter.mpr ⟨(mem_innerSet h R).mpr (R.mono (by linarith) hy), pos⟩
    linarith [hy.2, t _ b]
  refine ⟨0, fun y hy => ⟨hy.1,?_⟩⟩
  by_contra! pos
  exact e ⟨y, Finset.mem_filter.mpr ⟨(mem_innerSet h R).mpr (by simpa using hy), pos⟩⟩

open Classical in
theorem finite_down (s : Alphabet S) (small : ∀ x ∈ S, x ∈ R.inner (1 / 100)) :
    FiniteDown (gen S) := by
  have bound (i : ℕ) :
      down (gen S) (gen S) i ≤ gen (innerSet h R ((1 / 100) * (1 / 2) ^ i)) := by
    induction i with
    | zero =>
      rw [pow_zero, mul_one]
      exact gen_mono fun x hx => (mem_innerSet h R).mpr (small x hx)
    | succ i ih =>
      rw [down, commutator_comm, pow_succ, ← mul_assoc, ← div_eq_mul_one_div]
      have l := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := i)
      exact (commutator_mono le_rfl ih).trans (step h R s small (by positivity) (by linarith))
  obtain ⟨n, hn⟩ := reaches_zero h R
  let I : Subgroup G := {
    carrier := R.inner 0
    one_mem' := R.unit h le_rfl
    inv_mem' := R.inverse h
    mul_mem' := fun {x y} hx hy => R.combine h hx hy
      (show (Global.total G).mul x y (x * y) from rfl) (by norm_num) (by norm_num) }
  have inc : down (gen S) (gen S) n ≤ I :=
    (bound n).trans (gen_le.mpr fun _ e => hn ((mem_innerSet h R).mp e))
  have : Finite I := (R.inner_finite h 0).to_subtype
  exact ⟨n, Finite.of_injective _ (Subgroup.inclusion_injective inc)⟩

end Small
end BGT.Gap
