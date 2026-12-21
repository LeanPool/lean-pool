/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Basic
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Ordinary cutoff laws

The time interval `(0,b]` is sampled on the grid `n/X`, with mass `1/X`
at each point. An ultrafilter fixes all the bounded statistics simultaneously.
-/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
namespace Chowla.Law

/-- An ultrafilter along which the cutoff tends to infinity. -/
structure Cut where
  /-- Ultrafilter selecting the limiting cutoffs. -/
  U : Ultrafilter ℕ
  large : (U : Filter ℕ) ≤ atTop

/-- Real-valued observation indexed by the cutoff and the sample position. -/
abbrev Obs := ℕ → ℕ → ℝ

/-- A single bound controls the observation at all cutoffs and positions. -/
def Bdd (f : Obs) : Prop := ∃ C : ℝ, ∀ X n, |f X n| ≤ C

/-- The observation takes values in the closed unit interval about zero. -/
def UnitBound (f : Obs) : Prop := ∀ X n, |f X n| ≤ 1

/-- Sum over the first `b * X` positive integers divided by `X`. -/
def raw (b : ℕ) (f : Obs) (X : ℕ) : ℝ :=
  (∑ i ∈ range (b * X), f X (i + 1)) / (X : ℝ)

/-- Ultrafilter limit of the normalized sums. -/
def I (u : Cut) (b : ℕ) (f : Obs) : ℝ :=
  limUnder (u.U : Filter ℕ) (raw b f)

variable {f g : Obs} {C : ℝ}

theorem UnitBound.bdd (hf : UnitBound f) : Bdd f := ⟨1, hf⟩

theorem bdd_const (c : ℝ) : Bdd fun _ _ => c := ⟨|c|, fun _ _ => le_rfl⟩

theorem Bdd.add (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n + g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun X n => (abs_add_le _ _).trans (add_le_add (ha X n) (hb X n))⟩

theorem Bdd.sub (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n - g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  exact ⟨a + b, fun X n => (abs_sub _ _).trans (add_le_add (ha X n) (hb X n))⟩

theorem Bdd.mul (hf : Bdd f) (hg : Bdd g) : Bdd fun X n => f X n * g X n := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  refine ⟨a * b, fun X n => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (ha X n) (hb X n) (abs_nonneg _) ((abs_nonneg _).trans (ha X n))

theorem Bdd.abs (hf : Bdd f) : Bdd fun X n => |f X n| := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun X n => (abs_abs _).le.trans (ha X n)⟩

theorem Bdd.sq (hf : Bdd f) : Bdd fun X n => (f X n) ^ 2 := by
  simp only [pow_two]
  exact hf.mul hf

theorem Bdd.comp (hf : Bdd f) (p : ℕ → ℕ) : Bdd fun X n => f X (p n) := by
  obtain ⟨a, ha⟩ := hf
  exact ⟨a, fun X n => ha X _⟩

theorem bdd_sum {α : Type*} (s : Finset α) (F : α → Obs)
    (h : ∀ a ∈ s, Bdd (F a)) : Bdd fun X n => ∑ a ∈ s, F a X n := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_const 0
  | @insert a s ha ih =>
    rw [forall_mem_insert] at h
    simp only [sum_insert ha]
    exact h.1.add (ih h.2)

theorem abs_raw (b : ℕ) (hf : ∀ X n, |f X n| ≤ C) (X : ℕ) (hX : 0 < X) :
    |raw b f X| ≤ b * C := by
  rw [raw, abs_div, Nat.abs_cast, div_le_iff₀ (by positivity : (0 : ℝ) < X)]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_card_nsmul (range (b * X)) (fun i => |f X (i + 1)|) C (fun i _ => hf _ _)).trans
  rw [card_range, nsmul_eq_mul, Nat.cast_mul]
  exact le_of_eq (by ring)

theorem tendsto_I (u : Cut) (b : ℕ) (hf : Bdd f) :
    Tendsto (raw b f) (u.U : Filter ℕ) (𝓝 (I u b f)) := by
  obtain ⟨a, ha⟩ := hf
  apply tendsto_nhds_limUnder
  have hm : Set.Icc (-((b : ℝ) * a)) (b * a) ∈ u.U.map (raw b f) := by
    change ∀ᶠ X in (u.U : Filter ℕ), raw b f X ∈ Set.Icc _ _
    filter_upwards [(eventually_gt_atTop 0).filter_mono u.large] with X hX
    exact abs_le.mp (abs_raw b ha X hX)
  obtain ⟨x, _, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' _ hm
  exact ⟨x, hx⟩

end Chowla.Law
