/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Ladder.Marked
public import LeanPool.OrdinaryChowla.Waves.System
public import LeanPool.OrdinaryChowla.MarkedGraph.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Local tests in the terminal estimate -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

/-- A class of uncut scalar sequences on the integers. -/
abbrev Family := Set (ℤ → ℂ)

open scoped Classical in
/-- A test chosen separately for one interval of starts, including
the phase and complex conjugation from the harmonic pairing. -/
structure Test (T : Family) (h u : ℕ) (f : Word) : Prop where
  support : MarkedGraph.Supported u h f
  unit : UnitTest f
  shape : f = 0 ∨ ∃ w ∈ T, ∃ c : ℂ, ‖c‖ = 1 ∧ ∃ I : Set ℤ, I.OrdConnected ∧
    ∀ n : ℕ, f n = if (n : ℤ) ∈ I then c * conj (w n) else 0

variable {T : Family} {S U : Finset ℕ} {h u j X : ℕ} {A : Wave.Source}

open scoped Classical in
theorem Test.zero (T : Family) (h u : ℕ) : Test T h u 0 :=
  ⟨fun n hn => (hn rfl).elim, fun _ => by simp, Or.inl rfl⟩

/-- Absolute marked scores attained by admissible tests at the given start. -/
def tests (T : Family) (S U : Finset ℕ) (j h u : ℕ) : Set ℝ :=
  {x | ∃ f : Word, Test T h u f ∧ ‖score S U j h u f‖ = x}

/-- Supremum of the attainable absolute scores. -/
def bound (T : Family) (S U : Finset ℕ) (j h u : ℕ) : ℝ :=
  sSup (tests T S U j h u)

theorem zero_mem (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    0 ∈ tests T S U j h u := ⟨0, Test.zero .., by simp [score]⟩

theorem upper (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    BddAbove (tests T S U j h u) := by
  refine ⟨∑ n ∈ Ico u (u + h), ‖(Band.F S (Band.mark U) j n : ℂ)‖, ?_⟩
  rintro x ⟨f, hf, rfl⟩
  unfold score
  exact (norm_sum_le _ _).trans (sum_le_sum fun n _ => by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hf.unit n))

theorem bound_nonneg (T : Family) (S U : Finset ℕ) (j h u : ℕ) :
    0 ≤ bound T S U j h u := le_csSup (upper ..) (zero_mem ..)

theorem Test.le {f : Word} (hf : Test T h u f) (S U : Finset ℕ) (j : ℕ) :
    ‖score S U j h u f‖ ≤ bound T S U j h u :=
  le_csSup (upper ..) ⟨f, hf, rfl⟩

theorem Test.of_atom (A : Wave.Source) {a : Word} (ha : a ∈ A.system.atoms)
    {l r : ℕ} (hl : u ≤ l + 1) (hr : r < u + h) :
    Test A.tests h u (fun n => conj (cut l r a n)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro n hn
    simp [cut] at hn
    omega
  · intro n
    rw [Complex.norm_conj]
    exact A.system.bound (A.system.restrict l r ha) n
  · obtain ⟨b, ⟨w, hw, c, hc, I, hI, he⟩, rfl⟩ := ha
    refine Or.inr ⟨w, hw, conj c, by simpa using hc, Set.Ioc (l : ℤ) r ∩ I,
      Set.ordConnected_Ioc.inter hI, fun n => ?_⟩
    dsimp only [cut]
    rw [he, Set.mem_inter_iff, Set.mem_Ioc]
    simp only [Int.ofNat_lt, Int.ofNat_le]
    split_ifs <;> simp_all

theorem envelope (A : Wave.Source) (h u j : ℕ) (S U : Finset ℕ) :
    Sliding.Envelope A.system (fun n => (Band.F S (Band.mark U) j n : ℂ))
      u h (bound A.tests S U j h u) := by
  intro a ha l r hl hr
  have ht := (Test.of_atom A ha hl hr).le S U j
  refine le_trans (le_of_eq ?_) ht
  congr 1
  unfold corr score
  rw [← sum_subset (s₁ := Ioc l r) (s₂ := Ico u (u + h)) (by
    intro n hn
    rw [mem_Ioc] at hn
    rw [mem_Ico]
    omega) (fun n _ hn => by simp [cut, show ¬(l < n ∧ n ≤ r) from mt mem_Ioc.mpr hn])]
  exact sum_congr rfl fun n hn => by simp [cut, mem_Ioc.mp hn]

theorem sum_bound (s : Finset ℕ) {M : ℝ}
    (hm : ∀ f : ℕ → Word, (∀ u ∈ s, Test T h u (f u)) →
      ∑ u ∈ s, ‖score S U j h u (f u)‖ ≤ M) :
    ∑ u ∈ s, bound T S U j h u ≤ M := by
  induction s using Finset.induction_on generalizing M with
  | empty => simpa using hm 0 (by simp)
  | @insert i s hi ih =>
    rw [sum_insert hi, ← le_sub_iff_add_le]
    refine csSup_le ⟨0, zero_mem ..⟩ ?_
    rintro x ⟨g, hg, rfl⟩
    rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    apply ih
    intro f hf
    have hz := hm (Function.update f i g) (by
      intro v hv
      rcases mem_insert.mp hv with rfl|h
      · simpa using hg
      · simpa only [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi h)]
          using hf v h)
    rw [sum_insert hi, Function.update_self] at hz
    rw [le_sub_iff_add_le, add_comm]
    exact le_trans (le_of_eq (congrArg (_ + ·) (sum_congr rfl fun v hv => by
      rw [Function.update_of_ne (show v ≠ i from by rintro rfl; exact hi hv)]))) hz

end Chowla.Terminal
