/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Test
public import LeanPool.OrdinaryChowla.Ladder.Growth
public import Mathlib.Order.Filter.Finite
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # From a fixed model to the terminal estimate -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

variable {ι : Type*} [Fintype ι] {S U : Finset ℕ} {j h u P Q X : ℕ}
  {T : Family} {x a b B C : ℝ} {A : Wave.Source}

/-- A roster of models suffices if every nonzero basic wave belongs to a model.
The number of models may depend on the inverse threshold. -/
def Covers (T : Family) (V : ι → Family) : Prop := ∀ w ∈ T, w = 0 ∨ ∃ i, w ∈ V i

theorem split_models {V : ι → Family} (hc : Covers T V) :
    bound T S U j h u ≤ ∑ i, bound (V i) S U j h u := by
  classical
  refine csSup_le ⟨0, zero_mem ..⟩ ?_
  rintro x ⟨f, hf, rfl⟩
  have hn (i : ι) (_ : i ∈ (univ : Finset ι)) := bound_nonneg (V i) S U j h u
  have hz (hf₀ : f = 0) : ‖score S U j h u f‖ ≤ ∑ i, bound (V i) S U j h u := by
    subst f
    simpa [score] using sum_nonneg hn
  rcases hf.shape with h|⟨w, hw, c, hu, I, hI, hf'⟩
  · exact hz h
  rcases hc w hw with rfl|⟨i, hi⟩
  · apply hz
    funext n
    simp [hf']
  have hi' : Test (V i) h u f := ⟨hf.support, hf.unit, Or.inr ⟨w, hi, c, hu, I, hI, hf'⟩⟩
  exact (hi'.le S U j).trans (single_le_sum hn (mem_univ i))

/-- Uniform bound on the sum of absolute marked scores over the dyadic block starts. -/
def LocalSum (T : Family) (S U : Finset ℕ) (j h X : ℕ) (η : ℝ) : Prop :=
  ∀ f : ℕ → Word, (∀ u ∈ Ico X (2 * X), Test T h u (f u)) →
    ∑ u ∈ Ico X (2 * X), ‖score S U j h u (f u)‖ ≤ η * X * h

theorem combine {V : ι → Family} (hc : Covers A.tests V)
    (hx : 1 < x) (hr : 1 ≤ R x) (hi : 2 * (Fintype.card ι : ℝ) ≤ R x)
    (hV : ∀ i, LocalSum (V i) S U j h ⌈x⌉₊ (1 / (R x) ^ 2)) :
    OnDyadic A.system (fun n => (Band.F S (Band.mark U) j n : ℂ)) x h := by
  refine ⟨bound A.tests S U j h, fun u _ => bound_nonneg ..,
    fun u _ => envelope A h u j S U, ?_⟩
  let X := ⌈x⌉₊
  have hsub : points x (2 * x) ⊆ Ico X (2 * X) :=
    Ico_subset_Ico le_rfl (Nat.ceil_le.mpr (by
      push_cast
      exact mul_le_mul_of_nonneg_left (Nat.le_ceil x) (by norm_num)))
  have h₀ : (X : ℝ) ≤ 2 * x := by
    unfold X
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ => bound_nonneg ..)).trans ?_
  refine (sum_le_sum (fun _ _ => split_models hc)).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun i _ => sum_bound _ (hV i))).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul]
  have hx' : 0 < x := by linarith
  have hr' : 0 < R x := by linarith
  calc
    _ ≤ (R x / 2) * ((1 / (R x) ^ 2) * (2 * x) * h) := by
      gcongr
      linarith
    _ = _ := by field_simp

/-- Fixed parameters can be chosen in advance of the number of prime slots.
The length range may be chosen afterwards. -/
def ModelEstimate (T : Family) (b : ℝ) : Prop :=
  ∀ a B : ℝ, 0 < a → b ≤ B →
    ∀ᶠ j : ℕ in atTop, ∀ C : ℝ, 0 < C →
      ∀ᶠ x : ℝ in atTop, ∀ P Q h : ℕ, ∀ S : Finset ℕ,
        TerminalWindow x P Q h S a b B C →
        LocalSum T S (primes Q) j h ⌈x⌉₊ (1 / (R x) ^ 2)

omit [Fintype ι] in
theorem marked [Finite ι] {V : ι → Family} (hc : Covers A.tests V) (hb : 2 ≤ b)
    (hV : ∀ i, ModelEstimate (V i) b) : Ladder.Marked A.system := by
  let _ := Fintype.ofFinite ι
  refine ⟨b, hb, fun a B ha hB => ?_⟩
  have hj := (eventually_all (ι:=ι)).mpr (fun i => hV i a B ha hB)
  filter_upwards [hj] with j hj
  intro C hC
  have hx := (eventually_all (ι:=ι)).mpr (fun i => hj i C hC)
  filter_upwards [hx, Ladder.R_tendsto.eventually_ge_atTop (2 * (Fintype.card ι : ℝ))]
    with x hx hr
  intro P Q h S hs
  exact combine hc hs.large hs.scale hr (fun i => hx i P Q h S hs)

end Chowla.Terminal
