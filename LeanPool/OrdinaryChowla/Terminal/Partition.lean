/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Terminal.Limits
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Combinatorics.Pigeonhole

/-! # Passing to a common bounded parameter on many blocks -/

@[expose] public section
open Filter Finset
open scoped Topology
noncomputable section
open scoped ComplexConjugate BigOperators
namespace Chowla.Terminal
open Levels Levels.Harmonic Ladder Law MarkedGraph

namespace Scene

variable {D : Scene} {T U : ℝ} {M N : ℕ → Word → Prop} {ι : Type*}

theorem Many.mono (h : D.Many T M) (ht : T ≤ U) : D.Many U M :=
  h.transfer ht (fun _ f hl hf => ⟨f, hf, hl.mono ht⟩)

theorem Many.map (h : D.Many T M)
    (hf : ∀ u f, D.Large T u f → M u f → N u f) : D.Many T N :=
  h.transfer le_rfl (fun u f hl hm => ⟨f, hf u f hl hm, hl⟩)

theorem Blocks_subset {V W : Finset ℕ} (h : Blocks D.X D.h (fun v : V => v.val))
    (hs : W ⊆ V) : Blocks D.X D.h (fun w : W => w.val) where
  extent w := h.extent ⟨w.val, hs w.property⟩
  sep w z hn := h.sep ⟨w.val, hs w.property⟩ ⟨z.val, hs z.property⟩
    (fun h => hn (Subtype.ext (congrArg (fun v : V => v.val) h)))

theorem y_pos {a b B C : ℝ} (h : D.Window a b B C) : 0 < D.Y := by
  have hx : 0 < D.x := zero_lt_one.trans h.large
  have hX : 0 < D.X := Nat.ceil_pos.mpr hx
  have hh : 0 < D.h := (pow_pos (by linarith [h.posQ]) _).trans_le h.length
  unfold Y MarkedGraph.height position
  positivity

/-- The same rational relation or vertical frequency may be retained
on a positive proportion of the original separated blocks. -/
theorem Many.partition (h : D.Many T M) (hy : 0 < D.Y)
    {A : Finset ι} {F : ι → ℕ → Word → Prop}
    (hT : T ≤ U) (hA : T * A.card ≤ U)
    (step : ∀ u, D.X ≤ u → u < 2 * D.X → ∀ f, D.Large T u f → M u f →
      ∃ i ∈ A, ∃ g, F i u g ∧ D.Large U u g) :
    ∃ i ∈ A, D.Many U (F i) := by
  classical
  obtain ⟨V, hV, hc, hg⟩ := h.data
  have ht := zero_lt_one.trans_le h.one
  have hu := ht.trans_le hT
  have hv : V.Nonempty := by
    by_contra hv
    rw [not_nonempty_iff_eq_empty.mp hv, card_empty, Nat.cast_zero, mul_zero] at hc
    exact hy.not_ge hc
  have hs : ∀ u ∈ V, ∃ i ∈ A, ∃ g, F i u g ∧ D.Large U u g := by
    intro u hu
    obtain ⟨f, hm, hl⟩ := hg u hu
    exact step u (hV.extent ⟨u, hu⟩).1 (hV.extent ⟨u, hu⟩).2 f hl hm
  obtain ⟨u, hu'⟩ := hv
  obtain ⟨i, hi, _⟩ := hs u hu'
  let _ : Nonempty ι := ⟨i⟩
  choose! p hp hw using hs
  have hi' : A.card • (D.Y / U) ≤ (V.card : ℝ) := by
    rw [nsmul_eq_mul, ← mul_div_assoc, div_le_iff₀ hu]
    calc
      _ ≤ (A.card : ℝ) * (T * V.card) := by gcongr
      _ = (V.card : ℝ) * (T * A.card) := by ring
      _ ≤ _ := by gcongr
  obtain ⟨r, hr, hr'⟩ := exists_le_card_fiber_of_nsmul_le_card_of_maps_to hp ⟨i, hi⟩ hi'
  refine ⟨r, hr, h.one.trans hT, V.filter (fun u => p u = r),
    Blocks_subset hV (filter_subset _ _), ?_, ?_⟩
  · rw [mul_comm]
    exact (div_le_iff₀ hu).mp hr'
  · intro v hv
    obtain ⟨hv, he⟩ := mem_filter.mp hv
    rw [← he]
    exact hw v hv

end Scene

end Chowla.Terminal
