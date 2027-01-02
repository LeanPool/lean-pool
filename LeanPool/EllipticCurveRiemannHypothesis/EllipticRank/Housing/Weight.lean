/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module

public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Panel
public import LeanPool.EllipticCurveRiemannHypothesis.EllipticRank.Housing.Sums

/-! # Weights of sets of slots -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Housing

namespace Stock

variable {d : ℕ} (S : Stock d)

open scoped Classical in
theorem weight_univ : S.weight Set.univ = ∑ᶠ x, (S.place x).payload := by
  simp [weight]

open scoped Classical in
@[simp] theorem weight_empty : S.weight ∅ = 0 := by simp [weight]

open scoped Classical in
theorem weight_sum (X : Set S.slot) : S.weight X = ∑ᶠ x : X, (S.place x).payload := by
  rw [finsum_set_coe_eq_finsum_mem (f:=fun x => (S.place x).payload)]
  exact finsum_congr fun x => (finsum_eq_indicator_apply _ _ x).symm

open scoped Classical in
theorem weight_const {X : Set S.slot} {c : ℝ} (h : ∀ x ∈ X, (S.place x).payload = c) :
    S.weight X = Nat.card X * c := by
  rw [weight_sum,←FS.const]
  exact finsum_congr fun x => h _ x.property

end Stock

namespace Fits

variable {e : Env} {S : Stock e.d} (hf : Fits e S) (v : e.Valid)
include hf v

open scoped Classical in
theorem payload_pos (x) : 0 < (S.place x).payload := (hf.cells _).payload_pos v

open scoped Classical in
theorem indicator_nonneg (X : Set S.slot) (x) :
    0 ≤ X.indicator (fun x => (S.place x).payload) x := by
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx]
    exact (hf.payload_pos v x).le
  rw [Set.indicator_of_notMem hx]

open scoped Classical in
theorem weight_nonneg (X : Set S.slot) : 0 ≤ S.weight X :=
  FS.nonneg (hf.indicator_nonneg v X)

open scoped Classical in
theorem weight_pos {X : Set S.slot} (h : X.Nonempty) : 0 < S.weight X := by
  obtain ⟨x,hx⟩ := h
  have hh := FS.single_le (hf.indicator_nonneg v X) x
  rw [Set.indicator_of_mem hx] at hh
  exact (hf.payload_pos v x).trans_le hh

open scoped Classical in
theorem full_pos : 0 < S.weight Set.univ := hf.weight_pos v ⟨hf.inhabited.some, Set.mem_univ _⟩

open scoped Classical in
theorem weight_mono : Monotone S.weight := by
  intro X Y h
  apply FS.le
  intro x
  by_cases hx : x ∈ X
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (h hx)]
  rw [Set.indicator_of_notMem hx]
  exact hf.indicator_nonneg v _ _

open scoped Classical in
theorem weight_cover {ι : Type*} [Finite ι] {X : Set S.slot} {Y : ι → Set S.slot}
    (h : ∀ x ∈ X, ∃ i, x ∈ Y i) : S.weight X ≤ ∑ᶠ i, S.weight (Y i) := by
  unfold Stock.weight
  rw [FS.comm]
  apply FS.le
  intro x
  by_cases hx : x ∈ X
  · obtain ⟨i,hi⟩ := h x hx
    have hi' := FS.single_le (fun j => hf.indicator_nonneg v (Y j) x) i
    rw [Set.indicator_of_mem hi] at hi'
    rw [Set.indicator_of_mem hx]
    exact hi'
  rw [Set.indicator_of_notMem hx]
  exact FS.nonneg fun j => hf.indicator_nonneg v _ _

end Fits
end OAI.NumberTheory.EllipticRank.Housing
