/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/
-- Modified by Lean Pool for the Lean 4.37.0 and Mathlib port.

module
public import LeanPool.BirchSwinnertonDyer.BSD.RADCOM.C02.Stamp.Card
public import LeanPool.ExtendedRiemannHypothesis.Price.View.Basic

/-!
# Matrix estimates at the center
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open OAI.NumberTheory.ExtendedRiemannHypothesis (View)
open Filter
open OAI.NumberTheory.HeckeWeil.T
open OAI.NumberTheory.BSD.RADCOM.Layout

namespace OAI.NumberTheory.HeckeWeil.T.Gen

variable {K R : Type} {g : Gen K R}

open scoped Classical in
lemma Centered.view_eq (p : g.Centered) : g.view = View.atom 0 g.X := by
  have h (x y : g.X) {t : Plane} (ht : t ≠ 0) : g.view.rel t x y := by
    by_contra hn
    have := p (show t ∈ g.supp from ⟨x,y,hn⟩)
    simp [ht] at this
  apply View.ext
  intro t x y
  change _ ↔ (t = 0 → x = y)
  by_cases ht : t = 0
  · subst t
    refine ⟨fun h0 _ => g.sep fun u => ?_, fun he => ?_⟩
    · by_cases hu : u = 0
      · subst u; exact h0
      · exact h _ _ hu
    · rw [he rfl]
  · exact iff_of_true (h _ _ ht) (fun he => (ht he).elim)

variable [Field K] [Finite R] {C : Tariff K} {b : ℝ}

open scoped Classical in
lemma wire_apply [DecidableEq R] (p : Plane) (r s : R) :
    (wire K R p).mat r s = if r = s then 1 else 0 := by
  by_cases h : r = s <;> simp [wire, h]

open scoped Classical in
/-- From the wire to g. Matrix entries of g are bounded. -/
lemma Pushes.cost_of_wire (p : Pushes C (wire K R 0) g b) (r : R) (x : g.X) :
    C.scalar (g.mat r x) ≤ ↑(b - g.s x : ℝ) := by
  obtain ⟨M,hM⟩ := p.exists_matrix
  have act := hM.acts r x
  change (∑ᶠ s : R, M x s * (wire K R 0).mat r s) = _ at act
  let := Fintype.ofFinite R
  simp only [wire_apply, finsum_eq_sum_of_fintype, mul_ite, mul_one, mul_zero] at act
  have pick := Finset.sum_eq_single (s := Finset.univ) (f := fun s => if r = s then M x s else 0) r
    (fun _ _ h => ite_eq_right h.symm) (fun h => (h (Finset.mem_univ r)).elim)
  rw [← act, pick, ite_eq_left rfl]
  simpa only [wire, add_zero] using hM.cost x r

open scoped Classical in
/-- From g to the wire. Extraction with bounded entries. -/
lemma Pushes.extract [DecidableEq R] (p : Pushes C g (wire K R 0) b) :
    ∃ M : Matrix R g.X K,
      (∀ r x, C.scalar (M r x) ≤ ↑(b + g.s x : ℝ)) ∧
      (∀ r s, ∑ᶠ x, M r x * g.mat s x = if s = r then 1 else 0) := by
  obtain ⟨M,hM⟩ := p.exists_matrix
  refine ⟨M, fun r x => ?_, fun r s => (hM.acts s r).trans (wire_apply ..)⟩
  simpa only [wire, sub_zero] using hM.cost r x

end OAI.NumberTheory.HeckeWeil.T.Gen
