/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BlockWalkMeasurableAuxBasic

/-!
# Helpers for `blockRule_measurable`: countable covers and cells

Source: Part V, Sections 3.2 and 4.3.

* `measurable_of_cover`: a map that agrees, on each set of a countable measurable cover, with a
measurable map, is
  measurable;
* `exists_cell`: for an integer sequence with `idx (m + 1) ≥ idx m + 1`, every integer lies in a
cell
  `idx m ≤ z < idx (m + 1)`;
* `blockPick`: the value read off a block datum (`Option AnyWalk`) at the selected ends: `f` of the
walk if it is good,
  else a default.
-/

@[expose] public section

open MeasureTheory Set

namespace AhlbergHoffman.Strict.Improvement.BlockRuleMeasurableAux

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Countable measurable covers -/

/-- A map that agrees on each set of a countable measurable cover with a measurable map is
measurable.
-/
theorem measurable_of_cover {ι β : Type*} [Countable ι] [MeasurableSpace β] {S : ι → Set Ω}
    (hS : ∀ i, MeasurableSet (S i)) (hcov : ∀ x, ∃ i, x ∈ S i) {F : Ω → β} {G : ι → Ω → β}
    (hG : ∀ i, Measurable (G i)) (hFG : ∀ i, ∀ x ∈ S i, F x = G i x) : Measurable F := by
  intro B hB
  have h : F ⁻¹' B = ⋃ i, S i ∩ (G i ⁻¹' B) := by
    ext x
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := hcov x
      refine mem_iUnion.2 ⟨i, hi, ?_⟩
      change G i x ∈ B
      rw [← hFG i x hi]
      exact hx
    · intro hx
      obtain ⟨i, hi, hGi⟩ := mem_iUnion.1 hx
      change F x ∈ B
      rw [hFG i x hi]
      exact hGi
  rw [h]
  exact MeasurableSet.iUnion fun i => (hS i).inter (hG i hB)

/-! ### Cells of a strictly increasing integer sequence -/

/-- Every integer lies in a cell of a strictly increasing integer sequence. -/
theorem exists_cell (idx : ℤ → ℤ) (h : ∀ m, idx m + 1 ≤ idx (m + 1)) (z : ℤ) :
    ∃ m, idx m ≤ z ∧ z < idx (m + 1) := by
  classical
  have hup : ∀ m : ℕ, idx 0 + m ≤ idx m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have := h m
      push_cast
      linarith
  have hdown : ∀ m : ℕ, idx (-(m : ℤ)) ≤ idx 0 - m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := h (-((m + 1 : ℕ) : ℤ))
      have e : -((m + 1 : ℕ) : ℤ) + 1 = -(m : ℤ) := by push_cast; ring
      rw [e] at h1
      push_cast at h1 ⊢
      linarith
  obtain ⟨m, hm, hmax⟩ := Int.exists_greatest_of_bdd (P := fun m => idx m ≤ z)
    ⟨((z - idx 0).toNat : ℤ), fun m hm => by
      by_contra hlt
      have h1 := hup m.toNat
      have h2 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [h2] at h1
      omega⟩
    ⟨-((idx 0 - z).toNat : ℤ), by
      have := hdown (idx 0 - z).toNat
      omega⟩
  refine ⟨m, hm, ?_⟩
  by_contra hnot
  have := hmax (m + 1) (by omega)
  omega

/-! ### The datum of a block -/

open Classical in
/-- The value read off the datum `o` of a block at the selected ends `t, u`: `f t u w` if `o = some
w` with `w` good,
else the default `d t u`. -/
noncomputable def blockPick {α : Type*} (Gd : ℤ → ℤ → AnyWalk → Prop) (d : ℤ → ℤ → α)
    (f : ℤ → ℤ → AnyWalk → α) (t u : ℤ) : Option AnyWalk → α
  | some w => if Gd t u w then f t u w else d t u
  | none => d t u

theorem blockPick_of_good {α : Type*} {Gd : ℤ → ℤ → AnyWalk → Prop} {d : ℤ → ℤ → α}
    {f : ℤ → ℤ → AnyWalk → α} {t u : ℤ} {o : Option AnyWalk} {w : AnyWalk} (ho : o = some w)
    (hg : Gd t u w) : blockPick Gd d f t u o = f t u w := by
  subst ho
  simp [blockPick, hg]

theorem blockPick_of_not {α : Type*} {Gd : ℤ → ℤ → AnyWalk → Prop} {d : ℤ → ℤ → α}
    {f : ℤ → ℤ → AnyWalk → α} {t u : ℤ} {o : Option AnyWalk}
    (h : ¬ ∃ w : AnyWalk, o = some w ∧ Gd t u w) : blockPick Gd d f t u o = d t u := by
  cases o with
  | none => rfl
  | some w =>
    have : ¬ Gd t u w := fun hg => h ⟨w, rfl, hg⟩
    simp [blockPick, this]

end AhlbergHoffman.Strict.Improvement.BlockRuleMeasurableAux
