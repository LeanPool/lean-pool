/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Conditioning
public import LeanPool.FPPLimitShape.AhlbergHoffman.Statements.WalkCost
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Helpers for `priceDifference_small`: replacing the weights of a finite set of edges

* `updWorld emb w τ` replaces the physical weights of the edges `emb i` by `τ i`; `setW` replaces
one weight.
* `trunc B c L` is the truncation `min (B, (c - L)₊)` read on an extended real `L` (`⊤ ↦ 0`, `⊥ ↦
B`); it is
  monotone in `L` and saves at least `Δ'` when `L` drops by `Δ'`.
* Walk costs under a decrease of the weights.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux

/-! ### Replacing the weights of a finite family of edges -/

section Upd

variable {U : PrivateField} {Λ : Type} {ι : Type} [DecidableEq ι] (emb : ι → Edge)

open Classical in
/-- The world with the physical weight of the edge `emb i` replaced by `τ i`. -/
noncomputable def updWorld (w : World U Λ) (τ : ι → ℝ≥0) : World U Λ :=
  (Function.extend emb τ w.1, w.2)

/-- The weights of `w` on the edges `emb i`. -/
def tau (w : World U Λ) : ι → ℝ≥0 := fun i => w.1 (emb i)

/-- The world `w` with the weight of the edge `emb i` replaced by `u`. -/
noncomputable def setW (w : World U Λ) (i : ι) (u : ℝ≥0) : World U Λ :=
  updWorld emb w (Function.update (tau emb w) i u)

variable {emb}

omit [DecidableEq ι] in
theorem updWorld_snd (w : World U Λ) (τ : ι → ℝ≥0) : (updWorld emb w τ).2 = w.2 := rfl

omit [DecidableEq ι] in
theorem updWorld_emb (hemb : Function.Injective emb) (w : World U Λ) (τ : ι → ℝ≥0) (i : ι) :
    (updWorld emb w τ).1 (emb i) = τ i :=
  hemb.extend_apply τ w.1 i

omit [DecidableEq ι] in
theorem updWorld_of_notMem (w : World U Λ) (τ : ι → ℝ≥0) {e : Edge} (he : e ∉ Set.range emb) :
    (updWorld emb w τ).1 e = w.1 e := by
  apply Function.extend_apply'
  rintro ⟨a, ha⟩
  exact he ⟨a, ha⟩

omit [DecidableEq ι] in
theorem tau_updWorld (hemb : Function.Injective emb) (w : World U Λ) (τ : ι → ℝ≥0) :
    tau emb (updWorld emb w τ) = τ := by
  funext i
  exact updWorld_emb hemb w τ i

omit [DecidableEq ι] in
theorem updWorld_tau (hemb : Function.Injective emb) (w : World U Λ) :
    updWorld emb w (tau emb w) = w := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases he : e ∈ Set.range emb
  · obtain ⟨i, rfl⟩ := he
    exact updWorld_emb hemb w _ i
  · exact updWorld_of_notMem w _ he

omit [DecidableEq ι] in
theorem updWorld_updWorld (hemb : Function.Injective emb) (w : World U Λ) (τ τ' : ι → ℝ≥0) :
    updWorld emb (updWorld emb w τ) τ' = updWorld emb w τ' := by
  refine Prod.ext (funext fun e => ?_) rfl
  by_cases he : e ∈ Set.range emb
  · obtain ⟨i, rfl⟩ := he
    rw [updWorld_emb hemb, updWorld_emb hemb]
  · rw [updWorld_of_notMem _ _ he, updWorld_of_notMem _ _ he, updWorld_of_notMem _ _ he]

theorem setW_updWorld (hemb : Function.Injective emb) (w : World U Λ) (τ : ι → ℝ≥0)
    (i : ι) (u : ℝ≥0) :
    setW emb (updWorld emb w τ) i u = updWorld emb w (Function.update τ i u) := by
  unfold setW
  rw [updWorld_updWorld hemb, tau_updWorld hemb]

theorem setW_snd (w : World U Λ) (i : ι) (u : ℝ≥0) : (setW emb w i u).2 = w.2 := rfl

theorem setW_emb_self (hemb : Function.Injective emb) (w : World U Λ) (i : ι) (u : ℝ≥0) :
    (setW emb w i u).1 (emb i) = u := by
  unfold setW
  rw [updWorld_emb hemb, Function.update_self]

omit [DecidableEq ι] in
theorem setW_emb_ne [DecidableEq ι] (hemb : Function.Injective emb) (w : World U Λ) {i i' : ι} (h :
  i' ≠ i)
    (u : ℝ≥0) : (setW emb w i u).1 (emb i') = w.1 (emb i') := by
  unfold setW
  rw [updWorld_emb hemb, Function.update_of_ne h]
  rfl

theorem setW_of_notMem (w : World U Λ) (i : ι) (u : ℝ≥0) {e : Edge} (he : e ∉ Set.range emb) :
    (setW emb w i u).1 e = w.1 e :=
  updWorld_of_notMem _ _ he

/-- Setting a weight and then reading all weights: the weights only decrease if `u` is at most the
old weight.
-/
theorem setW_le (hemb : Function.Injective emb) (w : World U Λ) (i : ι) {u : ℝ≥0}
    (hu : u ≤ w.1 (emb i)) (e : Edge) : (setW emb w i u).1 e ≤ w.1 e := by
  by_cases he : e ∈ Set.range emb
  · obtain ⟨i', rfl⟩ := he
    by_cases h : i' = i
    · subst h
      rw [setW_emb_self hemb]
      exact hu
    · rw [setW_emb_ne hemb w h]
  · rw [setW_of_notMem w i u he]

end Upd

/-! ### The truncated price difference -/

/-- `min (B, (c - L)₊)` for an extended real `L`; `⊤ ↦ 0`, `⊥ ↦ B`. -/
noncomputable def trunc (B c : ℝ) (L : EReal) : ℝ :=
  if L = ⊤ then 0 else if L = ⊥ then B else min B (max (c - L.toReal) 0)

theorem trunc_nonneg {B : ℝ} (hB : 0 ≤ B) (c : ℝ) (L : EReal) : 0 ≤ trunc B c L := by
  unfold trunc
  split_ifs
  · exact le_rfl
  · exact hB
  · exact le_min hB (le_max_right _ _)

theorem trunc_le {B : ℝ} (hB : 0 ≤ B) (c : ℝ) (L : EReal) : trunc B c L ≤ B := by
  unfold trunc
  split_ifs
  · exact hB
  · exact le_rfl
  · exact min_le_left _ _

/-- The truncation decreases when `L` increases. -/
theorem trunc_anti {B : ℝ} (hB : 0 ≤ B) (c : ℝ) {L L' : EReal} (h : L ≤ L') :
    trunc B c L' ≤ trunc B c L := by
  by_cases h1 : L' = ⊤
  · have : trunc B c L' = 0 := by simp [trunc, h1]
    rw [this]; exact trunc_nonneg hB c L
  by_cases h2 : L = ⊥
  · have : trunc B c L = B := by simp [trunc, h2]
    rw [this]; exact trunc_le hB c L'
  have h3 : L ≠ ⊤ := fun h3 => h1 (top_le_iff.mp (h3 ▸ h))
  have h4 : L' ≠ ⊥ := fun h4 => h2 (le_bot_iff.mp (h4 ▸ h))
  have h5 : L.toReal ≤ L'.toReal := EReal.toReal_le_toReal h h2 h1
  simp only [trunc, h1, h2, h3, h4, ite_false]
  exact min_le_min le_rfl (max_le_max (by linarith) le_rfl)

/-- A drop of at least `Δ'` of `L` raises the truncation by at least `Δ'`, when the unsaturated
formula applies.
-/
theorem trunc_saving {a Δ c L Δ' : ℝ} (hΔ : 0 < Δ) (hc0 : 0 ≤ c - L) (hc1 : c - L ≤ 2 * a)
    (hΔ' : Δ' ≤ Δ) {L' : EReal} (hL' : L' ≤ ((L - Δ' : ℝ) : EReal)) :
    trunc (2 * a + Δ) c (L : EReal) + Δ' ≤ trunc (2 * a + Δ) c L' := by
  have hB : c - L + Δ' ≤ 2 * a + Δ := by linarith
  have hL : trunc (2 * a + Δ) c (L : EReal) = c - L := by
    simp only [trunc, EReal.coe_ne_top, EReal.coe_ne_bot, ite_false, EReal.toReal_coe]
    rw [max_eq_left hc0, min_eq_right (by linarith)]
  rw [hL]
  by_cases h1 : L' = ⊥
  · have : trunc (2 * a + Δ) c L' = 2 * a + Δ := by simp [trunc, h1]
    rw [this]; exact hB
  have h2 : L' ≠ ⊤ := by
    intro h
    rw [h] at hL'
    exact (EReal.coe_ne_top _) (top_le_iff.mp hL')
  have h3 : L'.toReal ≤ L - Δ' := by
    have := EReal.toReal_le_toReal hL' h1 (EReal.coe_ne_top _)
    rwa [EReal.toReal_coe] at this
  simp only [trunc, h1, h2, ite_false]
  refine le_min hB ?_
  exact le_trans (by linarith) (le_max_left _ _)

/-- Joint measurability of the truncation. -/
theorem measurable_trunc (B : ℝ) : Measurable (fun p : ℝ × EReal => trunc B p.1 p.2) := by
  unfold trunc
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) measurable_const ?_
  exact measurable_const.min ((measurable_fst.sub measurable_snd.ereal_toReal).max measurable_const)

/-! ### Walk costs under a decrease of the weights -/

theorem walkCost_le_of_le {ω ω' : Config} (h : ∀ e, ω' e ≤ ω e) {u v : ℤ × ℤ} (γ : grid.Walk u v) :
    walkCost ω' γ ≤ walkCost ω γ := by
  unfold walkCost
  exact List.sum_le_sum fun d _ => h _

theorem list_sum_saving {α : Type*} (f f' : α → ℝ≥0) (δ : ℝ≥0) :
    ∀ (l : List α) (a₀ : α), (∀ a ∈ l, f' a ≤ f a) → a₀ ∈ l → f' a₀ + δ ≤ f a₀ →
      (l.map f').sum + δ ≤ (l.map f).sum := by
  intro l
  induction l with
  | nil => intro a₀ _ h; simp at h
  | cons x xs ih =>
    intro a₀ hle hmem hsave
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · have : (xs.map f').sum ≤ (xs.map f).sum :=
        List.sum_le_sum fun a ha => hle a (List.mem_cons_of_mem _ ha)
      calc f' a₀ + (xs.map f').sum + δ = (f' a₀ + δ) + (xs.map f').sum := by ring
        _ ≤ f a₀ + (xs.map f).sum := add_le_add hsave this
    · have := ih a₀ (fun a ha => hle a (List.mem_cons_of_mem _ ha)) hmem' hsave
      calc f' x + (xs.map f').sum + δ = f' x + ((xs.map f').sum + δ) := by ring
        _ ≤ f x + (xs.map f).sum := add_le_add (hle x (List.mem_cons_self)) this

/-- A strict decrease of the weight of an edge of the walk lowers the cost by at least that much. -/
theorem walkCost_saving {ω ω' : Config} (h : ∀ e, ω' e ≤ ω e) {u v : ℤ × ℤ} (γ : grid.Walk u v)
    {e₀ : Edge} (he : e₀.val ∈ γ.edges) (δ : ℝ≥0) (hδ : ω' e₀ + δ ≤ ω e₀) :
    walkCost ω' γ + δ ≤ walkCost ω γ := by
  unfold walkCost
  obtain ⟨d, hd, hde⟩ := List.mem_map.mp he
  have hd' : (⟨d.edge, d.edge_mem⟩ : Edge) = e₀ := Subtype.ext hde
  exact list_sum_saving (fun d : grid.Dart => ω ⟨d.edge, d.edge_mem⟩) (fun d => ω' ⟨d.edge,
    d.edge_mem⟩) δ
    γ.darts d (fun a _ => h _) hd (by simpa only [hd'] using hδ)

end AhlbergHoffman.Strict.Improvement.PriceDifferenceSmallAux
