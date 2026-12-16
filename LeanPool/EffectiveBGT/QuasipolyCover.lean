/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyPacking

/-! Cover the original set by translates of the progression with
centers in the original set. Pack translates of a smaller ball in
the original window and use local cancellation at a collision. -/

@[expose] public noncomputable section
namespace BGT.Root
open Finset Local Local.Paths Local.Chart

variable {G : Type} {L : Local G} {K : Local.Budget} {A B P : Finset G}
    {E M : ℕ} {a : ℝ}

theorem left_cover [Fintype (Window L A)] (h : L.Covered K A) (ne : B.Nonempty)
    (loc : (B : Set G) ⊆ L.power A 4) (sz : Fintype.card (Window L A) ≤ M * B.card)
    (diff : ∀ b ∈ B, ∀ c ∈ B, L.total c (L.inv b) ∈ P) :
    ∃ X ⊆ A, X.card ≤ M ∧ (A : Set G) ⊆ L.pair X P := by
  classical
  have move (x) (hx : x ∈ A) (b : ↥B) : L.total x b.val ∈ L.power A 72 :=
    pad h (joined h (Local.letter hx h) (loc b.property) (by decide)
      (total_mul h (Local.letter hx h) (loc b.property) (by decide))) (by decide) (by decide)
  let f (x : G) (b : ↥B) : Window L A := if hx : x ∈ A then ⟨_, move _ hx b⟩ else origin h
  have eq (x) (hx : x ∈ A) (b : ↥B) : L.mul x b.val (f x b).val := by
    simp only [f, dite_eq_left hx]
    exact total_mul h (Local.letter hx h) (loc b.property) (by decide)
  have inj (x) (hx : x ∈ A) : Function.Injective (f x) := by
    intro b c e
    have m := eq x hx b
    rw [e] at m
    have t := pad h (Local.letter hx h) (by decide : 1 ≤ 12) (by decide)
    exact Subtype.ext (L.unique (cancel_shift h t (f x c).property m)
      (cancel_shift h t (f x c).property (eq x hx c)))
  have yn : (univ : Finset ↥B).Nonempty :=
    ⟨⟨ne.choose, ne.choose_spec⟩, mem_univ _⟩
  obtain ⟨X, sub, size, hit⟩ := packed_fibres A yn f inj
    (by rw [card_univ, Fintype.card_coe]; exact sz)
  refine ⟨X, sub, size,?_⟩
  intro x hx
  obtain ⟨y, hy, b, _, c, _, e⟩ := hit x hx
  have m := eq x hx b
  rw [e] at m
  have u := divide_right h (loc b.property) (f y c).property (by decide) (by decide) m
  have v := total_mul h (loc c.property) (inverse_power h (loc b.property) (by decide)) (by decide)
  have loc' := joined h (loc c.property) (inverse_power h (loc b.property) (by decide))
    (by decide) v
  have r := total_mul h (Local.letter (sub hy) h) loc' (by decide)
  exact ⟨y, hy, _, diff _ b.property _ c.property, (L.assoc (eq y (sub hy) c) v u r).symm ▸ r⟩

theorem scale_quarter (d : ℕ) :
    (1 / 1000 : ℝ) / 2 ^ (halvings d) ≤ (linearRadius d / Chart.growth d) / 4 := by
  rw [linearRadius, div_div, div_div, div_div]
  apply one_div_le_one_div_of_le (by have := growth_pos d; positivity)
  have e := mul_le_mul_of_nonneg_left (growth_le_pow d)
    (by positivity : 0 ≤ (2 : ℝ) ^ (128 * (d + 1)))
  rw [← pow_add] at e
  have le := e.trans (two_pow_mono (show 128 * (d + 1) + 34 * d ≤ halvings d by
    unfold halvings; omega))
  linarith only [le, show 0 ≤ (2 : ℝ) ^ (halvings d) by positivity]

theorem Rich.cover_at {j : ℕ} [Fintype (Window L A)] {h : L.Covered K A} (Z : Rich h E)
    (pos : 0 < a) (le : a ≤ 1) (scale : (1 / 1000 : ℝ) / 2 ^ j ≤ a / 4)
    (sub : Z.reg.inner (a / 10) ⊆ P) :
    ∃ X ⊆ A, X.card ≤ 2 ^ (E * (j + 1)) ∧ (A : Set G) ⊆ L.pair X P := by
  let R := Z.reg
  have H := Z.profile
  let B := R.ballFin H (a / 4)
  have ne : B.Nonempty := ⟨L.e, (R.mem_ballFin H).mpr (R.unit H (by positivity))⟩
  have b (x) (hx : x ∈ B) := (R.mem_ballFin H).mp hx
  refine left_cover h ne (fun x hx => Z.inside (pad H (b x hx).1.1 (by decide) le_rfl))
    (Z.volume scale (fun _ hx => (R.mem_ballFin H).mpr hx)) ?_
  intro x hx y hy
  have inv := R.inverse H (b x hx)
  exact sub (R.combine H (b y hy) inv (total_mul H (b y hy).1.1 inv.1.1 (by decide))
    (by nlinarith) (by linarith))

theorem Rich.cover [Fintype (Window L A)] {h : L.Covered K A} (Z : Rich h E)
    (pos : 0 < a) (le : a ≤ 1) (scale : (1 / 1000 : ℝ) / 2 ^ (halvings (2 * E)) ≤ a / 4)
    (sub : Z.reg.inner (a / 10) ⊆ P) :
    ∃ X ⊆ A, X.card ≤ 2 ^ (E * (halvings (2 * E) + 1)) ∧ (A : Set G) ⊆ L.pair X P :=
  Z.cover_at pos le scale sub

end BGT.Root
