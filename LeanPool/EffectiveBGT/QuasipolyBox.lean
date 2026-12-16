/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.QuasipolyCover

/-! A progression with a full fibre over every point of the quotient
box. The side lengths are at least one, so all quotient generators
have lifts in the preimage. -/

@[expose] public noncomputable section
namespace BGT.Root
open Finset Local Local.Paths Local.Chart

variable {G : Type} {L : Local G} {K : Local.Budget} {A P : Finset G}
    {r E : ℕ} {c : ℝ}

open Classical in
/-- A coset progression with a normal-form quotient and a cover on its full carrier. -/
def Wide (L : Local G) (P : Finset G) (r : ℕ) (c : ℝ) : Prop :=
  ∃ (Q : Type) (D : L.QuotientData Q) (B : Finset Q),
    D.quotient.Normal B r r c ∧
    (∀ x, x ∈ P ↔ x ∈ D.W ∧ D.π x ∈ B) ∧
    ∃ (u : Fin r → Q) (N : Fin r → ℝ),
      D.quotient.Box u N B ∧ (∀ i, 1 ≤ N i) ∧ D.quotient.Triangular u N c

open Classical in
theorem Wide.normal (W : Wide L P r c) : CosetNormal L P r r c := by
  obtain ⟨Q, D, B, n, m, _⟩ := W
  exact ⟨Q, D, B, n, m⟩

open Classical in
theorem Rich.box [Fintype (Window L A)] {h : L.Covered K A} (Z : Rich h E) :
    ∃ (P : Finset G) (r : ℕ), P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      Fintype.card (Window L A) ≤ 2 ^ (E * (halvings (2 * E) + 1)) * P.card ∧
      (∃ X ⊆ A, X.card ≤ 2 ^ (E * (halvings (2 * E) + 1)) ∧ (A : Set G) ⊆ L.pair X P) ∧
      r ≤ 2 * E ∧ Wide L P r (normalC (2 * E)) := by
  let R := Z.reg
  have H := Z.profile
  let a := linearRadius (2 * E) / Chart.growth (2 * E)
  have le : a ≤ 1 := (div_le_self (linearRadius_pos (2 * E)).le (growth_one _)).trans
    ((linearRadius_small _).trans (by norm_num))
  have p := (R.chart H).dyadic_of_le_pow Z.pack le_rfl
  obtain ⟨r, hr, u, m, S, T⟩ := Tower.construct_linear le_rfl p
  have budget := radius_budget hr (linearRadius_pos _) le_rfl
  let B := (R.chart H).progression u (sides (linearRadius (2 * E)) m)
  let P := (R.inner_finite H 1).toFinset.filter (fun x => R.pi H x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi H x ∈ B := by
    simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset]
  have sub : R.inner (a / 10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin H).mpr hx
    exact (mem x).mpr ⟨R.ball_window H le q, T.contains_ball budget (R.ball_size_le H le q)⟩
  have pos : 0 < a := div_pos (linearRadius_pos _) (growth_pos _)
  refine ⟨P, r, ⟨L.e, sub (R.unit H (by positivity))⟩,?_, Z.volume (scale_reached _) sub,
    Z.cover pos le (scale_quarter _) sub, hr,
    R.Class, R.quotientData H, B, T.normal budget, mem, u, _, T.main_box budget, T.side_one,
    T.triangular budget⟩
  exact fun _ hx => Z.inside (pad H ((mem _).mp hx).1.1.1 (by decide) le_rfl)

end BGT.Root
