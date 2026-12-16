/-
Copyright (c) 2026 Anish Gupta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anish Gupta
-/
-- Modified by Lean Pool contributors for integration and proof maintenance.
module

public import LeanPool.EffectiveBGT.StepLink
public import LeanPool.EffectiveBGT.StepWide
public import LeanPool.EffectiveBGT.StepScale

/-! Extract a second tower small enough to lie inside the low-class
part of the local model. We retain all full fibres and use the
actual rank for the normality constant. -/

@[expose] public noncomputable section
namespace BGT.Root
open Layers Finset Local Local.Paths Local.Chart

variable {G : Type} {L : Local G} {K : Local.Budget} {A X : Finset G}
    {E u k : ℕ} [Fintype (Window L A)] {h : L.Covered K A}

open Classical in
theorem Rich.stepBox (Z : Rich h E) (cube : (X : Set G) ⊆ L.power A 3)
    (cov : L.pair A A ⊆ L.pair X A) (card : X.card ≤ k) (lim : k ≤ 2 ^ u) :
    ∃ (P : Finset G) (r s : ℕ), P.Nonempty ∧ (P : Set G) ⊆ L.power A 4 ∧
      Fintype.card (Window L A) ≤ 2 ^ (expense E u) * P.card ∧
      (∃ Y ⊆ A, Y.card ≤ 2 ^ (expense E u) ∧ (A : Set G) ⊆ L.pair Y P) ∧
      r ≤ 2 * E ∧ s ≤ r ∧ 2 ^ s ≤ 4 * k ^ 7 ∧ StepWide L P r s (normalC r) := by
  obtain ⟨H, gr, F, n, ns, cls⟩ := Z.logarithmic cube cov card lim
  let R := Z.reg
  have C := Z.profile
  let a := side E u / Chart.growth (2 * E)
  have pd := side_pos E u
  have small : side E u ≤ linearRadius (2 * E) := side_linear le_rfl
  have le : a ≤ 1 := (div_le_self pd.le (growth_one _)).trans
    (small.trans ((linearRadius_small _).trans (by norm_num)))
  have p := (R.chart C).dyadic_of_le_pow Z.pack le_rfl
  obtain ⟨r, hr, w, m, S, T⟩ := Tower.construct_at small le_rfl p
  have b := radius_budget le_rfl pd (side_linear hr)
  have b' := radius_budget hr pd small
  have nil := F.trees cls (side_fit E u) (side_trees hr) T b
  let B := (R.chart C).progression w (sides (side E u) m)
  let P := (R.inner_finite C 1).toFinset.filter (fun x => R.pi C x ∈ B)
  have mem (x : G) : x ∈ P ↔ x ∈ R.inner 1 ∧ R.pi C x ∈ B := by
    simp only [P, Finset.mem_filter, Set.Finite.mem_toFinset]
  have sub : R.inner (a / 10) ⊆ P := by
    intro x hx
    have q := (R.mem_ballFin C).mpr hx
    exact (mem x).mpr ⟨R.ball_window C le q, T.contains_ball b' (R.ball_size_le C le q)⟩
  have pos : 0 < a := div_pos pd (growth_pos _)
  have quarter : (1 / 1000 : ℝ) / 2 ^ totalCuts E u ≤ a / 4 := side_quarter E u
  refine ⟨P, r, min n r, ⟨L.e, sub (R.unit C (by positivity))⟩,?_,
    Z.volume (quarter.trans (by linarith : a / 4 ≤ a)) sub,
    Z.cover_at pos le quarter sub, hr, min_le_right _ _,
    (Nat.pow_le_pow_right (by decide) (min_le_left _ _)).trans ns,
    R.Class, R.quotientData C, B,?_, mem, w, _, T.main_box b, T.side_one, nil⟩
  · exact fun _ hx => Z.inside (pad C ((mem _).mp hx).1.1.1 (by decide) le_rfl)
  refine ⟨normalC_one r, w, sides (side E u) m, T.side_pos, T.main_box b, nil,
    T.triangular b, T.proper_box b,?_,?_⟩
  · exact (Nat.cast_le.mpr (T.volume_lower b)).trans
      (le_mul_of_one_le_left (Nat.cast_nonneg _) (normalC_one r))
  unfold normalC
  exact_mod_cast T.volume_upper b

end BGT.Root
