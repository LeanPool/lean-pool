/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Paper.Local
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # From the iterated local limit to the plain correlation bound

The dyadic limit for a *fixed* length suffices once the initial point of
the harmonic interval is taken large enough.
-/

@[expose] public section
noncomputable section
open Filter Finset
open scoped Topology

namespace Chowla
open Levels Levels.Harmonic Wave Ladder

namespace Paper

private theorem real_peak {W : Waves} {h : ℕ} {b : ℝ} (hh : 0 < h) (hb : 0 ≤ b)
    (hm : ∀ᶠ x : ℕ in atTop, Ladder.mean W x h ≤ b) :
    ∀ᶠ X : ℝ in atTop, ∑ u ∈ points X (2 * X), peak W u h ≤ X * h * (2 * b) := by
  filter_upwards [tendsto_nat_ceil_atTop.eventually hm, eventually_ge_atTop 1] with X hx hX
  let x := ⌈X⌉₊
  have hx0 : 0 < x := Nat.ceil_pos.mpr (zero_lt_one.trans_le hX)
  have hi : ⌈2 * X⌉₊ ≤ 2 * x :=
    Nat.ceil_le.mpr (by push_cast; exact mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by norm_num))
  refine (sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico (le_refl x) hi)
    (fun i _ _ => peak_nonneg W i h)).trans ?_
  refine (sum_peak_nat hx0 hh hx).trans ?_
  have hu : (x : ℝ) ≤ 2 * X := by
    unfold x
    linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ X)]
  rw [show X * h * (2 * b) = 2 * X * h * b by ring]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg h)) hb

theorem dyadic_best {W : Waves} {H : ℕ} {b : ℝ} (hh : 0 < H) (hb : 0 ≤ b)
    (hm : ∀ᶠ x : ℕ in atTop, Ladder.mean W x (3 * H) ≤ b) :
    ∀ᶠ Y : ℝ in atTop, best W plain Y H 3 ≤ 768 * b := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (real_peak (by positivity) hb hm)
  filter_upwards [eventually_ge_atTop (48 * (H : ℝ)), eventually_ge_atTop (16 * M)] with Y hy hy'
  have he : Sliding.Estimate W plain Y (3 * H) (2 * b) := by
    exact ⟨fun u => peak W u (3 * H), fun u => peak_nonneg ..,
      fun u _ => peak_envelope W u (3 * H), fun X hx _ => hM X (by linarith)⟩
  refine best_le fun a ha hw => (Complex.re_le_norm _).trans ?_
  have he' := he.aligned hh (by linarith) (by positivity) hw le_rfl ha
  linarith

end Paper

theorem LocalUniformity.plain_decay (hu : LocalUniformity) {A : Source} {s : ℕ}
    (hs : 1 ≤ s) (ha : Direct.SourceBounds s A) : PlainDecay A := by
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hu.peaks hs ha (ε / 768) (by positivity))
  refine ⟨M + 1, by omega, ?_⟩
  filter_upwards [Paper.dyadic_best (H := M + 1) (by omega) (by positivity : 0 ≤ ε / 768)
    (hM _ (by omega))] with Y hY
  linarith

end Chowla
