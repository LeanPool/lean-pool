/-
Copyright (c) 2026 Vlado Vojdanovski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vlado Vojdanovski
-/

module

public import LeanPool.OrdinaryChowla.Adapted.Niltest
public import LeanPool.OrdinaryChowla.Terminal.Descent
public import LeanPool.OrdinaryChowla.Vertical.Test
import Mathlib.Tactic.Linarith

/-! # Uniform adaptation across a family of terminal windows -/

@[expose] public noncomputable section
open OAI.Erdos3 Module Real
open scoped TensorProduct NNReal
namespace Chowla.Adapted

open Direct Terminal Filter Ladder
attribute [local instance] Geometry.lie Geometry.algebra Geometry.topology
  Geometry.topologicalAdd Geometry.continuousSMul Geometry.hausdorff

variable {s d : ℕ} {G : Geometry s d} {D : Scene} {h u : ℕ} {p q T : ℝ}

/-- Geometry obtained by replacing the basis and preserving the underlying Lie algebra. -/
def rebased (G : Geometry s d) (A : Control G.model p d) : Geometry s d :=
  { L := G.L, model := A.model }

theorem vertical (A : Control G.model p d) (t : Nil G) :
    VerticalTest (G := rebased G A) (A.rebase t) ↔ VerticalTest (G := G) t := Iff.rfl

theorem native (A : Control G.model p d) {t : Nil G} {f : ℕ → ℂ}
    (ht : Native G h p u f t) :
    Native (rebased G A) h ((p + 12) ^ 12) u f (A.rebase t) := by
  obtain ⟨l, r, m, hl, hr, hu, hm, hb, hw⟩ := ht.data
  have hp := A.nonneg
  have hle : p ≤ (p + 12) ^ 12 :=
    (le_add_of_nonneg_right (show 0 ≤ (p + 3) ^ 11 by positivity)).trans (enlarged_budget hp)
  exact ⟨A.rebase_complexity ht.complexity, ht.norm, l, r, m, hl, hr, hu, hm,
    hb.trans (exp_le_exp.mpr hle), hw⟩

theorem geometry_of_many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p)) :
    G.model.GeometryComplexityLE p := by
  obtain ⟨V, _, hV, hg⟩ := h.data
  have hne : V.Nonempty := by
    by_contra hn
    rw [Finset.not_nonempty_iff_eq_empty.mp hn, Finset.card_empty, Nat.cast_zero, mul_zero] at hV
    exact hy.not_ge hV
  obtain ⟨u, hu⟩ := hne
  obtain ⟨_, ⟨t, ht⟩, _⟩ := hg u hu
  exact ht.complexity.1

theorem many (hy : 0 < D.Y) (h : D.Many T (NativeTest G D.h p))
    (hp : 0 ≤ p) (hq : (p + 12) ^ 12 ≤ q) {R : ℝ} (hR : T ≤ R) :
    ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ j,
      G'.model.filtration.layer j = Submodule.span ℚ (G'.model.basis '' {i | j ≤ w i})) ∧
      D.Many R (NativeTest G' D.h q) := by
  obtain ⟨A⟩ := exists_control G.model hp (geometry_of_many hy h)
  refine ⟨rebased G A, ⟨A.weight, A.model_layers⟩, h.transfer hR ?_⟩
  rintro u f hl ⟨t, ht⟩
  exact ⟨f, ⟨A.rebase t, (native A ht).mono hq⟩, hl.mono hR⟩

/-- The common adapted geometry costs a single fixed change in the
exponent, independently of the scene, dimensions, degree or input model. -/
theorem eventually_bad (a b B C : ℝ) (j s d k : ℕ) :
    ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d, Bad D G k →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        Bad D G' ((k + 1) * 12) := by
  filter_upwards [window, large_x.eventually (rate_comp k 12),
    log_rad_tendsto.eventually_ge_atTop 1] with D hw hq hr
  intro G h
  have hy : 0 < D.Y := by
    have hx : 0 < D.X := Nat.ceil_pos.mpr (zero_lt_one.trans hw.1.large)
    have hp : 0 < D.Q := lt_of_lt_of_le (by decide : 0 < 2) hw.1.posQ
    have hh : 0 < D.h := (pow_pos hp 20).trans_le hw.1.length
    unfold Scene.Y MarkedGraph.height MarkedGraph.position
    positivity
  have he : log (rate D.x k) + 12 = log (rate D.x k) + (↑(12 : ℕ) : ℝ) := by norm_num
  exact many hy h (log_nonneg (rate_ge_one hw.1.scale k))
    (by rw [he]; exact hq) (rate_mono hr (by omega))

theorem eventually_many (a b B C : ℝ) (j s d k : ℕ) :
    ∃ k' : ℕ, ∀ᶠ D in scenes a b B C j, ∀ G : Geometry s d,
      D.Many (rate D.x k) (NativeTest G D.h (log (rate D.x k))) →
      ∃ G' : Geometry s d, (∃ w : Fin d → ℕ, ∀ i,
        G'.model.filtration.layer i = Submodule.span ℚ (G'.model.basis '' {r | i ≤ w r})) ∧
        D.Many (rate D.x k') (NativeTest G' D.h (log (rate D.x k'))) :=
  ⟨(k + 1) * 12, eventually_bad a b B C j s d k⟩

end Chowla.Adapted
