/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The trace-class quotient norm and factor-two lifts

The trace space `TraceSpace Ω hb hΩ p` is the normed quotient `W^{1,p}(Ω) ⧸ W^{1,p}_0(Ω)`. This
file proves three pure quotient-norm facts about it:

* `PLaplace.norm_traceClass`: the norm of a class is the greatest lower bound of the norms of its
  lifts;
* `PLaplace.exists_lift_le_two`: every class has a lift of norm at most twice its norm;
* `PLaplace.exists_lifts_tendsto`: if `g j → g` and `G` lifts `g`, then there are lifts `G j` of
  `g j` with `‖G j - G‖ ≤ 2 ‖g j - g‖`, hence `G j → G`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

/-- The norm of a trace class `h` is the greatest lower bound of the `W^{1,p}(Ω)` norms
(the `p`-sum norm `Npaper`) of its lifts. -/
theorem norm_traceClass {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (h : TraceSpace Ω hb hΩ p) :
    IsGLB {b : ℝ | ∃ G : SobolevSpace Ω p, Submodule.Quotient.mk G = h ∧ ‖G‖ = b} ‖h‖ := by
  have _ := hn
  have _ := hp
  refine ⟨?_, ?_⟩
  · rintro b ⟨G, rfl, rfl⟩
    exact Submodule.Quotient.norm_mk_le _ G
  · intro c hc
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨G, hG, hGlt⟩ := Submodule.Quotient.norm_mk_lt h hε
    exact (hc ⟨G, hG, rfl⟩).trans_lt hGlt

/-- Every trace class `h` has a lift `G ∈ W^{1,p}(Ω)` with `‖G‖ ≤ 2 ‖h‖`, including `h = 0`. -/
theorem exists_lift_le_two {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (h : TraceSpace Ω hb hΩ p) :
    ∃ G : SobolevSpace Ω p, Submodule.Quotient.mk G = h ∧ ‖G‖ ≤ 2 * ‖h‖ := by
  have _ := hn
  have _ := hp
  rcases eq_or_ne h 0 with rfl | hne
  · exact ⟨0, Submodule.Quotient.mk_zero _, by
      rw [norm_zero]; exact mul_nonneg zero_le_two (norm_nonneg _)⟩
  · obtain ⟨G, hG, hGlt⟩ := Submodule.Quotient.norm_mk_lt h (norm_pos_iff.2 hne)
    exact ⟨G, hG, by rw [two_mul]; exact hGlt.le⟩

/-- If `g j → g` in the trace-class norm and `G` lifts `g`, there are lifts `G j` of `g j` with
`‖G j - G‖ ≤ 2 ‖g j - g‖` and `G j → G` in `W^{1,p}(Ω)`. -/
theorem exists_lifts_tendsto {n : ℕ} (hn : 2 ≤ n) (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩ : IsLipschitzDomain (Ω : Set (Fin n → ℝ))) (p : ℝ) [Fact (1 ≤ p)] (hp : 1 < p)
    (g : TraceSpace Ω hb hΩ p) (gSeq : ℕ → TraceSpace Ω hb hΩ p)
    (hg : Tendsto gSeq atTop (𝓝 g)) (G : SobolevSpace Ω p) (hG : Submodule.Quotient.mk G = g) :
    ∃ GSeq : ℕ → SobolevSpace Ω p,
      (∀ j, Submodule.Quotient.mk (GSeq j) = gSeq j ∧ ‖GSeq j - G‖ ≤ 2 * ‖gSeq j - g‖) ∧
      Tendsto GSeq atTop (𝓝 G) := by
  choose L hL hLle using fun j => exists_lift_le_two hn Ω hb hΩ p hp (gSeq j - g)
  have hlift : ∀ j, Submodule.Quotient.mk (L j + G) = gSeq j ∧
      ‖L j + G - G‖ ≤ 2 * ‖gSeq j - g‖ := fun j => by
    refine ⟨?_, by simpa using hLle j⟩
    rw [Submodule.Quotient.mk_add, hL j, hG, sub_add_cancel]
  refine ⟨fun j => L j + G, hlift, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hg0 := (tendsto_iff_norm_sub_tendsto_zero.1 hg).const_mul 2
  rw [mul_zero] at hg0
  exact squeeze_zero (fun _ => norm_nonneg _) (fun j => (hlift j).2) hg0

end PLaplace

end
