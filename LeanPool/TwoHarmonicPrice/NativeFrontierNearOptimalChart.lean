/-
Copyright (c) 2026 Mark Gladden and AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mark Gladden and AbPh contributors
-/

module

public import LeanPool.TwoHarmonicPrice.NativeFrontierPositiveMix

/-! Uniformly positive near-optimal chart with the identity as its ideal moment map. -/
@[expose] public section

noncomputable section

open Set Filter Metric
open scoped NNReal Topology

namespace C201.AppendixB.Selector.Chart

private theorem correction_bound :
    ∃ B : ℝ,
      ∀ u : Fin 3 → ℝ,
        (∀ i, 0 ≤ u i) → ∑ i, u i = 1 → energy frontierCorrectingGenerator u ≤ B := by
  obtain ⟨j, _, hj⟩ :=
    Finset.exists_max_image Finset.univ
      (fun i => (frontierVector (frontierCorrectingGenerator i)).2.2) Finset.univ_nonempty
  let B := (frontierVector (frontierCorrectingGenerator j)).2.2
  refine ⟨B, fun u hu h => ?_⟩
  calc
    _ ≤ ∑ i, u i * B :=
      Finset.sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (hj i hi) (hu i))
    _ = B := by rw [← Finset.sum_mul, h, one_mul]

private theorem reserve (H B : ℝ) {E : ℝ} (hE : 0 < E) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ (1 - a) * (H + E / 2) + a * B < H + E := by
  have hc : Continuous (fun a : ℝ => (1 - a) * (H + E / 2) + a * B) := by fun_prop
  have ev : ∀ᶠ a in 𝓝 (0 : ℝ), (1 - a) * (H + E / 2) + a * B < H + E :=
    hc.continuousAt.eventually (gt_mem_nhds (by linarith))
  have h₁ : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a := self_mem_nhdsWithin
  have h₂ : ∀ᶠ a in 𝓝 (0 : ℝ), a < 1 := gt_mem_nhds zero_lt_one
  exact (h₁.and ((h₂.and ev).filter_mono nhdsWithin_le_nhds)).exists

theorem near_optimal_chart {r E : ℝ} (hr : 0 < r) (hr4 : r < 4) (hE : 0 < E) :
    ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (g : I → FrontierGenerator) (w :
      Plane → I → ℝ≥0) (c R : ℝ),
      0 < c ∧
        0 < R ∧
          Continuous w ∧
            (∀ p, ∑ i, (w p i : ℝ) = 1) ∧
              (∀ p i, c ≤ (w p i : ℝ)) ∧
                (∀ p ∈ closedBall ((1 : ℝ), r) R, value g (fun i => w p i) = p) ∧
                  (∀ p, energy g (fun i => w p i) < (lowerFrontier r).toReal + E) := by
  obtain ⟨B, hB⟩ := correction_bound
  obtain ⟨a, ha, ha1, hcost⟩ := reserve (lowerFrontier r).toReal B hE
  obtain ⟨T, u, hT, hu, hmin, hs, hv⟩ := positive_chart hr hr4
  obtain ⟨R, hR, hres⟩ := residual_radius ha ((1 : ℝ), r) hT
  obtain ⟨I, fi, g, w, hpos, hw, hm, he⟩ := positive_base hr hr4 hR (half_pos hE)
  let : Fintype I := fi
  let f := residual a (value g w)
  let v := fun p => mix a w (u (f p))
  let l := mix a w (fun i => frontierCorrectingWeight r i / 2)
  have lp (i : I ⊕ Fin 3) : 0 < l i := by
    cases i with
    | inl i => exact mul_pos (sub_pos.mpr ha1) (hpos i)
    | inr i => exact mul_pos ha (half_pos (frontierCorrectingWeight_pos hr hr4 i))
  have hvlo (p : Plane) (i : I ⊕ Fin 3) : l i ≤ v p i := by
    cases i with
    | inl i => exact le_rfl
    | inr i => exact mul_le_mul_of_nonneg_left (hmin _ i) ha.le
  let W : Plane → I ⊕ Fin 3 → ℝ≥0 := fun p i => ⟨v p i, (lp i).le.trans (hvlo p i)⟩
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ l Finset.univ_nonempty
  refine
    ⟨I ⊕ Fin 3, inferInstance, inferInstance, Sum.elim g frontierCorrectingGenerator, W, l j,
      R, lp j, hR, ?_, ?_, fun p i => (hj i (Finset.mem_univ i)).trans (hvlo p i), ?_, ?_⟩
  · refine continuous_pi fun i => Continuous.subtype_mk ?_ _
    change Continuous (fun p => v p i)
    have hf : Continuous f := (residual_cont a).comp (continuous_const.prodMk continuous_id)
    cases i with
    | inl i => exact continuous_const
    | inr i => exact continuous_const.mul ((continuous_apply i).comp (hu.comp hf))
  · intro p
    change ∑ i, mix a w (u (f p)) i = 1
    simp [Fintype.sum_sum_type, mix, ← Finset.mul_sum, hw, hs]
  · intro p hp
    have hz := hv (f p) (hres _ hm p hp)
    have z₁ := congrArg Prod.fst hz
    have z₂ := congrArg Prod.snd hz
    change value (Sum.elim g frontierCorrectingGenerator) (mix a w (u (f p))) = p
    unfold value
    rw [mix_read a w _ g (fun t => (frontierVector t).1),
      mix_read a w _ g (fun t => (frontierVector t).2.1)]
    dsimp only at z₁ z₂
    rw [z₁, z₂]
    apply Prod.ext <;> simp only [f, residual, value] <;> field_simp <;> ring
  · intro p
    have hc :=
      hB (u (f p))
        (fun i => (half_pos (frontierCorrectingWeight_pos hr hr4 i)).le.trans (hmin _ _))
        (hs _)
    change energy (Sum.elim g frontierCorrectingGenerator) (mix a w (u (f p))) < _
    unfold energy
    rw [mix_read a w _ g (fun t => (frontierVector t).2.2)]
    exact
      lt_trans
        (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left he (sub_pos.mpr ha1))
          (mul_le_mul_of_nonneg_left hc ha.le))
        hcost

end C201.AppendixB.Selector.Chart
