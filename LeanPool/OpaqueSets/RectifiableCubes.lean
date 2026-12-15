/-
Copyright (c) 2026 The-Anh Vu-Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The-Anh Vu-Le
-/

/-
Modified from vltanh/lean4-opaque-sets for Lean Pool.
-/

module

public import LeanPool.OpaqueSets.RectifiableGraphs
public import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-! Countable open cube coverings with the sharp Lebesgue base cost, and
arbitrarily cheap open ball coverings for Hausdorff-null exceptional sets. -/

@[expose] public section

namespace OpaqueSets

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology BigOperators

private theorem enlarge_for_power (a : ℝ) (k : ℕ) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ b > a, ENNReal.ofReal (b ^ k) ≤ ENNReal.ofReal (a ^ k) + δ := by
  have hc : Continuous fun x : ℝ => ENNReal.ofReal (x ^ k) :=
    ENNReal.continuous_ofReal.comp (continuous_id.pow k)
  have ht : Tendsto (fun x : ℝ => ENNReal.ofReal (x ^ k)) (𝓝[>] a) (𝓝 (ENNReal.ofReal (a ^ k))) :=
    hc.continuousAt.continuousWithinAt
  have hgt : ∀ᶠ x in 𝓝[>] a, a < x := self_mem_nhdsWithin
  obtain ⟨b, hb, hm⟩ := (hgt.and
    (ht.eventually_lt_const (ENNReal.lt_add_right ENNReal.ofReal_ne_top hδ))).exists
  exact ⟨b, hb, hm.le⟩

/-- Cubes are open balls in coordinate sup norm. Every point is covered,
the centers belong to the set, and the sum of the true cube volumes exceeds
outer Lebesgue measure by at most the prescribed allowance. -/
theorem open_cube_cover {k : ℕ} (S : Set (Fin k → ℝ)) {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ (T : Set (Fin k → ℝ)) (r : T → ℝ), T.Countable ∧ T ⊆ S ∧ (∀ t, 0 < r t) ∧
      (S ⊆ ⋃ t : T, ball (t : Fin k → ℝ) (r t)) ∧
      (∑' t, ENNReal.ofReal ((2 * r t) ^ k)) ≤ volume S + ε := by
  classical
  have hhalf : ε / 2 ≠ 0 := (ENNReal.half_pos he).ne'
  obtain ⟨T, r, hT, hsub, hr, hcover, hcost⟩ :=
    Besicovitch.exists_closedBall_covering_tsum_measure_le volume hhalf (fun _ => Ioi 0) S
      (fun _ _ a ha => ⟨a / 2, by exact half_pos ha, by exact half_pos ha, half_lt_self ha⟩)
  let : Countable T := hT.to_subtype
  obtain ⟨δ, hδ, hbudget⟩ := ENNReal.exists_pos_sum_of_countable' hhalf T
  choose b hb hpow using fun t : T =>
    enlarge_for_power (2 * r t) k (hδ t).ne'
  have hrpos (t : T) : 0 < r t := hr t t.property
  refine ⟨T, fun t => b t / 2, hT, hsub, fun t => ?_, ?_, ?_⟩
  · exact half_pos ((mul_pos zero_lt_two (hrpos t)).trans (hb t))
  · intro x hx
    obtain ⟨t, ht, hx'⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_ball.mpr
      (lt_of_le_of_lt (mem_closedBall.mp hx') (by linarith [hb ⟨t, ht⟩]))⟩
  · have hv (t : T) :
        volume (closedBall (t : Fin k → ℝ) (r t)) = ENNReal.ofReal ((2 * r t) ^ k) := by
      simpa only [Fintype.card_fin] using Real.volume_pi_closedBall (t : Fin k → ℝ)
        (hr t t.property).le
    calc
      _ = ∑' t, ENNReal.ofReal ((b t) ^ k) := tsum_congr fun t => by
        rw [show 2 * (b t / 2) = b t by ring]
      _ ≤ ∑' t : T, (ENNReal.ofReal ((2 * r t) ^ k) + δ t) := tsum_le_tsum hpow
      _ = (∑' t : T, volume (closedBall (t : Fin k → ℝ) (r t))) + ∑' t, δ t := by
        simp only [tsum_add, hv]
      _ ≤ (volume S + ε / 2) + ε / 2 := add_le_add hcost hbudget.le
      _ = _ := by rw [add_assoc, ENNReal.add_halves]

/-- Every point of a Hausdorff-null set is covered by open ambient balls whose
summed radius powers are as small as prescribed, including isolated points. -/
theorem null_open_ball_cover {m n : ℕ} (S : Set (Space n)) (hS : hmeasure (m + 1) S = 0)
    {ε : ℝ≥0∞} (he : ε ≠ 0) :
    ∃ (c : ℕ → Space n) (r : ℕ → ℝ), (∀ i, 0 < r i) ∧ (S ⊆ ⋃ i, ball (c i) (r i)) ∧
      (∑' i, ENNReal.ofReal ((r i) ^ (m + 1))) ≤ ε := by
  classical
  have hH : Measure.hausdorffMeasure ((m + 1 : ℕ) : ℝ) S = 0 := by
    simpa only [hmeasure, Measure.euclideanHausdorffMeasure_def, smul_apply,
      Measure.nnreal_smul_coe_apply, mul_eq_zero, ENNReal.coe_eq_zero,
      Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero, false_or] using hS
  have hhalf : 0 < ε / 2 := ENNReal.half_pos he
  rw [Measure.hausdorffMeasure_apply] at hH
  have hsmall := (le_iSup₂ (1 : ℝ≥0∞) zero_lt_one).trans_lt (hH.trans_lt hhalf)
  obtain ⟨U, hcover, hdiam, hterms⟩ := by simpa only [iInf_lt_iff] using hsmall
  let a i := ediam (U i)
  have hsum : ∑' i, (a i) ^ (m + 1) < ε / 2 := by
    apply lt_of_le_of_lt _ hterms
    apply tsum_le_tsum
    intro i
    change a i ^ (m + 1) ≤ ⨆ (_ : (U i).Nonempty), a i ^ ((m + 1 : ℕ) : ℝ)
    by_cases hn : (U i).Nonempty
    · simp only [iSup_pos hn, ENNReal.rpow_natCast, le_refl]
    · simp [a, Set.not_nonempty_iff_eq_empty.mp hn]
  have hfin i : a i ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top (hdiam i)
  obtain ⟨δ, hδ, hb⟩ := ENNReal.exists_pos_sum_of_countable' hhalf.ne' ℕ
  choose r hr hpow using fun i => enlarge_for_power (a i).toReal
    (m + 1) (hδ i).ne'
  let c i : Space n := if h : (U i).Nonempty then h.choose else 0
  refine ⟨c, r, fun i => ENNReal.toReal_nonneg.trans_lt (hr i),?_,?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover hx)
    have hn : (U i).Nonempty := ⟨x, hi⟩
    have hc : c i ∈ U i := by simpa [c, hn] using hn.choose_spec
    exact mem_iUnion.mpr ⟨i, mem_ball.mpr ((dist_le_diam_of_mem' (hfin i) hi hc).trans_lt (hr i))⟩
  · have hterm i : ENNReal.ofReal ((r i) ^ (m + 1)) ≤ (a i) ^ (m + 1) + δ i := by
      simpa only [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
        (hfin i)] using hpow i
    calc
      _ ≤ ∑' i, ((a i) ^ (m + 1) + δ i) := tsum_le_tsum hterm
      _ = (∑' i, (a i) ^ (m + 1)) + ∑' i, δ i := tsum_add
      _ ≤ ε / 2 + ε / 2 := add_le_add hsum.le hb.le
      _ = _ := ENNReal.add_halves _

end OpaqueSets
