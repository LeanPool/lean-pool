/-
Copyright (c) 2026 AbPh contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AbPh contributors
-/
module
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! # Hypograph Hausdorff Volume -/

@[expose] public section
noncomputable section
open Filter Set Metric MeasureTheory
open scoped Topology

namespace C181Broader

/-- For the native finite-dimensional hypograph coordinates, Hausdorff
convergence of the closed convex sets traps each interior point eventually. -/
theorem native_hypograph_limit_interior_eventually {d : ℕ} {K : Set ((Fin d → ℝ) × ℝ)} {Kseq : ℕ
  → Set ((Fin d → ℝ) × ℝ)}
    (kK : IsCompact K) (kseq : ∀ n, IsCompact (Kseq n)) (nseq : ∀ n, (Kseq n).Nonempty)
    (cseq : ∀ n, Convex ℝ (Kseq n))
    (lim : Tendsto (fun n => hausdorffDist K (Kseq n)) atTop (𝓝 (0 : ℝ)))
    {x : ((Fin d → ℝ) × ℝ)} (hx : x ∈ interior K) : ∀ᶠ n in atTop, x ∈ Kseq n := by
  obtain ⟨r, r0, ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  have K0 : K.Nonempty := ⟨x, interior_subset hx⟩
  filter_upwards [(tendsto_order.1 lim).2 (r / 4) (by positivity)] with n close
  by_contra no
  obtain ⟨f, a, fa, ax⟩ := geometric_hahn_banach_closed_point (cseq n) (kseq n).isClosed no
  have fne : f ≠ 0 := by
    intro z
    obtain ⟨y, hy⟩ := nseq n
    have h := (fa y hy).trans ax
    rw [z, zero_apply, zero_apply] at h
    exact lt_irrefl (0 : ℝ) h
  have fp : 0<‖f‖ := norm_pos_iff.mpr fne
  obtain ⟨v, vn, vf⟩ := f.exists_lt_apply_of_lt_opNorm (half_lt_self fp)
  obtain ⟨v, vn, vf⟩ : ∃ y : ((Fin d → ℝ) × ℝ), ‖y‖ < 1 ∧ ‖f‖/2 < f y := by
    rw [Real.norm_eq_abs] at vf
    by_cases h : 0 ≤ f v
    · exact ⟨v, vn, (abs_of_nonneg h) ▸ vf⟩
    · exact ⟨-v, by simpa only [norm_neg] using vn, by
        rw [map_neg, ← abs_of_neg (lt_of_not_ge h)]
        exact vf⟩
  let y := x + r • v
  have hyK : y ∈ K := ball (by
    rw [mem_ball, dist_eq_norm, show y-x=r • v by dsimp only [y]; abel,
      norm_smul, Real.norm_of_nonneg r0.le]
    simpa only [mul_one] using mul_lt_mul_of_pos_left vn r0)
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded K0 (nseq n) kK.isBounded (kseq
    n).isBounded
  obtain ⟨z, hz, dz⟩ := exists_dist_lt_of_hausdorffDist_lt hyK close fin
  have jump : f x + r * (‖f‖/2) < f y := by
    change _ < f (x + r • v)
    rw [map_add, map_smul, smul_eq_mul]
    exact add_lt_add_of_le_of_lt le_rfl (mul_lt_mul_of_pos_left vf r0)
  have near : f y-f z < ‖f‖*(r / 4) := calc
    _ ≤ dist (f y) (f z) := by simpa only [Real.dist_eq] using le_abs_self (f y-f z)
    _ ≤ ‖f‖*dist y z := f.dist_le_opNorm y z
    _ < _ := mul_lt_mul_of_pos_left dz fp
  have zSmall : f z < f x := (fa z hz).trans ax
  nlinarith only [jump, near, zSmall, show 0 ≤ r*‖f‖ from mul_nonneg r0.le fp.le]

/-- Volume is preserved at a Hausdorff limit of the bounded native convex
hypographs. No strict positivity, interior at the boundary, or equality
case of Brunn–Minkowski is needed for this step. -/
theorem native_hypograph_hausdorff_volume {d : ℕ} {K B : Set ((Fin d → ℝ) × ℝ)} {Kseq : ℕ → Set
  ((Fin d → ℝ) × ℝ)}
    (kK : IsCompact K) (nK : K.Nonempty) (cK : Convex ℝ K)
    (kseq : ∀ n, IsCompact (Kseq n)) (nseq : ∀ n, (Kseq n).Nonempty)
    (cseq : ∀ n, Convex ℝ (Kseq n))
    (kB : IsCompact B) (sub : ∀ n, Kseq n ⊆ B)
    (lim : Tendsto (fun n => hausdorffDist K (Kseq n)) atTop (𝓝 (0 : ℝ))) :
    Tendsto (fun n => (volume (Kseq n)).toReal) atTop (𝓝 (volume K).toReal) := by
  have outside {x : ((Fin d → ℝ) × ℝ)} (hx : x ∉ K) : ∀ᶠ n in atTop, x ∉ Kseq n := by
    obtain ⟨r, r0, ball⟩ := Metric.isOpen_iff.mp kK.isClosed.isOpen_compl x hx
    filter_upwards [(tendsto_order.1 lim).2 r r0] with n close
    intro hn
    have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded nK (nseq n) kK.isBounded (kseq
      n).isBounded
    obtain ⟨y, hy, dist⟩ := exists_dist_lt_of_hausdorffDist_lt' hn close fin
    exact ball (by simpa only [mem_ball, dist_comm] using dist) hy
  let _ : (volume : Measure ((Fin d → ℝ) × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have off : ∀ᵐ x ∂(volume : Measure ((Fin d → ℝ) × ℝ)), x ∉ frontier K := by
    rw [ae_iff]
    simpa only [not_not, Set.ofPred_mem_eq] using cK.addHaar_frontier (volume : Measure ((Fin d →
      ℝ) × ℝ))
  let funs (n : ℕ) : ((Fin d → ℝ) × ℝ) → ℝ := (Kseq n).indicator 1
  let target : ((Fin d → ℝ) × ℝ) → ℝ := K.indicator 1
  let dom : ((Fin d → ℝ) × ℝ) → ℝ := B.indicator 1
  have domI : Integrable dom volume :=
    (integrable_indicator_iff kB.isClosed.measurableSet).2 (integrableOn_const kB.measure_ne_top)
  have meas (n : ℕ) : AEStronglyMeasurable (funs n) volume :=
    (measurable_const.indicator (kseq n).isClosed.measurableSet).aestronglyMeasurable
  have bounded (n : ℕ) : ∀ᵐ x ∂(volume : Measure ((Fin d → ℝ) × ℝ)), ‖funs n x‖ ≤ dom x := by
    refine Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ Kseq n
    · simp [funs, dom, indicator_of_mem hx, indicator_of_mem (sub n hx)]
    · by_cases hb : x ∈ B <;> simp [funs, dom, indicator_of_notMem hx, hb]
  have pt : ∀ᵐ x ∂(volume : Measure ((Fin d → ℝ) × ℝ)), Tendsto (fun n => funs n x) atTop (𝓝
    (target x)) := by
    filter_upwards [off] with x hx
    by_cases h : x ∈ K
    · have hi : x ∈ interior K := by
        by_contra hh
        exact hx (by rw [frontier, kK.isClosed.closure_eq]; exact ⟨h, hh⟩)
      have ev := native_hypograph_limit_interior_eventually kK kseq nseq cseq lim hi
      have ht : target x = 1 := indicator_of_mem h _
      rw [ht]
      apply (tendsto_const_nhds (x := (1 : ℝ))).congr'
      filter_upwards [ev] with n hn
      simp only [funs, indicator_of_mem hn, Pi.one_apply]
    · have ht : target x = 0 := indicator_of_notMem h _
      rw [ht]
      apply (tendsto_const_nhds (x := (0 : ℝ))).congr'
      filter_upwards [outside h] with n hn
      simp only [funs, indicator_of_notMem hn]
  have dct := tendsto_integral_of_dominated_convergence dom meas domI bounded pt
  have E : (fun n => ∫ x, funs n x ∂volume) = (fun n => (volume (Kseq n)).toReal) :=
    funext fun n => integral_indicator_one (kseq n).isClosed.measurableSet
  have F : (∫ x, target x ∂volume) = (volume K).toReal :=
    integral_indicator_one kK.isClosed.measurableSet
  rwa [E, F] at dct

end C181Broader
