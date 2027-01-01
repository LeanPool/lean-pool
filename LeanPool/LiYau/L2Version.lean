/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Jointly measurable versions of continuous real L² paths -/

@[expose] public section

open MeasureTheory TopologicalSpace Filter Topology
namespace LiYau

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

private theorem fast_L2_limit {u : ℕ → Lp ℝ 2 μ} {f : Lp ℝ 2 μ}
    (hu : ∀ n, dist f (u n) < (1 / 2 : ℝ) ^ n) :
    ∀ᵐ x ∂μ, Tendsto (fun n => u n x) atTop (𝓝 (f x)) := by
  have sm : Summable (fun n : ℕ => (1/2 : ℝ)^n) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have e : Tendsto u atTop (𝓝 f) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [sm.tendsto_atTop_zero.eventually (gt_mem_nhds hε)] with n hn
    rw [dist_comm]
    exact (hu n).trans hn
  obtain ⟨ns,hns,hs⟩ := (tendstoInMeasure_of_tendsto_Lp e).exists_seq_tendsto_ae
  have b : (∑' n : ℕ, ENNReal.ofReal (2 * (1/2 : ℝ)^n)) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (sm.mul_left 2)]
    exact ENNReal.ofReal_ne_top
  have a : ∀ᵐ x ∂μ, ∃ l : ℝ, Tendsto (fun n => u n x) atTop (𝓝 l) := by
    apply Lp.ae_tendsto_of_cauchy_eLpNorm (p := 2) (fun n => (Lp.stronglyMeasurable (u
      n)).aestronglyMeasurable)
      (by norm_num) b
    intro N n m hn hm
    rw [← Lp.edist_def, edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    have k (i : ℕ) (hi : N ≤ i) : dist f (u i) < (1/2 : ℝ)^N :=
      (hu i).trans_le (pow_le_pow_of_le_one (by norm_num) (by norm_num) hi)
    linarith [k n hn, k m hm, dist_triangle (u n) f (u m), dist_comm (u n) f]
  filter_upwards [a,hs] with x hx hxs
  obtain ⟨l,hl⟩ := hx
  rwa [← tendsto_nhds_unique (hl.comp hns.tendsto_atTop) hxs]

/-- Every parameter slice has the correct L² class. The spatial null set can depend on time. -/
theorem parametric_L2_version {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] [Nonempty Y] {v : Y → Lp ℝ 2 μ} (hv : Continuous
      v) :
    ∃ u : Y → X → ℝ, Measurable (fun p : Y × X => u p.1 p.2) ∧
      ∀ t, ⇑(v t) =ᵐ[μ] u t := by
  classical
  let d := denseSeq Y
  have e (k : ℕ) (t : Y) : ∃ n, dist (v t) (v (d n)) < (1/2 : ℝ)^k := by
    exact (denseRange_denseSeq Y).exists_mem_open
      (s := {s | dist (v t) (v s) < (1/2 : ℝ)^k})
      (isOpen_lt (continuous_const.dist hv) continuous_const)
      ⟨t, by change dist (v t) (v t) < (1/2 : ℝ)^k; rw [dist_self]; positivity⟩
  let w (k : ℕ) (t : Y) := v (d (Nat.find (e k t)))
  have a (k : ℕ) : Measurable (fun p : Y × X => w k p.1 p.2) := by
    exact Measurable.find (f := fun n (p : Y × X) => v (d n) p.2)
      (p := fun n (p : Y × X) => dist (v p.1) (v (d n)) < (1/2 : ℝ)^k)
      (fun n => (Lp.stronglyMeasurable (v (d n))).measurable.comp measurable_snd)
      (fun n => measurableSet_lt ((hv.dist (continuous_const (y := v (d n)))).measurable.comp
        measurable_fst) measurable_const) (fun p => e k p.1)
  refine ⟨fun t x => limsup (fun n => w n t x) atTop, Measurable.limsup a, fun t => ?_⟩
  have b : ∀ n, dist (v t) (w n t) < (1/2 : ℝ)^n := fun n => Nat.find_spec (e n t)
  filter_upwards [fast_L2_limit b] with x hx
  exact hx.limsup_eq.symm

/-- Every time slice has the correct L² class. The spatial null set can depend on time. -/
theorem continuous_L2_version {v : ℝ → Lp ℝ 2 μ} (hv : Continuous v) :
    ∃ u : ℝ → X → ℝ, Measurable (fun p : ℝ × X => u p.1 p.2) ∧
      ∀ t, ⇑(v t) =ᵐ[μ] u t :=
  parametric_L2_version hv

end LiYau
