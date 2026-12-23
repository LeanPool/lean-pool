/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Lipschitz
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Order.Filter.AtTopBot.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.Truncation
public import LeanPool.SolaUnique.Library.Common.WeakGradient

/-!
# Truncation of Sobolev jets and graph elements

For `k > 0` the truncation `T_k(t) = max{-k, min{t, k}}` is `1`-Lipschitz
`T4_lipschitzWith_trunc`, and Mathlib's totalized derivative of `T_k` is `1` on `(-k, k)` and
`0` elsewhere (`T4_deriv_trunc`): on `|t| < k` the map is the identity near `t`; for `t ≥ k`
(resp. `t ≤ -k`) the point `t` is a global maximum (resp. minimum) of `T_k`, so the derivative
vanishes, also at the kinks `±k` where `T_k` is not differentiable.

* `trunc_locJet`: the local chain rule `lipschitz_comp_locJet` with `F = T_k`, whose gradient
  `T_k'(u) G` is exactly `1_{|u| < k} G`.
* `exists_truncation`: since `|T_k t| ≤ |t|`, `T_k ∘ u ∈ Lʳ(Ω)`, and the global chain rule
  `lipschitz_comp_jet` gives a global jet; its two components, transported to
  `EuclideanSpace`, form a graph element (`HasWeakGradient` is insensitive to a.e. changes,
  `hasWeakGradient_congr_of_aeEq`). Uniqueness: an element of the graph is determined by its two
  `Lp`
  components (`T4_ext`).
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section T4Helpers

open Set

variable {n : ℕ}

/-- The truncation `T_k` is `1`-Lipschitz. -/
theorem T4_lipschitzWith_trunc (k : ℝ) (hk : 0 < k) : LipschitzWith 1 (trunc k hk) :=
  (LipschitzWith.id.min_const k).const_max (-k)

/-- Mathlib's totalized derivative of `T_k` is `1` on `(-k, k)` and `0` elsewhere, also at the
kinks `±k`, which are a global maximum and a global minimum. -/
theorem T4_deriv_trunc (k : ℝ) (hk : 0 < k) (t : ℝ) :
    deriv (trunc k hk) t = if |t| < k then 1 else 0 := by
  split_ifs with ht
  · have hev : trunc k hk =ᶠ[𝓝 t] id := by
      filter_upwards [Ioo_mem_nhds (abs_lt.1 ht).1 (abs_lt.1 ht).2] with s hs
      simp only [trunc, id]
      rw [min_eq_left hs.2.le, max_eq_right hs.1.le]
    rw [hev.deriv_eq, deriv_id]
  · rcases le_or_gt k t with hkt | htk
    · refine IsLocalMax.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simp only [trunc]
      rw [min_eq_right hkt, max_eq_right (show -k ≤ k by linarith)]
      exact max_le (by linarith) (min_le_right _ _)
    · have hkt : t ≤ -k := by
        by_contra hc
        exact ht (abs_lt.2 ⟨not_le.1 hc, htk⟩)
      refine IsLocalMin.deriv_eq_zero (Eventually.of_forall fun s => ?_)
      simp only [trunc]
      rw [min_eq_left (show t ≤ k by linarith), max_eq_left hkt]
      exact le_max_left _ _

/-- An element of the graph `W^{1,r}(Ω)` is determined by its value and its gradient. -/
theorem T4_ext {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {z z' : SobolevSpace Ω r} (hv : z.value = z'.value) (hg : z.grad = z'.grad) : z = z' := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext hv hg

end T4Helpers

/-- Local truncation: for `k > 0` the local jet of `T_k ∘ u` has gradient `1_{|u| < k} G`, zero
also on both level sets `{u = ±k}`. -/
theorem trunc_locJet {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    (hr : 1 ≤ r) (k : ℝ) (hk : 0 < k) {u : (Fin n → ℝ) → ℝ} {G : (Fin n → ℝ) → (Fin n → ℝ)}
    (h : MemSobolevLoc Ω r hr u G) :
    MemSobolevLoc Ω r hr (fun x => trunc k hk (u x))
      (fun x => if |u x| < k then G x else 0) := by
  have key := lipschitz_comp_locJet hr h (T4_lipschitzWith_trunc k hk)
  have hG : (fun x => deriv (trunc k hk) (u x) • G x) =
      fun x => if |u x| < k then G x else 0 := by
    funext x
    rw [T4_deriv_trunc]
    split_ifs <;> simp
  rw [hG] at key
  exact key

/-- For `k > 0` and `w ∈ W^{1,r}(Ω)` exactly one graph element is the truncation `T_k w`. -/
theorem exists_truncation {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (k : ℝ) (hk : 0 < k) (w : SobolevSpace Ω r) :
    ∃! z : SobolevSpace Ω r, IsTruncationOf k hk w z := by
  have hr : 1 ≤ r := Fact.out
  have hT := T4_lipschitzWith_trunc k hk
  let e := EuclideanSpace.equiv (Fin n) ℝ
  have hw : MemSobolev Ω r hr (⇑w.value) (fun x i => w.grad x i) :=
    ⟨Lp.memLp _, e.toContinuousLinearMap.comp_memLp w.grad, w.2⟩
  have hv : MemLp (trunc k hk ∘ ⇑w.value) (ENNReal.ofReal r)
      (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    (Lp.memLp w.value).of_le (hT.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Eventually.of_forall fun x => by
        simpa [Real.norm_eq_abs] using abs_trunc_le k hk (w.value x))
  have hz := lipschitz_comp_jet hr hw hT hv
  have hgE : MemLp (fun x => e.symm (deriv (trunc k hk) (w.value x) • fun i => w.grad x i))
      (ENNReal.ofReal r) (volume.restrict (Ω : Set (Fin n → ℝ))) :=
    e.symm.toContinuousLinearMap.comp_memLp' hz.2.1
  have hmem : HasWeakGradient Ω (⇑(hv.toLp _)) (fun x i => (hgE.toLp _) x i) := by
    refine hasWeakGradient_congr_of_aeEq hz.2.2 hv.coeFn_toLp.symm ?_
    filter_upwards [hgE.coeFn_toLp] with x hx
    funext i
    rw [hx]
    rfl
  let z : SobolevSpace Ω r := ⟨WithLp.toLp _ (hv.toLp _, hgE.toLp _), hmem⟩
  have hzv : z.value = hv.toLp _ := rfl
  have hzg : z.grad = hgE.toLp _ := rfl
  have hzt : IsTruncationOf k hk w z := by
    refine ⟨?_, ?_⟩
    · rw [hzv]
      exact hv.coeFn_toLp
    · rw [hzg]
      filter_upwards [hgE.coeFn_toLp] with x hx
      rw [hx, T4_deriv_trunc]
      split_ifs
      · rw [one_smul]
        exact e.symm_apply_apply (w.grad x)
      · rw [zero_smul, map_zero]
  exact ⟨z, hzt, fun y hy =>
    T4_ext (Lp.ext (hy.1.trans hzt.1.symm)) (Lp.ext (hy.2.trans hzt.2.symm))⟩

end PLaplace

end
