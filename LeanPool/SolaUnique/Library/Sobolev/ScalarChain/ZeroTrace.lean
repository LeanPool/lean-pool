/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Defs
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Truncation
public import LeanPool.SolaUnique.Library.Sobolev.ScalarChain.Continuity
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Basic.Trunc
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspaceIsClosed
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import LeanPool.SolaUnique.Library.Common.ZeroTraceTruncation

/-!
# Truncation preserves the zero-trace space

For `k > 0`, the truncation of an element of `W^{1,r}_0(Ω)` lies in `W^{1,r}_0(Ω)`
`truncW_mem_zero`.

* Smooth truncations. For `m ∈ ℕ` let `g_m` be a smooth bump on `ℝ` equal to `1` on
  `|t| ≤ k - k/(m+2)` and to `0` on `|t| ≥ k` (`truncationBump`), and `F_m(t) = ∫₀ᵗ g_m`
  (`smoothTruncation`).
  Then `F_m` is smooth, `F_m(0) = 0`, `|F_m t| ≤ |t|`, `F_m → T_k` pointwise
  (`tendsto_smoothTruncation`,
  with `|F_m t - T_k t| ≤ 2k/(m+2)`), and `F_m' = g_m → 1_{(-k,k)}` pointwise *everywhere*,
  also at `±k` (`tendsto_truncationBump`).
* Test classes. A smooth compactly supported `ψ` has the weak gradient `∇ψ` on `Ω`
  (`hasWeakGradient_smooth_compactSupport`, by Mathlib's integration by parts), so it defines a
  graph element
  with value `ψ` and gradient `∇ψ` (`exists_sobolev_of_smooth_compactSupport`). The generating set
  of
  `zeroTraceSubspace` is closed under sums and scalar multiples, so it contains its span
  (`span_smoothSobolevTests_subset`).
* One test. If `v` is the class of a test `φ` and `z = T_k v`, the classes of the tests
  `F_m ∘ φ` converge to `z` in the graph: the values `F_m ∘ φ → T_k ∘ φ` and the gradients
  `g_m(φ) ∇φ → 1_{|φ| < k} ∇φ` pointwise, dominated by `|φ|` and `|∇φ|`
  (`tendsto_Lp_of_dominated`). Hence `z ∈ W₀`, which is closed
  (`truncation_mem_zeroTrace_of_smoothTest`).
* General case. Approximate `w ∈ W₀` by test classes `v_j → w`; the continuous truncation map
  of `continuous_truncW` gives `T v_j → T w` with `T v_j ∈ W₀`; closedness gives `T w ∈ W₀`,
  and `exists_truncation` identifies `z = T w`.
-/

public section

open MeasureTheory Filter Topology

namespace PLaplace

section T7Helpers

open Set
open scoped ContDiff Interval

variable {n : ℕ}

/-! ### Zero-trace truncation -/

/-! ### Smooth approximations of the truncation -/

/-! ### Classes of smooth compactly supported functions -/

section Linear

variable {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]

end Linear

end T7Helpers

/-- For every `k > 0` the truncation of an element of `W^{1,r}_0(Ω)` lies in `W^{1,r}_0(Ω)`. -/
theorem truncW_mem_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] (k : ℝ) (hk : 0 < k) {w z : SobolevSpace Ω r}
    (hw : w ∈ zeroTraceSubspace Ω r) (hz : IsTruncationOf k hk w z) :
    z ∈ zeroTraceSubspace Ω r := by
  obtain ⟨T, hTc, hT⟩ := continuous_truncW (Ω := Ω) (r := r) k hk
  rw [(exists_truncation k hk w).unique hz (hT w)]
  have hw' : w ∈ closure (smoothSobolevTests Ω r) := by
    rw [zeroTraceSubspace_eq_closure_span_tests, ← SetLike.mem_coe,
        Submodule.topologicalClosure_coe] at hw
    exact closure_mono span_smoothSobolevTests_subset hw
  obtain ⟨v, hvS, hvlim⟩ := mem_closure_iff_seq_limit.1 hw'
  exact (zeroTraceSubspace_isClosed Ω r).mem_of_tendsto ((hTc.tendsto w).comp hvlim)
    (Eventually.of_forall fun j => truncation_mem_zeroTrace_of_smoothTest k hk (hvS j) (hT (v j)))

end PLaplace

end
