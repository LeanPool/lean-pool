/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Library.Sobolev.ACL.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.Defs
public import LeanPool.SolaUnique.Library.Sobolev.Product.CompactSupport
public import LeanPool.SolaUnique.Library.Sobolev.Product.Multiplier
public import LeanPool.SolaUnique.Library.Sobolev.Weak.Graph
public import LeanPool.SolaUnique.Frozen.Sobolev.MemSobolev
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspace
public import LeanPool.SolaUnique.Frozen.Sobolev.ZeroTraceSubspaceIsClosed
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevProducts

/-!
# Multiplication by `W^{1,∞}` functions preserves the zero-trace space

`mulW_mem_zero`: on an arbitrary open `Ω ⊆ ℝⁿ` and for finite `r ≥ 1`, if `η` is essentially
bounded with essentially bounded weak gradient `H`, `w ∈ W^{1,r}_0(Ω)` and `z` is the product
(`IsMulOf η H w z`), then `z ∈ W^{1,r}_0(Ω)`.

Route. Let `M` be the continuous linear multiplier of `exists_mul_w1infty`. For a generator `v`
of `W^{1,r}_0(Ω)` (value a.e. a test `φ ∈ C^∞_c(Ω)`), `M v` has value `η φ` a.e., which vanishes
off the compact `tsupport φ ⊆ Ω`, so `M v ∈ W^{1,r}_0(Ω)` by
`mem_zeroTraceSubspace_of_isCompact` (`P5_map_mem`). The preimage of the closed `W^{1,r}_0(Ω)`
under `M` is a closed submodule containing the generators, hence contains the closure of their
span, which is `W^{1,r}_0(Ω)`. Finally `IsMulOf` determines the product (`eq_of_isMulOf`), so
`z = M w`.
-/

public section

open MeasureTheory

namespace PLaplace

section P5Helpers

variable {n : ℕ}

/-- A continuous linear map of `W^{1,r}(Ω)` that is multiplication by `η` on values maps
`W^{1,r}_0(Ω)` into itself: generators go to elements with compact support in `Ω`, and the
preimage of the closed `W^{1,r}_0(Ω)` is a closed submodule. -/
theorem P5_map_mem {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ} [Fact (1 ≤ r)]
    {η : (Fin n → ℝ) → ℝ} (M : SobolevSpace Ω r →L[ℝ] SobolevSpace Ω r)
    (hM : ∀ w, ⇑(M w).value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      (fun x => η x * w.value x))
    {w : SobolevSpace Ω r} (hw : w ∈ zeroTraceSubspace Ω r) :
    M w ∈ zeroTraceSubspace Ω r := by
  have hS : IsClosed (((zeroTraceSubspace Ω r).comap
      (M : SobolevSpace Ω r →ₗ[ℝ] SobolevSpace Ω r) : Submodule ℝ (SobolevSpace Ω r)) :
        Set (SobolevSpace Ω r)) :=
    (zeroTraceSubspace_isClosed Ω r).preimage M.continuous
  have hle : zeroTraceSubspace Ω r ≤ (zeroTraceSubspace Ω r).comap
      (M : SobolevSpace Ω r →ₗ[ℝ] SobolevSpace Ω r) := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hS
    rintro v ⟨φ, -, hc, hs, hv, -⟩
    change M v ∈ zeroTraceSubspace Ω r
    refine mem_zeroTraceSubspace_of_isCompact (M v) hc.isCompact hs ?_
    filter_upwards [hM v, hv] with x h1 h2 hx
    rw [h1, h2, image_eq_zero_of_notMem_tsupport hx, mul_zero]
  exact hle hw

end P5Helpers

/-- Multiplication by a `W^{1,∞}(Ω)` function maps `W^{1,r}_0(Ω)` into itself on an arbitrary open
`Ω`: the product of `w ∈ W^{1,r}_0(Ω)` with `η` lies in `W^{1,r}_0(Ω)`. -/
theorem mulW_mem_zero {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)} {r : ℝ}
    [Fact (1 ≤ r)] {η : (Fin n → ℝ) → ℝ} {H : (Fin n → ℝ) → (Fin n → ℝ)}
    (hη : MemLp η ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hH : MemLp H ⊤ (volume.restrict (Ω : Set (Fin n → ℝ))))
    (hηH : HasWeakGradient Ω η H) {w z : SobolevSpace Ω r}
    (hw : w ∈ zeroTraceSubspace Ω r) (hz : IsMulOf η H w z) :
    z ∈ zeroTraceSubspace Ω r := by
  obtain ⟨M, hM, -⟩ := exists_mul_w1infty (r := r) hη hH hηH
  rw [eq_of_isMulOf hz (hM w)]
  exact P5_map_mem M (fun v => (hM v).1) hw

end PLaplace

end
