/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Solution.HasTruncatedTraces
public import LeanPool.SolaUnique.Library.Common.Sobolev.SobolevGraph

/-! # Sharp: Recovery Trace -/

public section

open MeasureTheory

namespace PLaplace.Paper.lem_sharp

private theorem eq_of_ae_value {n : ℕ} {Ω : TopologicalSpace.Opens (Fin n → ℝ)}
    {p : ℝ} [Fact (1 ≤ p)] {v w : SobolevSpace Ω p}
    (h : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] w.value) : v = w := by
  apply Subtype.ext
  apply WithLp.ofLp_injective
  exact Prod.ext (Lp.ext h) (Lp.ext (sobolev_grad_ae_eq h))

/-- `lem:sharp#recovery-trace`.
Condition (R3) gives the trace of the sharp solution truncation at every positive height,
as the quotient class of the truncation of any lift of the boundary datum. -/
theorem recovery_trace {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) [Fact (1 ≤ p)] (u : (Fin n → ℝ) → ℝ) (g : TraceSpace Ω hΩb hΩL p)
    (hu : HasTruncatedTraces Ω hΩb hΩL p u g)
    (k : ℝ) (hk : 0 < k) (v : SobolevSpace Ω p)
    (hv : v.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))] fun x => trunc k hk (u x))
    (G : SobolevSpace Ω p) (hG : Submodule.Quotient.mk G = g)
    (W : SobolevSpace Ω p)
    (hW : W.value =ᵐ[volume.restrict (Ω : Set (Fin n → ℝ))]
      fun x => trunc k hk (G.value x)) :
    (Submodule.Quotient.mk v : TraceSpace Ω hΩb hΩL p) = Submodule.Quotient.mk W := by
  obtain ⟨z, hz⟩ := hu k hk G hG
  apply (Submodule.Quotient.eq (p := zeroTraceSubspace Ω p)).mpr
  have heq : v - W = (z : SobolevSpace Ω p) := by
    apply eq_of_ae_value
    change ⇑(v.value - W.value) =ᵐ[_] ⇑(z : SobolevSpace Ω p).value
    filter_upwards [Lp.coeFn_sub v.value W.value, hv, hW, hz] with x hsub hx hx' hzx
    rw [hsub, Pi.sub_apply, hx, hx', hzx]
  rw [heq]
  exact z.property

end PLaplace.Paper.lem_sharp

end
