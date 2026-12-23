/-
Copyright (c) 2026 Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Cristiana De Filippis, Tuomo Kuusi, Giuseppe Mingione
-/

/- Modified by Lean Pool contributors for the module layout and pinned Lean and Mathlib. -/

module

public import LeanPool.SolaUnique.Frozen.Sobolev.TraceSpace
public import LeanPool.SolaUnique.Library.Sobolev.Trace.Defs
import LeanPool.SolaUnique.Library.Sobolev.Trace.Kernel
import LeanPool.SolaUnique.Library.Sobolev.TraceRange.Quotient
import Mathlib.LinearAlgebra.Isomorphisms

/-! # Assec: Trace Identification -/

public section

open MeasureTheory

namespace PLaplace.Paper

/-- `assec#trace-identification`: the trace operator induces a linear
equivalence from the frozen quotient to the boundary trace range. The quotient norm of the class of
each boundary trace equals the infimum of the Sobolev norms of its lifts. There is exactly one trace
operator (`PLaplace.existsUnique_trace`). -/
theorem assec.trace_identification {n : ℕ} (Ω : TopologicalSpace.Opens (Fin n → ℝ))
    (hΩb : Bornology.IsBounded (Ω : Set (Fin n → ℝ)))
    (_hΩc : IsConnected (Ω : Set (Fin n → ℝ)))
    (hΩL : IsLipschitzDomain (Ω : Set (Fin n → ℝ)))
    (p : ℝ) (hp : 2 < p) (hpn : p < (n : ℝ)) :
    letI : Fact (1 ≤ p) := ⟨by linarith⟩
    ∀ T : SobolevSpace Ω p →L[ℝ] Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω),
      IsTraceOperator (by exact_mod_cast (show (2 : ℝ) ≤ n from (hp.trans hpn).le))
        Ω hΩb hΩL p T →
      ∃ e : TraceSpace Ω hΩb hΩL p ≃ₗ[ℝ] LinearMap.range T.toLinearMap,
        (∀ G : SobolevSpace Ω p,
          (e (Submodule.Quotient.mk G) : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω)) = T G) ∧
        ∀ g : LinearMap.range T.toLinearMap,
          ‖e.symm g‖ = sInf {b : ℝ | ∃ G : SobolevSpace Ω p, T G = g ∧ ‖G‖ = b} := by
  let : Fact (1 ≤ p) := ⟨by linarith⟩
  have hn : 2 ≤ n := by exact_mod_cast (show (2 : ℝ) ≤ n from (hp.trans hpn).le)
  intro T hT
  have hker := ker_trace hn Ω hΩb hΩL p T hT
  let e : TraceSpace Ω hΩb hΩL p ≃ₗ[ℝ] LinearMap.range T.toLinearMap :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans T.toLinearMap.quotKerEquivRange
  have happly (G : SobolevSpace Ω p) :
      (e (Submodule.Quotient.mk G) : Lp ℝ (ENNReal.ofReal p) (surfaceMeasure Ω)) = T G := by
    simp only [e, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
      LinearMap.quotKerEquivRange_apply_mk, ContinuousLinearMap.coe_coe]
  refine ⟨e, happly, fun g => ?_⟩
  have hfiber (G : SobolevSpace Ω p) : Submodule.Quotient.mk G = e.symm g ↔ T G = g := by
    constructor
    · intro h
      rw [← happly, h, LinearEquiv.apply_symm_apply]
    · intro h
      apply e.injective
      rw [LinearEquiv.apply_symm_apply]
      exact Subtype.ext ((happly G).trans h)
  have hlifts : {b : ℝ | ∃ G : SobolevSpace Ω p, Submodule.Quotient.mk G = e.symm g ∧ ‖G‖ = b} =
      {b : ℝ | ∃ G : SobolevSpace Ω p, T G = g ∧ ‖G‖ = b} := by
    simp only [hfiber]
  have hnorm := norm_traceClass hn Ω hΩb hΩL p (by linarith : 1 < p) (e.symm g)
  rw [hlifts] at hnorm
  obtain ⟨G, hG⟩ := g.property
  exact (hnorm.csInf_eq ⟨‖G‖, G, hG, rfl⟩).symm

end PLaplace.Paper

end
