/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Weight.Energy
public import LeanPool.LiYau.Form.LocalGamma

/-! # Time change of energy densities on the common core and full domain -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped ENNReal
namespace LiYau
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
namespace Weight
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace X] {D : FormData μ F} (w : Weight μ) (H : D.IsDirichlet)
variable [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] [SigmaFinite μ] (d : H.EnergyDominant)
open FormData.IsDirichlet


include d in
theorem coreGamma (f : (w.form H).coreSpace) :
    ∀ᵐ x ∂μ, w.h x ^ 2 * (w.dirichlet H).gammaCore f x = H.gammaCore (w.core H f) x := by
  have i := (w.integrable _).mp ((w.dirichlet H).gammaCore_integrable f)
  have j := H.gammaCore_integrable (w.core H f)
  have e := H.core_detect (i.sub j) (by
    intro k
    obtain ⟨x,hx⟩ := k.property
    let l : (w.form H).coreSpace := ⟨k.val,(w.equiv H).symm x,(w.rep_iff H _ _).mpr
      (by rw [ContinuousLinearEquiv.apply_symm_apply]; exact hx)⟩
    simp only [Pi.sub_apply,sub_mul,integral_sub (test_integrable i k) (test_integrable j k)]
    apply sub_eq_zero.mpr
    simp_rw [mul_assoc]
    rw [← w.integral]
    exact ((w.dirichlet H).gammaCore_test (w.dominant H d) f l).trans
      (((w.dirichlet H).coreMeasure_test f l).symm.trans (by
        rw [w.measure]
        exact (H.coreMeasure_test (w.core H f) k).trans (H.gammaCore_test d _ _).symm)))
  exact e.mono fun _ he => sub_eq_zero.mp he

theorem formGamma (u : w.Domain H) :
    ∀ᵐ x ∂μ, w.h x ^ 2 * (w.dirichlet H).formGamma (w.dominant H d) u x =
      H.formGamma d (w.equiv H u) x := by
  obtain ⟨f,l⟩ := (w.dirichlet H).coreLift_seq u
  obtain ⟨p,hp,A⟩ := (w.dirichlet H).formGamma_subseq (w.dominant H d) l
  obtain ⟨q,hq,B⟩ := H.formGamma_subseq d (((w.equiv H).continuous.tendsto u).comp
    (l.comp hp.tendsto_atTop))
  have e (k : ℕ) : ∀ᵐ x ∂μ, w.h x ^ 2 * (w.dirichlet H).formGamma (w.dominant H d)
      ((w.dirichlet H).coreLift (f k)) x =
      H.formGamma d (w.equiv H ((w.dirichlet H).coreLift (f k))) x := by
    rw [w.lift]
    filter_upwards [w.coreGamma H d (f k),H.formGamma_core d (w.core H (f k)),
      w.back.ae_eq ((w.dirichlet H).formGamma_core (w.dominant H d) (f k))] with x a b c
    rw [c,b,a]
  filter_upwards [w.back.ae_le A,B,ae_all_iff.mpr e] with x a b c
  exact tendsto_nhds_unique_of_eventuallyEq ((a.comp hq.tendsto_atTop).const_mul _) b
    (Eventually.of_forall fun n => c (p (q n)))

end Weight
end
end LiYau
