/-
Copyright (c) 2026 Fabrice Baudoin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrice Baudoin
-/

-- Modified for Lean Pool.

module

public import LeanPool.LiYau.Form.UnitLimit

/-! # Closed convex sublevels of the energy on a spatial patch -/

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped CompactlySupported
namespace LiYau.FormData.IsDirichlet
noncomputable section
variable {X F : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup F] [NormedSpace ℝ F] {D : FormData μ F}
  [CompleteSpace F] [LocallyCompactSpace X] [SecondCountableTopology X]
  [BorelSpace X] [μ.Regular] (h : D.IsDirichlet)
variable [SigmaFinite μ] (d : h.EnergyDominant)

variable {f g χ : X → ℝ} {M Δ : ℝ} {U : Set X}

/-- Form-domain elements with energy at most M on the set U. -/
def energyLevel (U : Set X) (M : ℝ) : Set F :=
  {u | (∫ x in U, h.formGamma d u x ∂μ) ≤ M}

theorem formGamma_lintegral (U : Set X) (u : F) :
    (∫⁻ x in U, ENNReal.ofReal (h.formGamma d u x) ∂μ) =
      ENNReal.ofReal (∫ x in U, h.formGamma d u x ∂μ) :=
  (ofReal_integral_eq_lintegral_ofReal (h.formGamma_integrable d u).integrableOn
    (Eventually.of_forall (h.formGamma_nonneg d u))).symm

theorem energyLevel_closed (U : Set X) (p : 0 ≤ M) :
    IsClosed (h.energyLevel d U M) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a u m l
  obtain ⟨k,_,q⟩ := h.formGamma_subseq d l
  let g := fun n x => ENNReal.ofReal (h.formGamma d (a (k n)) x)
  have i (n : ℕ) : Measurable (g n) :=
    ((Lp.stronglyMeasurable _).measurable.pow_const 2).ennreal_ofReal
  change (∫ x in U, h.formGamma d u x ∂μ) ≤ M
  rw [← ENNReal.ofReal_le_ofReal_iff p,← h.formGamma_lintegral]
  have e : (fun x => ENNReal.ofReal (h.formGamma d u x)) =ᵐ[μ.restrict U]
      fun x => liminf (fun n => g n x) atTop := by
    filter_upwards [ae_restrict_of_ae q] with x hx
    exact (((ENNReal.continuous_ofReal.tendsto _).comp hx).liminf_eq).symm
  rw [lintegral_congr_ae e]
  apply (lintegral_liminf_le i).trans
  refine liminf_le_of_le (h := ?_)
  intro b hb
  obtain ⟨n,hn⟩ := hb.exists
  apply hn.trans
  unfold g
  rw [h.formGamma_lintegral]
  exact ENNReal.ofReal_le_ofReal (m (k n))

theorem formGamma_convex (u v : F) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) :
    ∀ᵐ x ∂μ, h.formGamma d (a • u + b • v) x ≤
      a * h.formGamma d u x + b * h.formGamma d v x := by
  filter_upwards [h.formGamma_add d (a • u) (b • v),h.formGamma_smul d u a,
    h.formGamma_smul d v b] with x hx hi hj
  rw [hi,hj,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq ha,Real.sqrt_sq hb] at hx
  have t := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
  rw [Real.sq_sqrt (h.formGamma_nonneg d _ _)] at t
  apply t.trans
  have e (r s : ℝ) : (a*r+b*s)^2 ≤ a*r^2+b*s^2 := by
    calc
      _ ≤ (a+b)*(a*r^2+b*s^2) := by nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (r-s))]
      _ = _ := by rw [he,one_mul]
  simpa only [Real.sq_sqrt (h.formGamma_nonneg d _ _)] using
    e (Real.sqrt (h.formGamma d u x)) (Real.sqrt (h.formGamma d v x))

theorem energyLevel_convex (U : Set X) (M : ℝ) : Convex ℝ (h.energyLevel d U M) := by
  intro u hu v hv a b ha hb he
  change (∫ x in U, h.formGamma d (a • u + b • v) x ∂μ) ≤ M
  have i := ((h.formGamma_integrable d u).const_mul a).integrableOn (s := U)
  have j := ((h.formGamma_integrable d v).const_mul b).integrableOn (s := U)
  apply (integral_mono_ae (h.formGamma_integrable d _).integrableOn (i.add j)
    (ae_restrict_of_ae (h.formGamma_convex d u v ha hb he))).trans
  erw [integral_add i j,integral_const_mul,integral_const_mul]
  apply (add_le_add (mul_le_mul_of_nonneg_left hu ha) (mul_le_mul_of_nonneg_left hv hb)).trans
  rw [← add_mul,he,one_mul]

end
end LiYau.FormData.IsDirichlet
