/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Defs
public import LeanPool.KPZDirectedLandscape.Frozen.Defs.HittingAiryKernel
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.AiryProfile
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.FirstHit
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.GridLaw
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.AiryHit.GaussianHit

/-!
# NQR's Brownian hitting kernel is MQR's left-hit kernel

`S^{epi(−h₀⁻)}_{−t,x}(v,u)` equals the host's `hittingAiryKernel h true t x (−v) (−u)`
(equation (3.11) of the Acta edition of MQR on the left half-line): reflect `B ↦ −B`
and the time axis, then split the hitting time
over sites, and identify the reflected path on the sites with the frozen Gaussian grid.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

namespace KPZIdentification.RBM.LimitKernel

open KPZDirectedLandscape

open Classical in
/-- The site-`s` contribution as a function of the reflected grid heights `G s = −f(−s)`. -/
@[expose] noncomputable def nqrSiteHitValue (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x v u : ℝ)
    (s : h.sites) (G : h.sites → ℝ) : ℝ :=
  if 0 ≤ -(s : ℝ) ∧ -h.height s ≤ v - G s ∧
      ∀ s' : h.sites, 0 ≤ -(s' : ℝ) → -(s' : ℝ) < -(s : ℝ) → v - G s' < -h.height s'
  then nqrAiryOp t (x + s) (v - G s) u else 0

open Classical in
theorem measurable_nqrSiteHitValue (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x v u : ℝ)
    (s : h.sites) : Measurable (nqrSiteHitValue h t x v u s) := by
  classical
  have hev (j : h.sites) : Measurable fun G : h.sites → ℝ => G j := measurable_pi_apply j
  unfold nqrSiteHitValue
  refine Measurable.ite ?_ ?_ measurable_const
  · refine measurableSet_setOfPred.mpr (Measurable.and measurable_const
      (Measurable.and (measurableSet_setOfPred.mp
        (measurableSet_le measurable_const (measurable_const.sub (hev s))))
        (Measurable.forall fun s' => Measurable.imp measurable_const
          (Measurable.imp measurable_const (measurableSet_setOfPred.mp
            (measurableSet_lt (measurable_const.sub (hev s')) measurable_const))))))
  · simp_rw [nqrAiryOp_eq_airyKernel]
    exact (KPZFixedPoint.measurable_mqrAiryKernel t (x + s) (-u)).comp
      (measurable_const.sub (hev s)).neg

open Classical in
private theorem nqrSiteHitValue_reflected (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x v u : ℝ)
    (s : h.sites) :
    (fun f : C(ℝ, ℝ) =>
      if nqrFirstHitAt h v f s then nqrAiryOp t (x + s) (v + f (-(s : ℝ))) u else 0) =
      nqrSiteHitValue h t x v u s ∘ nqrReflectedGrid h.sites := by
  funext f
  simp only [Function.comp_apply, nqrSiteHitValue, nqrReflectedGrid, sub_neg_eq_add]
  have hiff : nqrFirstHitAt h v f s ↔ (0 ≤ -(s : ℝ) ∧ -h.height s ≤ v + f (-(s : ℝ)) ∧
      ∀ s' : h.sites, 0 ≤ -(s' : ℝ) → -(s' : ℝ) < -(s : ℝ) →
        v + f (-(s' : ℝ)) < -h.height s') := Iff.rfl
  by_cases hc : nqrFirstHitAt h v f s
  · rw [ite_eq_left hc, ite_eq_left (hiff.mp hc)]
  · rw [ite_eq_right hc, ite_eq_right (fun h' => hc (hiff.mpr h'))]

open Classical in
private theorem nqrSiteHitValue_grid (h : FiniteWedge) (t : Ioi (0 : ℝ)) (x v u : ℝ)
    (s : h.sites) :
    nqrSiteHitValue h t x v u s ∘ (fun w (j : h.sites) => gridBrownian h.sites w j) =
      hittingAiryIntegrand h true t x (-v) (-u) s := by
  classical
  funext w
  rw [Function.comp_apply, KPZFixedPoint.mqrHittingAiryIntegrand_if]
  unfold nqrSiteHitValue KPZFixedPoint.mqrHitAt
  simp only [sideDistance, ite_true]
  refine if_congr ⟨fun ⟨h0, h1, h2⟩ => ⟨h0, by linarith, fun j hj0 hjlt => ?_⟩,
    fun ⟨h0, h1, h2⟩ => ⟨h0, by linarith, fun j hj0 hjlt => ?_⟩⟩ ?_ rfl
  · linarith [h2 j hj0 hjlt]
  · linarith [h2 j hj0 hjlt]
  · rw [nqrAiryOp_eq_airyKernel]
    congr 1 <;> ring

open Classical in
/-- NQR's hitting kernel `S^{epi(−h₀⁻)}_{−t,x}(v,u)` is MQR's left-hit Airy kernel at
`(−v, −u)`. -/
theorem nqrEpiHitKernel_eq_hittingAiryKernel (h : FiniteWedge) (t : Ioi (0 : ℝ))
    (x v u : ℝ) :
    nqrEpiHitKernel h t x v u = hittingAiryKernel h true t x (-v) (-u) := by
  classical
  have hmap := map_brownianLaw_nqrReflectedGrid h.sites
  have hR := measurable_nqrReflectedGrid h.sites
  have hgB : Measurable (fun w (j : h.sites) => gridBrownian h.sites w j) :=
    Measurable.of_eval fun j => KPZFixedPoint.measurable_mqrGridBrownian _ j
  have hΦ := measurable_nqrSiteHitValue h t x v u
  have hintG (s : h.sites) : Integrable (nqrSiteHitValue h t x v u s)
      ((gridGaussian h.sites).map fun w (j : h.sites) => gridBrownian h.sites w j) := by
    refine (integrable_map_measure (hΦ s).aestronglyMeasurable hgB.aemeasurable).2 ?_
    rw [nqrSiteHitValue_grid]
    exact KPZFixedPoint.integrable_mqr_hittingAiryIntegrand h true t x (-v) (-u) s
  have hintW (s : h.sites) : Integrable (nqrSiteHitValue h t x v u s ∘ nqrReflectedGrid h.sites)
      (Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)) :=
    (integrable_map_measure (hΦ s).aestronglyMeasurable hR.aemeasurable).1 (hmap ▸ hintG s)
  unfold nqrEpiHitKernel hittingAiryKernel
  simp_rw [nqrEpiHitIntegrand_eq_sum]
  rw [integral_finsetSum _ fun s _ => by rw [nqrSiteHitValue_reflected]; exact hintW s]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [nqrSiteHitValue_reflected, ← nqrSiteHitValue_grid]
  calc ∫ f, (nqrSiteHitValue h t x v u s ∘ nqrReflectedGrid h.sites) f
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ))
      = ∫ G, nqrSiteHitValue h t x v u s G
          ∂(Brownian.brownianLaw 2 0 : Measure C(ℝ, ℝ)).map (nqrReflectedGrid h.sites) :=
        (integral_map hR.aemeasurable (hΦ s).aestronglyMeasurable).symm
    _ = ∫ G, nqrSiteHitValue h t x v u s G
          ∂(gridGaussian h.sites).map fun w (j : h.sites) => gridBrownian h.sites w j := by
        rw [hmap]
    _ = _ := integral_map hgB.aemeasurable (hΦ s).aestronglyMeasurable

end KPZIdentification.RBM.LimitKernel

end
