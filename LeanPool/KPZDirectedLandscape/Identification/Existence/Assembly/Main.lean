/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

module

/- Modified by Lean Pool contributors when importing this project. -/

public import LeanPool.KPZDirectedLandscape.Identification.Existence.MarginalFact
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.Statements
public import LeanPool.KPZDirectedLandscape.Identification.RBM.TasepLimit.KernelConvergenceOn
public import LeanPool.KPZDirectedLandscape.PathLaws.Frozen.DL.Headline.IsDirectedLandscapeLaw
import LeanPool.KPZDirectedLandscape.Identification.Existence.Assembly.OneSided
import LeanPool.KPZDirectedLandscape.Identification.LandscapeFacts.Stationarity
import LeanPool.KPZDirectedLandscape.Identification.RBM.GapFormula.Main
import LeanPool.KPZDirectedLandscape.Identification.RBM.LimitKernel.Determinant
import LeanPool.KPZDirectedLandscape.KPZFixedPoint.Recenter.Translation

/-!
# Statement M from the finite-`N` formula and the kernel limit

`marginalFact_of_gapHitting_of_kernelConvergence` assembles Nica–Quastel–Remenik Corollary 4.2 for
the Dauvergne–Ortmann–Virág landscape (`MarginalFact`) from NQR's Theorem 2.1 (`RbmGapHitting`)
and the kernel form of their Proposition 3.2 (`NqrRbmKernelConvergence`). A general finite wedge is
translated so that its rightmost site is `0`; both sides are invariant under the translation.
`marginalFact_of_kernelConvergence` uses the proved Theorem 2.1, so only the kernel limit remains.
-/

public section

open MeasureTheory Set PathLaws PathLaws.DL PathLaws.DL.Draft

namespace KPZIdentification.Existence.Assembly

open KPZDirectedLandscape KPZIdentification.RBM.TasepLimit KPZIdentification.RBM.LimitKernel
open KPZIdentification.LandscapeFacts

/-- **Statement M, conditional on M2 and M3** (NQR Corollary 4.2 for DOV's landscape). -/
theorem marginalFact_of_gapHitting_of_kernelConvergence (hM2 : RbmGapHitting.{0})
    (hM3 : NqrRbmKernelConvergence) (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ))
    (hP : IsDirectedLandscapeLaw P) : MarginalFact P := by
  rw [marginalFact_iff_dov]
  intro r hr h m ξ hξ b
  set c := nqrRightmostSite h
  set h' := KPZFixedPoint.rescaleWedge ⟨1, zero_lt_one⟩ c 0 h
  have hmem (s : h.sites) : s.val - c ∈ h'.sites := by
    rw [KPZFixedPoint.rescaleWedge_one_sites]
    exact Finset.mem_image_of_mem _ s.property
  refine Eq.trans ?_ ((oneSided_marginal hM2 hM3 P hP h' (nqrRightmost_sites_nonpos h) hr
    (fun i => ξ i - c) (fun _ _ hij => sub_lt_sub_right (hξ hij) c) b).trans
      (KPZFixedPoint.mqrCdf_translate h ⟨r, hr⟩ c ξ hξ b).symm)
  set S : Set C(DirectedLandscapeDomain, ℝ) := {g | ∀ i, ∀ s : h'.sites,
    h'.height s + g (continuumMetricPoint s (ξ i - c) 0 r hr) ≤ b i}
  have hS : MeasurableSet S := by
    simp only [S, Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => (isClosed_iInter fun s : h'.sites => isClosed_le
      (continuous_const.add (continuous_eval_const _)) continuous_const).measurableSet
  have hshift : (P : Measure C(DirectedLandscapeDomain, ℝ)).map (landscapeSpatialShift c) = P :=
    congrArg Subtype.val (map_landscapeSpatialShift hP c)
  conv_rhs => rw [← hshift]
  rw [measureReal_def, measureReal_def,
    Measure.map_apply (continuous_landscapeSpatialShift c).measurable hS]
  congr 2
  ext g
  simp only [mem_ofPred_eq, mem_preimage, S, Finset.sup'_le_iff, Finset.mem_attach, true_implies,
    landscapeSpatialShift_apply, sub_add_cancel]
  refine forall_congr' fun i => ⟨fun hg s' => ?_, fun hg s => ?_⟩
  · obtain ⟨s', hs'⟩ := s'
    have hs'' := hs'
    rw [KPZFixedPoint.rescaleWedge_one_sites, Finset.mem_image] at hs''
    obtain ⟨s, hs, rfl⟩ := hs''
    have := hg ⟨s, hs⟩
    rw [← KPZFixedPoint.rescaleWedge_one_height c h ⟨s, hs⟩ hs'] at this
    simpa only [sub_add_cancel] using this
  · have := hg ⟨s.val - c, hmem s⟩
    rw [KPZFixedPoint.rescaleWedge_one_height c h s (hmem s)] at this
    simpa only [sub_add_cancel] using this

/-- **Statement M, conditional on M3 only**: NQR's Theorem 2.1 is proved (`rbmGapHitting_holds`),
so the marginals of the directed landscape are given by `mqrCdf` once the rescaled kernels
converge. -/
theorem marginalFact_of_kernelConvergence (hM3 : NqrRbmKernelConvergence)
    (P : ProbabilityMeasure C(DirectedLandscapeDomain, ℝ)) (hP : IsDirectedLandscapeLaw P) :
    MarginalFact P :=
  marginalFact_of_gapHitting_of_kernelConvergence RBM.rbmGapHitting_holds hM3 P hP

end KPZIdentification.Existence.Assembly

end
