/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostSectionGaps
public import LeanPool.Hilbert16.Proof.Geometry.NominalEdgeTangency
public import LeanPool.Hilbert16.Analysis.ODE.TubeTransverseTangency

/-! # Zero transverse coordinate at the nominal outgoing cut
Source: manuscript §2.4, lines 265–280, regular transport on the original edge.
-/

@[expose] public section

noncomputable section
open Set
open scoped ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily Hilbert16Target

/-- A supplied regular tube assigns transverse coordinate zero to the outgoing cut.
Source: §2.4, lines 265–280. The nominal source field is tangent to the spatial edge
without any restriction on the time factor. The inverse tube differential makes
its transverse coordinate constant on the reference arc. At the physical section
this coordinate is zero by the prescribed time-zero slice. No independent edge
orbit or positive-time parametrization is needed.
DAG: G11_NominalOutgoingTransverseZero. -/
theorem nominalOutgoingTransverseZero {s : ℕ} {d : Data s} {T : ℝ}
    (D : HostSectionGaps.Data d T) (k : Edge s)
    (tube : OpenPartialHomeomorph (Parameters s × (ℝ × ℝ)) (Parameters s × Plane))
    (lo hi width : ℝ) (hl : lo < 0) (hh : 0 < hi) (hw : 0 < width)
    (hsource : tube.source = D.parameters ×ˢ (Ioo lo hi ×ˢ Ioo (-width) width))
    (hparam : ∀ z ∈ tube.source, (tube z).1 = z.1)
    (hinverse : DifferentiableOn ℝ tube.symm tube.target)
    (hbase : ∀ r ∈ Icc (D.outgoingCut k) (D.sectionPosition k),
      ((0 : Parameters s), HostSectionGaps.edgePoint d k r) ∈ tube.target)
    (hslice : ∀ r ∈ Ioo (-width) width,
      (tube (0, (0, r))).2 = (D.localData k).crossSection.parametrization r)
    (hode : ∀ p ∈ D.parameters, ∀ t ∈ Ioo lo hi, ∀ r ∈ Ioo (-width) width,
      HasDerivAt (fun a ↦ (tube (p, (a, r))).2)
        (parameterField d T p (tube (p, (t, r))).2) t) :
    (tube.symm (0, HostSectionGaps.edgePoint d k (D.outgoingCut k))).2.2 = 0 := by
  let E := ContinuousLinearEquiv.finTwoArrow ℝ ℝ
  let path := HostSectionGaps.edgePoint d k
  let S := Icc (D.outgoingCut k) (D.sectionPosition k)
  have hsub : S ⊆ Icc (0 : ℝ) 1 :=
    Icc_subset_Icc (D.outgoingCut_mem k).1.le (D.sectionPosition_mem k).2.le
  have hdiff (t : ℝ) (ht : t ∈ S) : DifferentiableAt ℝ path t :=
    E.symm.differentiableAt.comp t
      ((d.labeling.geometry.edge_smooth k t (hsub ht)).differentiableAt (by simp))
  have htangent (t : ℝ) (ht : t ∈ S) :
      ∃ a : ℝ, parameterField d T 0 (path t) = a • deriv path t := by
    obtain ⟨a, ha⟩ := nominalEdgeTangency d T k (hsub ht)
    refine ⟨a, ?_⟩
    have hd := E.symm.hasFDerivAt.comp_hasDerivAt t
      ((d.labeling.geometry.edge_smooth k t (hsub ht)).differentiableAt
        (by simp)).hasDerivAt
    have hder : deriv path t = E.symm (deriv (d.labeling.geometry.edge k) t) := hd.deriv
    rw [hder, ← map_smul, ← ha]
    funext i
    fin_cases i <;> rfl
  have hc := tube.tubeTransverse_tangentArc D.parameters (Ioo lo hi)
    (Ioo (-width) width) isOpen_Ioo hsource hparam hinverse (parameterField d T)
    hode 0 S (convex_Icc _ _) path hdiff htangent hbase
  have hz : ((0 : Parameters s), (0, (0 : ℝ))) ∈ tube.source := by
    rw [hsource]
    exact ⟨(D.localData k).zero_mem, ⟨hl, hh⟩, ⟨neg_neg_of_pos hw, hw⟩⟩
  have hend : tube (0, (0, 0)) = (0, path (D.sectionPosition k)) := by
    apply Prod.ext
    · exact hparam _ hz
    · rw [hslice 0 ⟨neg_neg_of_pos hw, hw⟩, D.section_origin]
  have heq := hc (D.sectionPosition k) ⟨(D.outgoingCut_mem k).2.le, le_rfl⟩
    (D.outgoingCut k) ⟨le_rfl, (D.outgoingCut_mem k).2.le⟩
  rw [← hend, tube.left_inv hz] at heq
  exact heq

end Hilbert16.HostCyclicPassage
