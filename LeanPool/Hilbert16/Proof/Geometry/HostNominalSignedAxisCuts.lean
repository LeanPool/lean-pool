/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import LeanPool.Hilbert16.Proof.Geometry.HostNominalSignedAxes

/-! # Nominal signed face centers deeper than the old reference cuts

Source: §2.4, lines 253–280; PROOF_ROUTE Section 2 items 4–5.
-/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps

/-- The two signed axis segments can be chosen strictly beyond the original cuts,
while retaining every smaller positive coordinate as an admissible face center.

Source: §2.4, lines 253–280, expanding the nominal recutting step.
DAG: G11B_HostNominalSignedAxisCuts.
Proof: start with hostNominalSignedAxes. The closed incoming arc from its initial
vertex to the old incoming cut and the closed outgoing arc from the old outgoing
cut to its terminal vertex are compact. Edge injectivity and strict cut inequalities
exclude the selected corner from both. Continuity of the two chart axes at the
corner puts sufficiently short signed axis segments outside those compact sets.
Their existing membership in the open incident edges then forces their source
parameters to lie strictly beyond the old cuts, toward the selected corner. -/
theorem hostNominalSignedAxisCuts {s : ℕ} (d : HostSourceFamily.Data s)
    (T : ℝ) (hT : 0 ≤ T) {D₀ : HostSectionGaps.Data d T} {k : Edge s}
    (C : HostNominalSaddleChartData D₀ k) :
    ∃ εin εout a b : ℝ,
      (εin = 1 ∨ εin = -1) ∧ (εout = 1 ∨ εout = -1) ∧
      0 < a ∧ a < C.radius ∧ 0 < b ∧ b < C.radius ∧
      (∀ x ∈ Ioc 0 a, C.H 0 (εin * x, 0) ∈
        edgePoint d (previous k) '' Ioo (D₀.incomingCut (previous k)) 1) ∧
      (∀ y ∈ Ioc 0 b, C.H 0 (0, εout * y) ∈
        edgePoint d k '' Ioo 0 (D₀.outgoingCut k)) := by
  obtain ⟨εin, εout, a, b, hεin, hεout, ha, har, hb, hbr, hin, hout⟩ :=
    hostNominalSignedAxes d T hT C
  let cin := edgePoint d (previous k)
  let cout := edgePoint d k
  let rin := D₀.incomingCut (previous k)
  let rout := D₀.outgoingCut k
  have hrin : rin ∈ Ioo (0 : ℝ) 1 :=
    ⟨(D₀.sectionPosition_mem _).1.trans (D₀.incomingCut_mem _).1,
      (D₀.incomingCut_mem _).2⟩
  have hrout : rout ∈ Ioo (0 : ℝ) 1 :=
    ⟨(D₀.outgoingCut_mem _).1,
      (D₀.outgoingCut_mem _).2.trans (D₀.sectionPosition_mem _).2⟩
  have hc (e : Edge s) : ContinuousOn (edgePoint d e) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.continuousAt.comp
      (d.labeling.geometry.edge_smooth e t ht).continuousAt).continuousWithinAt
  have hCin : IsCompact (cin '' Icc 0 rin) :=
    isCompact_Icc.image_of_continuousOn ((hc _).mono (Icc_subset_Icc le_rfl hrin.2.le))
  have hCout : IsCompact (cout '' Icc rout 1) :=
    isCompact_Icc.image_of_continuousOn ((hc _).mono (Icc_subset_Icc hrout.1.le le_rfl))
  have hInEnd : cin 1 = vertexPoint d k := by
    simp only [cin, edgePoint, vertexPoint, d.labeling.geometry.edge_finish, next_previous]
  have hOutEnd : cout 0 = vertexPoint d k := by
    simp only [cout, edgePoint, vertexPoint, d.labeling.geometry.edge_start]
  have hinj (e : Edge s) : InjOn (edgePoint d e) (Icc (0 : ℝ) 1) := by
    intro x hx y hy h
    exact d.labeling.geometry.edge_injective e hx hy
      ((finTwoArrowEquiv ℝ).symm.injective h)
  have hnIn : vertexPoint d k ∉ cin '' Icc 0 rin := by
    rintro ⟨t, ht, heq⟩
    have ht1 : t = 1 := hinj (previous k) ⟨ht.1, ht.2.trans hrin.2.le⟩
      (by constructor <;> norm_num) (heq.trans hInEnd.symm)
    linarith [ht.2, hrin.2]
  have hnOut : vertexPoint d k ∉ cout '' Icc rout 1 := by
    rintro ⟨t, ht, heq⟩
    have ht0 : t = 0 := hinj k ⟨hrout.1.le.trans ht.1, ht.2⟩
      (by constructor <;> norm_num) (heq.trans hOutEnd.symm)
    linarith [ht.1, hrout.1]
  obtain ⟨_, h0, _, hr, _, hsource, _⟩ := C.valid
  have hsrc0 : (0 : ℝ × ℝ) ∈ (C.H 0).source := by
    apply (hsource 0 h0).1
    change (-C.radius < 0 ∧ 0 < C.radius) ∧ (-C.radius < 0 ∧ 0 < C.radius)
    exact ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
  have hfin : ContinuousAt (fun x : ℝ ↦ C.H 0 (εin * x, 0)) 0 := by
    have haxis : ContinuousAt (fun x : ℝ ↦ (εin * x, (0 : ℝ))) 0 := by fun_prop
    exact ((C.H 0).continuousAt (by simpa only [mul_zero,
      show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl] using hsrc0)).comp haxis
  have hfout : ContinuousAt (fun y : ℝ ↦ C.H 0 (0, εout * y)) 0 := by
    have haxis : ContinuousAt (fun y : ℝ ↦ ((0 : ℝ), εout * y)) 0 := by fun_prop
    exact ((C.H 0).continuousAt (by simpa only [mul_zero,
      show ((0 : ℝ), (0 : ℝ)) = (0 : ℝ × ℝ) from rfl] using hsrc0)).comp haxis
  have havoidIn : ∀ᶠ x : ℝ in 𝓝 0, C.H 0 (εin * x, 0) ∉ cin '' Icc 0 rin := by
    have hmem : C.H 0 (εin * 0, 0) ∈ (cin '' Icc 0 rin)ᶜ := by
      simpa only [mem_compl_iff, mul_zero,
        show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0).2]
        using hnIn
    exact hfin.tendsto.eventually (hCin.isClosed.isOpen_compl.mem_nhds hmem)
  have havoidOut : ∀ᶠ y : ℝ in 𝓝 0, C.H 0 (0, εout * y) ∉ cout '' Icc rout 1 := by
    have hmem : C.H 0 (0, εout * 0) ∈ (cout '' Icc rout 1)ᶜ := by
      simpa only [mem_compl_iff, mul_zero,
        show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, (hsource 0 h0).2]
        using hnOut
    exact hfout.tendsto.eventually (hCout.isClosed.isOpen_compl.mem_nhds hmem)
  obtain ⟨δ, hδ, hδsub⟩ := Metric.mem_nhds_iff.mp (havoidIn.and havoidOut)
  have hsmall {x : ℝ} (hx : 0 < x) (hxδ : x ≤ δ / 2) : x ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx]
    linarith
  refine ⟨εin, εout, min a (δ / 2), min b (δ / 2), hεin, hεout,
    lt_min ha (by positivity), (min_le_left _ _).trans_lt har,
    lt_min hb (by positivity), (min_le_left _ _).trans_lt hbr, ?_, ?_⟩
  · intro x hx
    obtain ⟨r, hr, heq⟩ := hin x ⟨hx.1, hx.2.trans (min_le_left _ _)⟩
    refine ⟨r, ⟨?_, hr.2⟩, heq⟩
    by_contra hn
    exact (hδsub (hsmall hx.1 (hx.2.trans (min_le_right _ _)))).1
      ⟨r, ⟨hr.1.le, le_of_not_gt hn⟩, heq⟩
  · intro y hy
    obtain ⟨r, hr, heq⟩ := hout y ⟨hy.1, hy.2.trans (min_le_left _ _)⟩
    refine ⟨r, ⟨hr.1, ?_⟩, heq⟩
    by_contra hn
    exact (hδsub (hsmall hy.1 (hy.2.trans (min_le_right _ _)))).2
      ⟨r, ⟨le_of_not_gt hn, hr.2.le⟩, heq⟩

end Hilbert16.HostCyclicPassage
