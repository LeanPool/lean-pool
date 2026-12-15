/-
Copyright (c) 2026 Jihao Liu, Chaoyang Qin, and Xiaoming Sun. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jihao Liu, Chaoyang Qin, Xiaoming Sun
-/

/- Adapted for Lean Pool from AscendFoam/hilbert16-power-lower-bound-lean,
commit 45c42d03ac134216ecc9f448831e73edfd129331. -/

module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import LeanPool.Hilbert16.Proof.Geometry.HostChartCoordinatePassage

/-! # Chart Passage Physical -/

@[expose] public section

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Hilbert16.HostCyclicPassage
open HostSourceFamily HostSectionGaps

/-- A coordinate passage gives an actual original-field trajectory avoiding the vertex,
including both endpoints. Source: §2.4, lines 265–274. DAG: G11_ChartPassagePhysical.
Proof: pre-exit positivity and the exit identity put the entire closed path inside the
chart square. Apply the chain rule and exact conjugacy. Chart injectivity and positive
first coordinate exclude the origin, hence the vertex. -/
theorem HostNominalSaddleChartData.IsCoordinatePassage.physical
    {s : ℕ} {d : HostSourceFamily.Data s} {T : ℝ} {D₀ : HostSectionGaps.Data d T}
    {k : Edge s} {C : HostNominalSaddleChartData D₀ k} {p : Parameters s}
    {u v t z S : ℝ} {path : ℝ → ℝ × ℝ}
    (h : C.IsCoordinatePassage p u v t z S path) (hp : p ∈ C.W)
    (hu : u < C.radius) (hv : v < C.radius) :
    IsIntegralCurveOn (fun r ↦ C.H p (path r)) (fun _ ↦ parameterField d T p) (Icc 0 S) ∧
      (∀ r ∈ Icc 0 S, C.H p (path r) ≠ vertexPoint d k) := by
  obtain ⟨hW, _, _, hr, _, hsource, hH, _, _, _, hconj, _⟩ := C.valid
  obtain ⟨hS, hstart, hend, hz, hzu, hbefore, hode⟩ := h
  have hmem (r : ℝ) (hrS : r ∈ Icc 0 S) :
      path r ∈ Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius ∧
        0 < (path r).1 := by
    rcases hrS.2.eq_or_lt with he | he
    · subst r
      rw [hend]
      exact ⟨⟨⟨(neg_lt_zero.mpr hr).trans hz, hzu.trans hu⟩,
        ⟨by linarith [hbefore 0 ⟨le_rfl, hS⟩], hv⟩⟩, hz⟩
    · obtain ⟨h₁, h₂, h₃, h₄⟩ := hbefore r ⟨hrS.1, he⟩
      exact ⟨⟨⟨(neg_lt_zero.mpr hr).trans h₁, h₂.trans_lt hu⟩,
        ⟨(neg_lt_zero.mpr hr).trans h₃, h₄.trans hv⟩⟩, h₁⟩
  constructor
  · intro r hrS
    have hdiff := (hH.contDiffAt
      ((hW.prod (isOpen_Ioo.prod isOpen_Ioo)).mem_nhds ⟨hp, (hmem r hrS).1⟩)).comp
        (path r) (contDiffAt_const.prodMk contDiffAt_id)
    change ContDiffAt ℝ ∞ (C.H p) (path r) at hdiff
    have hh := (hdiff.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r
      (hode r hrS)
    rw [(hconj p hp).2 (path r) (hmem r hrS).1 |>.2.2] at hh
    exact hh.hasDerivWithinAt
  · intro r hrS heq
    have h0 : (0 : ℝ × ℝ) ∈ Ioo (-C.radius) C.radius ×ˢ Ioo (-C.radius) C.radius :=
      ⟨⟨neg_lt_zero.mpr hr, hr⟩, ⟨neg_lt_zero.mpr hr, hr⟩⟩
    have hz0 := (C.H p).injOn ((hsource p hp).1 (hmem r hrS).1)
      ((hsource p hp).1 h0) (heq.trans (hsource p hp).2.symm)
    have : (path r).1 = 0 := congrArg Prod.fst hz0
    linarith [(hmem r hrS).2]

end Hilbert16.HostCyclicPassage
