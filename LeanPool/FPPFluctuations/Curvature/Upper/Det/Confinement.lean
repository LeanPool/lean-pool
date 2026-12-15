/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Upper.Det.Window
public import LeanPool.FPPFluctuations.Curvature.Upper.Local.Defs
import LeanPool.FPPFluctuations.Curvature.Upper.Local.Visits
import LeanPool.FPPFluctuations.Curvature.Upper.Tight.Kernel
import LeanPool.FPPFluctuations.Curvature.Upper.Zero.Minimum
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPLimitShape.CurvatureVariance.Infra.FPP.Walks

/-! A shortfall bound confines a minimizing walk to the transverse window (pl:1052–1053, 1172). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set
open scoped ENNReal

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem upper_det_transverse_eq (b : UpperZeroFrame) (n : ℝ)
    (hn : 0 < n) (q : Vertex 1) :
    upperAdaptedY b.chart n b.slope b.width q = b.transverse q := by
  unfold upperAdaptedY upperAdaptedR UpperZeroFrame.transverse UpperZeroFrame.gridWidth corColumn
  push_cast
  congr 2
  field_simp [hn.ne']

private theorem upper_det_support_in_strip {k N : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hu : corInStrip k 0 N u)
    (hp : corWalkIn (corStripEdges k 0 N) p) {x : Vertex 1} (hx : x ∈ p.support) :
    corInStrip k 0 N x := by
  induction p with
  | nil => exact (Walk.mem_support_nil_iff.mp hx) ▸ hu
  | @cons u v w h p ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · have he := hp ⟨(u, v), h⟩ (by simp)
      exact ih (he.1 v (Sym2.mem_mk_right _ _)) (fun d hd => hp d (by simp [hd])) hx

theorem upper_det_window_eq_of_shortfall (b : UpperZeroFrame) (μ : PtNorm 1)
    (n C ε H J A D : ℝ) (hn : 0 < n) (hΛ : 0 < 1 + (b.chart : ℝ) * b.slope)
    (hQ : 0 < b.Q) (hH : 0 ≤ H) (hε : 0 ≤ ε) (hC : ε < C)
    (hN : (b.length : ℝ) / ((1 + (b.chart : ℝ) * b.slope) * n) ≤ H)
    (φ : Fin 2 → ℝ → ℝ) (z : Plane) (ω : Config 1)
    (hfin : upperLocalShortfall μ b.chart n b.slope b.Q b.width b.secant C ε H 0 ω < ⊤)
    (hJ : (upperLocalShortfall μ b.chart n b.slope b.Q b.width b.secant C ε H 0 ω).toReal ≤ J)
    (i k : ℤ) (hi : |b.startHeight i| ≤ A) (hk : |b.endHeight k| ≤ A)
    (hmin : b.penaltyPair μ φ ω z i k = b.penalized μ φ ω z)
    (γ : (latticeGraph 1).Walk (corVtx b.chart 0 i) (corVtx b.chart b.length k))
    (hγ : corWalkIn (corStripEdges b.chart 0 b.length) γ)
    (hgeo : (walkCost ω γ : ℝ≥0∞) = corTime b.chart 0 b.length ω
      (corVtx b.chart 0 i) (corVtx b.chart b.length k))
    (hD : ((walkCost ω γ : ℝ) -
      upperForm μ b.slope b.secant (point (corVtx b.chart b.length k - corVtx b.chart 0 i))) / b.Q
        ≤ D)
    (L : ℝ) (hL : (D + 2 * (C + ε) * A + 2 * J) / (2 * (C - ε)) ≤ L) :
    b.windowCost μ φ z L ω = b.penalized μ φ ω z := by
  let u := corVtx b.chart 0 i
  let v := corVtx b.chart b.length k
  have hR (q : Vertex 1) : upperAdaptedR b.chart n b.slope q =
      (corColumn b.chart q : ℝ) / ((1 + (b.chart : ℝ) * b.slope) * n) := by
    unfold upperAdaptedR corColumn
    push_cast
    rfl
  have hu : upperAdaptedR b.chart n b.slope u = 0 := by
    simp only [u, upper_tight_face_R, Int.cast_zero, zero_div]
  have hv : upperAdaptedR b.chart n b.slope v =
      (b.length : ℝ) / ((1 + (b.chart : ℝ) * b.slope) * n) := by
    simp only [v, upper_tight_face_R, Int.cast_natCast]
  have huY : upperAdaptedY b.chart n b.slope b.width u = b.startHeight i := by
    simp only [u, upper_tight_face_Y b.chart hn.ne' hΛ.ne', Int.cast_zero, mul_zero,
      zero_div, sub_zero, UpperZeroFrame.startHeight, UpperZeroFrame.gridWidth]
  have hvY : upperAdaptedY b.chart n b.slope b.width v = b.endHeight k := by
    simp only [v, upper_tight_face_Y b.chart hn.ne' hΛ.ne', Int.cast_natCast,
      UpperZeroFrame.endHeight, UpperZeroFrame.offset, UpperZeroFrame.gridWidth]
  apply upper_det_windowCost_eq b μ φ z L ω i k hQ hmin γ _ hgeo
  intro d hd
  refine ⟨hγ d hd, fun q hqd => ?_⟩
  have hq : q ∈ γ.support := by
    rcases Sym2.mem_iff.mp hqd with rfl | rfl
    · exact γ.dart_fst_mem_support_of_mem_darts hd
    · exact γ.dart_snd_mem_support_of_mem_darts hd
  have hstrip := upper_det_support_in_strip γ (by simp [corInStrip]) hγ hq
  have hr₁ : upperAdaptedR b.chart n b.slope u ≤ upperAdaptedR b.chart n b.slope q := by
    rw [hu, hR]
    exact div_nonneg (by exact_mod_cast hstrip.1) (mul_pos hΛ hn).le
  have hr₂ : upperAdaptedR b.chart n b.slope q ≤ upperAdaptedR b.chart n b.slope v := by
    rw [hR, hv]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hstrip.2) (mul_pos hΛ hn).le
  dsimp only [u, v] at hu hv huY hvY
  have hs := upper_local_visit_bound μ b.chart n b.slope b.Q b.width b.secant C ε H 0 ω
    γ hq hQ (hε.trans hC.le)
    (by simpa only [sub_zero, hu] using neg_nonpos.mpr hH)
    (by simpa only [sub_zero] using hr₁) (by simpa only [sub_zero] using hr₂)
    (by simpa only [sub_zero, hv] using hN) hfin
  simp only [sub_zero, huY, hvY, upper_det_transverse_eq b n hn q] at hs
  have hend := mul_le_mul_of_nonneg_left (add_le_add hi hk) (by linarith only [hε, hC] : 0 ≤ C + ε)
  have hc : 0 < 2 * (C - ε) := by positivity
  change |b.transverse q| ≤ L
  apply le_trans _ hL
  apply (le_div_iff₀ hc).mpr
  linarith only [hs, hD, hend, hJ, show (C + ε) * (A + A) = 2 * (C + ε) * A by ring]

end FPPCurvature
