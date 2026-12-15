/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.LayeredBox.Pieces
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.CutCosts
import LeanPool.FPPFluctuations.Curvature.Stability.Box.Pieces

/-! End connections from compact cut costs and a:control (pl:2809, 4117). -/

public section

open MeasureTheory Set SimpleGraph
open scoped ENNReal NNReal

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A rounded anchor on the reference line at a cut. -/
@[expose] noncomputable def layeredBoxAnchor (t h : ℝ) (L : ℕ) (i : ℤ) : Vertex 1 :=
  cutSite L i (round (t * ((i * (L : ℤ) : ℤ) : ℝ) + h))

theorem layeredBoxAnchor_offset (t h : ℝ) (L : ℕ) (i : ℤ) :
    |lineOffset t h (layeredBoxAnchor t h L i)| ≤ 1 / 2 :=
  boxAnchor_offset t h (i * L)

theorem layeredBox_in_compact_square {μ : PtNorm 1} {t h r D W : ℝ} {L : ℕ} {a : ℤ}
    (hW : 0 < scaleW μ r t) (hDr : 0 < r)
    (hwidth : W + 1 / 2 ≤ D * scaleW μ r t) {x : Vertex 1}
    (htime : |((x.1 - a * (L : ℤ) : ℤ) : ℝ)| ≤ D * r)
    (hx : |lineOffset t h x| ≤ W) :
    |scaledU (layeredBoxAnchor t h L a) r x| ≤ D ∧
      |scaledY μ t (layeredBoxAnchor t h L a) r x| ≤ D := by
  constructor
  · rw [scaledU, abs_div, abs_of_pos hDr]
    exact (div_le_iff₀ hDr).mpr htime
  · rw [scaledY, abs_div, abs_of_pos hW]
    apply (div_le_iff₀ hW).mpr
    have hoff : lineOffset t 0 (x - layeredBoxAnchor t h L a) =
        lineOffset t h x - lineOffset t h (layeredBoxAnchor t h L a) := by
      simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, sub_zero]
      ring
    rw [hoff]
    exact (abs_sub _ _).trans ((add_le_add hx (layeredBoxAnchor_offset t h L a)).trans hwidth)

private theorem layeredBox_cutSite_recover (L : ℕ) (i : ℤ) (x : Vertex 1)
    (hx : x.1 = i * L) : cutSite L i (x.2 0) = x := by
  apply Prod.ext
  · exact hx.symm
  · funext j
    rw [Subsingleton.elim j 0]
    rfl

/-- A good compactness event supplies simultaneous end connections. Visit control
confines the approximate minimizers with the enlarged cost budget. -/
theorem layeredBox_end_mass {P : Measure (Config 1)} [IsProbabilityMeasure P]
    {μ : PtNorm 1} {t h r width W D CB C H : ℝ} {L l : ℕ} {i j : ℤ}
    (hL : 1 ≤ L) (hDr : 0 < r) (hQr : 0 < scaleR μ r t) (hD : 0 < D)
    (hij : i ≤ j) (hlen : ((j - i : ℤ) : ℝ) * L ≤ l)
    (horizon : ((j - i : ℤ) : ℝ) * L ≤ D * r)
    (hwidth : W + 1 / 2 ≤ D * scaleW μ r t)
    (hQ : (CB + 1) * scaleR μ r t ≤ H * scaleR μ l t) (hW : W ≤ H * scaleW μ l t)
    (hw : C * H * scaleW μ l t ≤ width)
    (A : Set (Config 1)) (hA : P Aᶜ ≤ ENNReal.ofReal (1 / 4))
    (hControl : P (visitControlEvent μ t h (i * L) l 2 H C)ᶜ ≤ ENNReal.ofReal (1 / 4))
    (hCut : ∀ ω ∈ A, ∀ y w : ℤ,
      |scaledU (layeredBoxAnchor t h L i) r (cutSite L i y)| ≤ D →
      |scaledY μ t (layeredBoxAnchor t h L i) r (cutSite L i y)| ≤ D →
      |scaledU (layeredBoxAnchor t h L i) r (cutSite L j w)| ≤ D →
      |scaledY μ t (layeredBoxAnchor t h L i) r (cutSite L j w)| ≤ D →
      ∃ S : ℝ, cutReduced μ t L ω i j y w = (S : EReal) ∧ |S| ≤ CB * scaleR μ r t)
    (pairs : Vertex 1 → Vertex 1 → Prop)
    (hpair : ∀ x y, pairs x y →
      x.1 = i * L ∧ y.1 = j * L ∧ |lineOffset t h x| ≤ W ∧ |lineOffset t h y| ≤ W) :
    ENNReal.ofReal (1 / 2) ≤ P (layeredBoxPieceEvent μ t h L i j width
      ((CB + 1) * scaleR μ r t) pairs) := by
  have hmass : ENNReal.ofReal (3 / 4) ≤ P A := by
    have ht := (measure_univ_le_add_compl (μ := P) A).trans (add_le_add le_rfl hA)
    rw [measure_univ, show (1 : ℝ≥0∞) = ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num] at ht
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp ht
  refine box_measure_subtract P A (visitControlEvent μ t h (i * L) l 2 H C)ᶜ _
    (c := 1 / 2) (δ := 1 / 4) (by norm_num) (by norm_num) ?_ hControl ?_
  · rwa [show (1 / 2 : ℝ) + 1 / 4 = 3 / 4 by norm_num]
  intro ω hω x y hxy
  obtain ⟨hxcol, hycol, hx, hy⟩ := hpair x y hxy
  rw [← layeredBox_cutSite_recover L i x hxcol] at hx ⊢
  rw [← layeredBox_cutSite_recover L j y hycol] at hy ⊢
  have hWr : 0 < scaleW μ r t := sq_pos_of_pos hQr
  have hxSq := layeredBox_in_compact_square (L := L) (a := i) hWr hDr hwidth
    (x := cutSite L i (x.2 0)) (by
      change |((i * (L : ℤ) - i * L : ℤ) : ℝ)| ≤ D * r
      simp only [sub_self, Int.cast_zero, abs_zero]
      positivity) hx
  have hySq := layeredBox_in_compact_square (L := L) (a := i) hWr hDr hwidth (x := cutSite L j (y.2
  0)) (by
    change |((j * (L : ℤ) - i * L : ℤ) : ℝ)| ≤ _
    rw [← sub_mul]
    have hn : 0 ≤ (j - i) * (L : ℤ) := mul_nonneg (sub_nonneg.mpr hij) (Int.natCast_nonneg L)
    rw [abs_of_nonneg (by exact_mod_cast hn)]
    simpa only [Int.cast_mul, Int.cast_natCast] using horizon) hy
  obtain ⟨S, hS, hSbound⟩ := hCut ω hω.1 _ _ hxSq.1 hxSq.2 hySq.1 hySq.2
  obtain ⟨π, hπ, hc⟩ := compact_exists_walk_lt_cutReduced_add μ t ω hS hQr
  have hc' : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤ (CB + 1) * scaleR μ r t := by
    linarith only [hc, (le_abs_self S).trans hSbound]
  have hctl : ω ∈ visitControlEvent μ t h (i * L) l 2 H C := of_not_not hω.2
  have hjlo : i * (L : ℤ) ≤ j * L :=
    mul_le_mul_of_nonneg_right hij (Int.natCast_nonneg L)
  have hjhi : j * (L : ℤ) ≤ i * L + l := by
    have he : (((j - i) * (L : ℤ) : ℤ) : ℝ) ≤ l := by simpa using hlen
    exact le_of_sub_nonpos (by
      have hh : (j - i) * (L : ℤ) ≤ (l : ℤ) := by exact_mod_cast he
      rw [sub_mul] at hh
      omega)
  have hcontrol := hctl _ _ π le_rfl (by change i * (L : ℤ) ≤ i * L + l; omega) hjlo hjhi
    (hx.trans hW) (hy.trans hW)
    (hc'.trans hQ)
  have hs := box_strip_support (layeredBox_strip_of_layered hL hπ)
    (show InStrip (i * L) (j * L) (cutSite L i (x.2 0)) from ⟨le_rfl, hjlo⟩)
  exact ⟨π, hπ, hc', fun z hz => (hcontrol.1 z hz (hs z hz).1 ((hs z hz).2.trans hjhi)).trans hw⟩

end FPPCurvature
