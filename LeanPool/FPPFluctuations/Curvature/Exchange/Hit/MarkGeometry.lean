/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkIndices
public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.Bands
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.FarCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.MarkBounds
import LeanPool.FPPFluctuations.Curvature.Exchange.Hit.ProjectionCuts
import LeanPool.FPPFluctuations.Curvature.Exchange.Sep.Walks
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-! Geometry of all marked positions and their original witness attachment cuts. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

/-- All marked indices lie in the square that contains the four row bands and the marked
portion of the central slab, including both endpoints of a visiting dart. -/
theorem hit_marked_index_bounds {L d : ℕ} (μ : PtNorm 1) (t r D : ℝ) (o : Site) (s : ℕ)
    (hL : 1 ≤ L) (hr : 0 < r) (hs : r = 2 * s * L) (ht : |t| ≤ 1) (hW : 1 ≤ scaleW μ r t)
    (box : Fin 4 → Set (Vertex 1))
    (hbox : ∀ i, ∀ e ∈ edgesWithin L (box i),
      e ∈ layerBand L (rowCut L r o i) (rowCut L r o i + rowLayers L r i) ∧
        |relHeight t (siteVertex L d o) (edgeMidpoint e)| < (D - 1) * scaleW μ r t)
    {u v : Vertex 1} (p : (latticeGraph 1).Walk u v) (j : ℕ)
    (hm : hitMarkedIndex L box
      (fun x => |scaledU (siteVertex L d o) r x| ≤ 1 ∧ |scaledY μ t (siteVertex L d o) r x| ≤ D + 2)
      p j) :
    |scaledU (siteVertex L d o) r (p.getVert j)| ≤ 2 ∧
      |scaledY μ t (siteVertex L d o) r (p.getVert j)| ≤ D + 2 := by
  rcases hm.2 with hm | ⟨i, hi, hj, hm⟩
  · exact ⟨hm.1.trans (by norm_num), hm.2⟩
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨hstart, hend⟩ := hit_row_bands o s hLpos.ne' hs
  have hband (g : Fin 4) (e : Edge 1) (he : e ∈ edgesWithin L (box g)) :
      e ∈ layerBand L ((o.1 : ℤ) - 4 * (s : ℤ)) ((o.1 : ℤ) + 4 * (s : ℤ)) ∧
        |relHeight t (siteVertex L d o) (edgeMidpoint e)| < (D - 1) * scaleW μ r t := by
    obtain ⟨⟨hn, ha, hb⟩, hheight⟩ := hbox g e he
    rw [hstart] at ha
    rw [hend] at hb
    refine ⟨⟨hn, ?_, ?_⟩, hheight⟩
    · fin_cases g <;> norm_num at ha <;> omega
    · fin_cases g <;> norm_num at hb <;> omega
  have hx : p.getVert j ∈ (getElem p.darts i hi).edge := by
    rw [Walk.darts_getElem_eq_getVert]
    exact Sym2.mem_iff.mpr (hj.elim (fun h => Or.inl (congrArg p.getVert h))
      (fun h => Or.inr (congrArg p.getVert h)))
  apply hit_markedDart_bounds μ t r D L d o (4 * (s : ℤ)) hL hr _ ht hW box hband _ hm _ hx
  rw [hs]
  push_cast
  ring

/-- The layer copy of a bounded mark lies strictly between the two outer witness attachment
cuts. Both cuts are inside the original problem by the marked-radius site margins. -/
theorem hit_far_cut_order {L d m : ℕ} (o : Site) {r : ℝ} (s : ℕ)
    (hL : 0 < L) (hr : 0 < r) (hs : r = 2 * s * L) (hLr : (L : ℝ) / r ≤ 1 / 2)
    (hleft : 8 * r ≤ (o.1 : ℝ) * L) (hright : (o.1 : ℝ) * L + 8 * r ≤ (m : ℝ) * L)
    (v : Vertex 1) (i : ℤ) (hl : i * L ≤ v.1) (hu : v.1 ≤ (i + 1) * L)
    (hv : |scaledU (siteVertex L d o) r v| ≤ 2) :
    let a := scaledCut L r o (-3)
    let b := scaledCut L r o 3
    0 ≤ a ∧ a ≤ i ∧ i + 1 ≤ b ∧ b ≤ m := by
  intro a b
  have hLp : (0 : ℝ) < L := by exact_mod_cast hL
  obtain ⟨ha, hb⟩ := hit_far_cut_times (d := d) o s hr hLp.ne' hs 0
  rw [sep_scaledU_cutSite] at ha hb
  have ha' := (div_eq_iff hr.ne').mp ha
  have hb' := (div_eq_iff hr.ne').mp hb
  have hav := (sep_cut_in_problem hL o hr hleft hright (c := a)) (by rw [ha]; norm_num)
  have hbv := (sep_cut_in_problem hL o hr hleft hright (c := b)) (by rw [hb]; norm_num)
  have hsize := (div_le_iff₀ hr).mp hLr
  have hv' := hv
  rw [scaledU, Int.cast_sub, abs_div, abs_of_pos hr, div_le_iff₀ hr, abs_le] at hv'
  simp only [siteVertex, cutSite, vtx, Int.cast_mul, Int.cast_natCast] at hv'
  push_cast at ha' hb'
  have hl' : (i : ℝ) * L ≤ (v.1 : ℝ) := by exact_mod_cast hl
  have hu' : (v.1 : ℝ) ≤ ((i : ℝ) + 1) * L := by exact_mod_cast hu
  refine ⟨hav.1, ?_, ?_, hbv.2⟩
  · exact_mod_cast (le_of_mul_le_mul_right (by linarith only [hu', hv'.1, ha', hsize, hr])
      hLp : (a : ℝ) ≤ i)
  · exact_mod_cast (le_of_mul_le_mul_right (by linarith only [hl', hv'.2, hb', hsize, hr])
      hLp : (i : ℝ) + 1 ≤ b)

end FPPCurvature
