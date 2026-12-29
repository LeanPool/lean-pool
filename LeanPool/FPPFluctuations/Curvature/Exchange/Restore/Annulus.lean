/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Exchange.YDefs.Frame
public import LeanPool.FPPFluctuations.Curvature.Exchange.Restore.Transport
import LeanPool.FPPFluctuations.Curvature.Exchange.Upper.Midpoints
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Edges between the row and hole cuts use the original sample of the exchanged box. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set CurvatureVariance.Infra.FPP

private theorem restore_coordShift_add (a b : Vertex 1) (c : RCoord) :
    coordShift b (coordShift a c) = coordShift (a + b) c := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change Sym2.map (fun x : Vertex 1 => x + b) (Sym2.map (fun x : Vertex 1 => x + a) c.2.val) =
      Sym2.map (fun x : Vertex 1 => x + (a + b)) c.2.val
    rw [Sym2.map_map]
    congr 1
    funext x
    exact add_assoc x a b

private theorem restore_coordShift_zero (c : RCoord) : coordShift 0 c = c := by
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    change Sym2.map (fun x : Vertex 1 => x + 0) c.2.val = c.2.val
    simp only [add_zero, Sym2.map_id', id]

private theorem restore_siteShift_between (L d : ℕ) (o ō : Site) (e f : Bool) :
    siteShift L d (pairSite o ō e) (pairSite o ō f) =
      (if f then siteShift L d o ō else 0) - (if e then siteShift L d o ō else 0) := by
  cases e <;> cases f <;>
    ext i <;> simp [siteShift, pairSite, vtx, sub_mul, neg_sub]

/-- At every aligned pair of coordinates belonging to the swap box but outside the hole, the
old completed assignment reads the original sample (f). -/
theorem restore_assignment_read_original {C H : Set RCoord} (L d : ℕ) (o ō : Site)
    (e f : Bool) (z ζ : PairSample) (c : RCoord)
    (hC : (e, c) ∈ pairRegion C (siteShift L d o ō))
    (hH : (e, c) ∉ pairRegion H (siteShift L d o ō)) :
    assignment C (siteShift L d o ō) e f (completion H (siteShift L d o ō) z ζ) c =
      sampleOf f z (coordShift (siteShift L d (pairSite o ō e) (pairSite o ō f)) c) := by
  let a := siteShift L d o ō
  obtain ⟨c₀, rfl⟩ : ∃ c₀ : RCoord, (if e then coordShift a c₀ else c₀) = c := by
    cases e with
    | false => exact ⟨c, rfl⟩
    | true => exact (coordShift a).surjective c
  have hc : c₀ ∈ C := by cases e <;> simpa [pairRegion, a] using hC
  have hh : c₀ ∉ H := by cases e <;> simpa [pairRegion, a] using hH
  have hf : (false, c₀) ∉ pairRegion H a := by simpa [pairRegion] using hh
  have ht : (true, coordShift a c₀) ∉ pairRegion H a := by simpa [pairRegion] using hh
  have hfc := refill_apply_of_notMem z ζ hf
  have htc := refill_apply_of_notMem z ζ ht
  change completion H a z ζ (false, c₀) = z (false, c₀) at hfc
  change completion H a z ζ (true, coordShift a c₀) = z (true, coordShift a c₀) at htc
  rw [restore_siteShift_between]
  change assignment C a e f (completion H a z ζ) (if e then coordShift a c₀ else c₀) =
    sampleOf f z (coordShift ((if f then a else 0) - (if e then a else 0))
      (if e then coordShift a c₀ else c₀))
  cases e <;> cases f <;> simp only [Bool.false_eq_true, ite_false, ite_true, sub_zero, zero_sub,
    sub_self, restore_coordShift_zero, restore_coordShift_add, add_neg_cancel, add_zero]
  · exact hfc
  · change completion H a z ζ (regionSwapFun C a (false, c₀)) = z (true, coordShift a c₀)
    simpa [regionSwapFun, hc] using htc
  · change completion H a z ζ (regionSwapFun C a (true, coordShift a c₀)) = z (false, c₀)
    simpa [regionSwapFun, hc] using hfc
  · exact htc

private theorem restore_midpoint_height_bound (t : ℝ) (o : Vertex 1) (x : Edge 1) {M : ℝ}
    (h : ∀ v ∈ (x : Sym2 (Vertex 1)), |lineOffset t 0 (v - o)| ≤ M) :
    |relHeight t o (edgeMidpoint x)| ≤ M := by
  obtain ⟨x, hx⟩ := x
  induction x using Sym2.ind with
  | mk u v =>
    have hu := h u (Sym2.mem_mk_left _ _)
    have hv := h v (Sym2.mem_mk_right _ _)
    have he : relHeight t o (edgeMidpoint ⟨s(u, v), hx⟩) =
        (lineOffset t 0 (u - o) + lineOffset t 0 (v - o)) / 2 := by
      change (((u.2 0 + v.2 0 : ℤ) : ℝ) / 2 - o.2 0) -
        t * (((u.1 + v.1 : ℤ) : ℝ) / 2 - o.1) =
        ((↑(u.2 0 - o.2 0 : ℤ) - 0 - t * ↑(u.1 - o.1 : ℤ)) +
          (↑(v.2 0 - o.2 0 : ℤ) - 0 - t * ↑(v.1 - o.1 : ℤ))) / 2
      push_cast
      ring
    rw [he, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact (div_le_iff₀ (by norm_num)).2
      ((abs_add_le ..).trans (by linarith only [hu, hv]))

/-- A retained walk confined in height and lying entirely on either side of the hole traverses
coordinates inside the swap box and outside the hole. -/
theorem restore_annulus_dart (t r W h D : ℝ) (L d : ℕ) (hL : 1 ≤ L) (o ō : Site)
    (e : Bool) {a b : ℤ} {u v : Vertex 1} (p : (latticeGraph 1).Walk u v)
    (hp : IsLayeredWalk L a b p)
    (ha : ((siteVertex L d (pairSite o ō e)).1 : ℝ) - r ≤ ((a * L : ℤ) : ℝ))
    (hb : ((b * L : ℤ) : ℝ) ≤ ((siteVertex L d (pairSite o ō e)).1 : ℝ) + r)
    (hside : ((b * L : ℤ) : ℝ) ≤ ((siteVertex L d (pairSite o ō e)).1 : ℝ) - h * r ∨
      ((siteVertex L d (pairSite o ō e)).1 : ℝ) + h * r ≤ ((a * L : ℤ) : ℝ))
    (hheight : ∀ x ∈ p.support, |lineOffset t 0 (x - siteVertex L d (pairSite o ō e))| ≤ D * W)
    (dart : (latticeGraph 1).Dart) (hd : dart ∈ p.darts) :
    let x : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
    (e, (WeightKind.primary, x)) ∈
        pairRegion (scaledBox t r W 1 D (siteVertex L d o)) (siteShift L d o ō) ∧
      (e, (WeightKind.primary, x)) ∉
        pairRegion (scaledBox t r W h D (siteVertex L d o)) (siteShift L d o ō) := by
  dsimp only
  let x : Edge 1 := ⟨dart.edge, dart.edge_mem⟩
  let i := layerOf L x
  have hi : a ≤ i ∧ i < b := (hp.1 dart hd).2
  obtain ⟨hm₀, hm₁⟩ := upper_layer_midpoint_strict hL i x ⟨(hp.1 dart hd).1, rfl⟩
  have hL₀ : (0 : ℤ) ≤ L := Int.natCast_nonneg L
  have ha' : ((a * L : ℤ) : ℝ) ≤ ((i * L : ℤ) : ℝ) := by
    exact_mod_cast mul_le_mul_of_nonneg_right hi.1 hL₀
  have hb' : (((i + 1) * L : ℤ) : ℝ) ≤ ((b * L : ℤ) : ℝ) := by
    exact_mod_cast mul_le_mul_of_nonneg_right (show i + 1 ≤ b by omega) hL₀
  rw [upper_pairRegion_scaledBox_iff, upper_pairRegion_scaledBox_iff]
  constructor
  · refine ⟨?_, ?_⟩
    · rw [one_mul, abs_le]
      exact ⟨by linarith only [ha, ha', hm₀], by linarith only [hb, hb', hm₁]⟩
    · apply restore_midpoint_height_bound
      intro v hv
      apply hheight
      exact Walk.mem_support_of_mem_edges (p := p) (e := dart.edge)
        (by rw [Walk.edges_eq_map_darts]; exact List.mem_map_of_mem hd) hv
  · intro hm
    have hc := abs_le.mp hm.1
    rcases hside with hleft | hright
    · linarith only [hm₁, hb', hleft, hc.1]
    · linarith only [hm₀, ha', hright, hc.2]

/-- Translation of a retained portion preserves its cost when the changed field agrees with the
old completed assignment along that portion. -/
theorem restore_annulus_cost_eq (μ : PtNorm 1) (t : ℝ) {L d : ℕ} {a b y w : ℤ}
    (o ō : Site) (e f : Bool) (C H : Set RCoord) (z z' ζ : PairSample)
    (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hregion : ∀ x ∈ p.darts,
      (e, (WeightKind.primary, (⟨x.edge, x.edge_mem⟩ : Edge 1))) ∈ pairRegion C (siteShift L d o ō)
      ∧
      (e, (WeightKind.primary, (⟨x.edge, x.edge_mem⟩ : Edge 1))) ∉ pairRegion H (siteShift L d o ō))
    (hagree : ∀ x ∈ p.darts,
      primaryField (assignment C (siteShift L d o ō) e f (completion H (siteShift L d o ō) z' ζ))
          ⟨x.edge, x.edge_mem⟩ =
      primaryField (assignment C (siteShift L d o ō) e f (completion H (siteShift L d o ō) z ζ))
          ⟨x.edge, x.edge_mem⟩) :
    let oe := pairSite o ō e
    let of := pairSite o ō f
    let aShift := siteShift L d o ō
    kernelCost μ t (primaryField (sampleOf f z))
      (restoreShiftWalk ((of.1 : ℤ) - oe.1) ((of.2 - oe.2) * d) p) =
      kernelCost μ t (primaryField (assignment C aShift e f (completion H aShift z' ζ))) p := by
  dsimp only
  rw [restore_kernelCost_shiftWalk]
  unfold kernelCost
  congr 2
  apply walkCost_congr
  intro x hx
  rw [Walk.edges_eq_map_darts] at hx
  obtain ⟨dart, hd, he⟩ := List.mem_map.mp hx
  have hx' : (⟨dart.edge, dart.edge_mem⟩ : Edge 1) = x := Subtype.ext he
  subst x
  rw [hagree dart hd]
  exact (restore_assignment_read_original L d o ō e f z ζ _ (hregion dart hd).1
    (hregion dart hd).2).symm

end FPPCurvature
