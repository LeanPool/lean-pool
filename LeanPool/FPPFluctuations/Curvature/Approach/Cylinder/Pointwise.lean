/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Compare
public import LeanPool.FPPFluctuations.Curvature.Stability.Control.Defs
public import LeanPool.FPPFluctuations.Curvature.Stability.Twin.Defs
import LeanPool.FPPFluctuations.Curvature.Approach.Cylinder.Walks
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.Cut
import LeanPool.FPPFluctuations.Curvature.Stability.Separate.Avoid
import Mathlib.Tactic.Linarith

/-! Locating the comparison and twin witnesses in the finite band covers. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph Set

variable {μ : PtNorm 1} {t : ℝ} {L m : ℕ} {κ : ℤ} {h : ℝ} {D : EReal} {φ : ℤ → ℤ → EReal}

theorem cylinder_band_piece {b : ℤ} {l : ℕ} (hL : 1 ≤ L)
    (hb : κ ≤ b) (hbm : b + l ≤ κ + m)
    (w : CylinderCandidate μ t L m κ h D φ) :
    ∃ (x y : Vertex 1) (p : (latticeGraph 1).Walk (cutSite L κ w.val.1) x)
      (q : (latticeGraph 1).Walk x y) (r : (latticeGraph 1).Walk y (cutSite L (κ + m) w.val.2.1)),
      w.val.2.2 = p.append (q.append r) ∧ IsLayeredWalk L b (b + l) q ∧
      IsBandCrossing (b * L) (l * L) q := by
  have hb' : b ≤ b + l := Int.le_add_of_nonneg_right (Int.natCast_nonneg l)
  obtain ⟨p, s, hs, _, hsl⟩ :=
      exists_append_walkCutHeight hL hb (hb'.trans hbm) w.val.2.2 w.property.1
  obtain ⟨q, r, hsr, hq, _⟩ := exists_append_walkCutHeight hL hb' hbm s hsl
  have happ : w.val.2.2 = p.append (q.append r) := hs.trans (congrArg (p.append ·) hsr)
  have hp : (p.append (q.append r)).IsPath := happ ▸ w.property.2.1
  exact ⟨_, _, p, q, r, happ, hq, cylinder_layered_bandCrossing hL hq
    hp.of_append_right.of_append_left rfl rfl (by rw [Nat.cast_mul, add_mul])⟩

private theorem cylinder_columns_in_band {a : ℤ} {s : ℕ} {x y : Vertex 1}
    {q : (latticeGraph 1).Walk x y} (hq : IsBandCrossing a s q) {z : Vertex 1} (hz : z ∈ q.support)
      :
    a ≤ z.1 ∧ z.1 ≤ a + s := by
  have hs : a ≤ a + s := Int.le_add_of_nonneg_right (Int.natCast_nonneg s)
  rcases hq.2.2.2 z hz with ⟨hl, hr⟩ | rfl | rfl
  · exact ⟨hl.le, hr.le⟩
  · exact ⟨hq.2.1.ge, hq.2.1.le.trans hs⟩
  · exact ⟨hs.trans hq.2.2.1.ge, hq.2.2.1.le⟩

private theorem cylinder_col_distance {a : ℤ} {s : ℕ} {x y : Vertex 1}
    (hx : a ≤ x.1 ∧ x.1 ≤ a + s) (hy : a ≤ y.1 ∧ y.1 ≤ a + s) :
    |((x.1 - y.1 : ℤ) : ℝ)| ≤ s := by
  apply abs_le.mpr
  have hh : -(s : ℤ) ≤ x.1 - y.1 ∧ x.1 - y.1 ≤ s := by omega
  exact ⟨by exact_mod_cast hh.1, by exact_mod_cast hh.2⟩

private theorem cylinder_offset_diff (t h h' : ℝ) (x y : Vertex 1) :
    lineOffset t h' x - lineOffset t h' y = lineOffset t h x - lineOffset t h y := by
  simp only [lineOffset]
  ring

theorem cylinder_same_column_offset (t h : ℝ) {x y : Vertex 1} (hxy : x.1 = y.1) :
    lineOffset t h x - lineOffset t h y = ((x.2 0 - y.2 0 : ℤ) : ℝ) := by
  simp only [lineOffset, hxy, Int.cast_sub]
  ring

private theorem cylinder_visit_control {H v C : ℝ} {M : ℕ} {ω : Config 1}
    (w : CylinderCandidate μ t L m κ h D φ)
    (hw : IsCylinderTestWalk μ t L m κ h D φ H v ω w.val.2.2)
    (hω : ω ∈ visitControlEvent μ t h (κ * L) (m * L) M H C) :
    let a : ℤ := κ * L
    let s := m * L
    (∀ (u v : Vertex 1) (p : (latticeGraph 1).Walk (cutSite L κ w.val.1) u)
      (q : (latticeGraph 1).Walk u v) (r : (latticeGraph 1).Walk v (cutSite L (κ + m) w.val.2.1)),
      w.val.2.2 = p.append (q.append r) →
      a ≤ u.1 → u.1 ≤ a + s → a ≤ v.1 → v.1 ≤ a + s →
      reducedCost μ t (deriv (slopeCost μ) t) ω q ≤ C * H * scaleR μ s t) ∧
    (∀ z ∈ w.val.2.2.support, ∀ z' ∈ w.val.2.2.support, a ≤ z.1 → z.1 ≤ a + s →
      a ≤ z'.1 → z'.1 ≤ a + s → |((z.1 - z'.1 : ℤ) : ℝ)| ≤ 2 * (s : ℝ) / M →
      |lineOffset t h z - lineOffset t h z'| ≤ C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * scaleW μ s t) :=
        by
  have he : (κ + m) * (L : ℤ) = κ * L + ((m * L : ℕ) : ℤ) := by rw [add_mul, Nat.cast_mul]
  have hl := Int.le_add_of_nonneg_right (a := κ * (L : ℤ)) (Int.natCast_nonneg (m * L))
  have hl' : κ * (L : ℤ) ≤ (cutSite L (κ + m) w.val.2.1).1 := by
    change κ * (L : ℤ) ≤ (κ + m) * L
    rw [he]
    exact hl
  exact (hω _ _ w.val.2.2 le_rfl hl hl' he.le
    (by simpa only [Nat.cast_mul] using (hw.2.2.2.2.2.1 _ w.val.2.2.start_mem_support).1)
    (by simpa only [Nat.cast_mul] using (hw.2.2.2.2.2.1 _ w.val.2.2.end_mem_support).1)
    (by simpa only [Nat.cast_mul] using hw.2.2.2.2.2.2)).2

private theorem cylinder_with_room {W H δ : ℝ} {D : EReal} (hW : 0 < W)
    {x y : ℝ} (hx : ((|x| : ℝ) : EReal) ≤ (D - ((H⁻¹ : ℝ) : EReal)) * (W : EReal))
    (hxy : |y| ≤ |x| + 21 * δ) (hδ : 21 * δ ≤ H⁻¹ * W) :
    ((|y| : ℝ) : EReal) ≤ D * (W : EReal) := by
  cases D
  · simp [EReal.bot_mul_coe_of_pos hW] at hx
  · rename_i e
    simp only [← EReal.coe_sub, ← EReal.coe_mul, EReal.coe_le_coe_iff] at hx ⊢
    linarith only [hx, hxy, hδ, show (e - H⁻¹) * W = e * W - H⁻¹ * W by ring]
  · rw [EReal.top_mul_coe_of_pos hW]
    exact le_top

/-- Under visit control a separated pair provides both the sparse-comparison witness
and a deterministic certificate that the comparison box is inside the cylinder. -/
theorem cylinder_band_of_separated {b : ℤ} {l M : ℕ} {H v C R d h' δ : ℝ} {ω : Config 1}
    (hL : 1 ≤ L) (hb : κ ≤ b) (hbm : b + l ≤ κ + m)
    (hW : 0 < scaleW μ (m * L) t) (hδ : 0 < δ)
    (hmod : C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * scaleW μ (m * L) t ≤ δ)
    (hlen : ((l * L : ℕ) : ℝ) ≤ 2 * ((m * L : ℕ) : ℝ) / M)
    (hR : R * scaleW μ (l * L : ℕ) t = 10 * δ)
    (hroom : 21 * δ ≤ H⁻¹ * scaleW μ (m * L) t)
    (hcost : C * H * scaleR μ (m * L) t ≤ R * scaleR μ (l * L : ℕ) t)
    (hd : v * scaleR μ (m * L) t ≤ d)
    (hφ : ∀ a b, φ a b ≠ ⊥)
    (w w' : CylinderCandidate μ t L m κ h D φ)
    (hw : IsCylinderTestWalk μ t L m κ h D φ H v ω w.val.2.2)
    (hw' : IsCylinderTestWalk μ t L m κ h D φ H v ω w'.val.2.2)
    (hω : ω ∈ visitControlEvent μ t h (κ * L) (m * L) M H C)
    (hmin : ∀ k : CylinderCandidate μ t L m κ h D φ,
      (cylinderValue μ t L m κ h D φ ω).toReal ≤ cylinderCandidateCost k ω)
    (hatt : ∃ k : CylinderCandidate μ t L m κ h D φ,
      (cylinderCandidateCost k ω : EReal) = cylinderValue μ t L m κ h D φ ω)
    {z z' : Vertex 1} (hz : z ∈ w.val.2.2.support) (hz' : z' ∈ w'.val.2.2.support)
    (hzz' : z.1 = z'.1) (hz₀ : b * L ≤ z.1) (hz₁ : z.1 ≤ (b + l) * L)
    (hcenter : |lineOffset t h' z| ≤ δ)
    (hsep : 100 * δ < |lineOffset t h z - lineOffset t h z'|) :
    (∀ x : Vertex 1, b * L ≤ x.1 → x.1 ≤ b * L + ((l * L : ℕ) : ℤ) →
      |lineOffset t h' x| ≤ 2 * R * scaleW μ (l * L : ℕ) t → x ∈ cylinderRegion μ t L m κ h D) ∧
    ω ∈ cylinderBandEvent μ t L m κ h D φ (b * L) (l * L) h' R d := by
  have hmod' : C * H * (M : ℝ) ^ (-(1 / 10 : ℝ)) * scaleW μ (↑(m * L : ℕ)) t ≤ δ := by
    simpa only [Nat.cast_mul] using hmod
  have hcost' : C * H * scaleR μ (↑(m * L : ℕ)) t ≤ R * scaleR μ (l * L : ℕ) t := by
    simpa only [Nat.cast_mul] using hcost
  let s := l * L
  have hface : b * (L : ℤ) + (s : ℤ) = (b + l) * L := by
    dsimp only [s]; rw [Nat.cast_mul, add_mul]
  have hxlo : κ * (L : ℤ) ≤ b * L := mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg L)
  have hxhi : (b + l) * (L : ℤ) ≤ (κ + m) * L := mul_le_mul_of_nonneg_right hbm (Int.natCast_nonneg
  L)
  have hyface : (κ + m) * (L : ℤ) = κ * L + ((m * L : ℕ) : ℤ) := by rw [add_mul, Nat.cast_mul]
  have htri {x y : Vertex 1} :
      |lineOffset t h x| ≤ |lineOffset t h y| + |lineOffset t h' x - lineOffset t h' y| := by
    rw [cylinder_offset_diff t h h']
    simpa only [add_sub_cancel, add_comm] using abs_add_le (lineOffset t h y)
      (lineOffset t h x - lineOffset t h y)
  constructor
  · intro x hx₀ hx₁ hx
    rw [hface] at hx₁
    refine ⟨hxlo.trans hx₀, hx₁.trans hxhi, ?_⟩
    exact cylinder_with_room hW (hw.2.2.2.2.2.1 z hz).2
      ((htri (x := x) (y := z)).trans (by
        have hδ' := abs_sub_le (lineOffset t h' x) 0 (lineOffset t h' z)
        simp only [sub_zero, zero_sub, abs_neg] at hδ'
        linarith only [hδ', hx, hcenter, hR])) hroom
  let U := (cylinderValue μ t L m κ h D φ ω).toReal
  let S := bandBox t h' (b * L) s (2 * R * scaleW μ s t)
  have hctrl := cylinder_visit_control w hw hω
  have hctrl' := cylinder_visit_control w' hw' hω
  have hzcol : b * (L : ℤ) ≤ z.1 ∧ z.1 ≤ b * L + s := ⟨hz₀, hface.symm ▸ hz₁⟩
  have hav : w'.avoids S := by
    have havoid := separate_darts_avoid_bandBox w'.val.2.2 (b := b * L) (s := s)
      (t := t) (h := h') (w := 2 * R * scaleW μ s t) (by
        intro u hu hu₀ hu₁
        have hu₁' : u.1 ≤ (b + l) * L := hface ▸ hu₁
        have huDiff := hctrl'.2 u hu z' hz' (hxlo.trans hu₀) (hyface ▸ hu₁'.trans hxhi)
          (hzz' ▸ hxlo.trans hz₀) (hzz' ▸ (hyface ▸ hz₁.trans hxhi))
          ((cylinder_col_distance ⟨hu₀, hu₁⟩ (hzz' ▸ hzcol)).trans hlen)
        have hfar := abs_sub_le (lineOffset t h' z) (lineOffset t h' u) (lineOffset t h' z')
        have hfar₁ := abs_sub_le (lineOffset t h' z) 0 (lineOffset t h' u)
        simp only [sub_zero, zero_sub, abs_neg] at hfar₁
        rw [cylinder_offset_diff t h h'] at hfar
        have hdiff : |lineOffset t h' u - lineOffset t h' z'| ≤ δ :=
          (cylinder_offset_diff t h h' u z').symm ▸ huDiff.trans hmod'
        change 2 * R * scaleW μ (l * L : ℕ) t < _
        linarith only [hfar, hfar₁, hdiff, hsep, hcenter, hR, hδ])
    intro e he
    obtain ⟨j, hj, hj'⟩ := List.mem_map.mp (show e.val ∈ w'.val.2.2.darts.map Dart.edge from he)
    exact (Subtype.ext hj' : (⟨j.edge, j.edge_mem⟩ : Edge 1) = e) ▸ havoid j hj
  obtain ⟨hUZ, hZw⟩ := separate_inf_bounds (U := U)
    (avail := fun k : CylinderCandidate μ t L m κ h D φ => fun _ => k.avoids S)
    (val := cylinderCandidateCost) (fun k _ => hmin k) (k := w') hav
  have h₁ := (cylinder_test_candidate_slack hφ w hw hatt).trans (add_le_add_right hd U)
  have h₂ := (cylinder_test_candidate_slack hφ w' hw' hatt).trans (add_le_add_right hd U)
  obtain ⟨x, y, p, q, r, happ, _, hq⟩ := cylinder_band_piece hL hb hbm w
  have hmem {j : Vertex 1} (hj : j ∈ q.support) : j ∈ w.val.2.2.support :=
    happ ▸ Walk.support_subset_support_append_right p _ (Walk.support_subset_support_append_left q r
    hj)
  have hx := cylinder_columns_in_band hq q.start_mem_support
  have hy := cylinder_columns_in_band hq q.end_mem_support
  refine ⟨?_, w, trivial, h₁, x, y, p, q, r, happ, hq, ?_, ?_⟩
  · change |U - separateInf _ _ ω| ≤ d
    rw [abs_of_nonpos (sub_nonpos.mpr hUZ)]
    linarith only [h₂, hZw]
  · intro u hu
    have huCol := cylinder_columns_in_band hq hu
    have hu₁ : u.1 ≤ (b + l) * L := hface ▸ huCol.2
    have huDiff := hctrl.2 u (hmem hu) z hz (hxlo.trans huCol.1) (hyface ▸ hu₁.trans hxhi)
      (hxlo.trans hz₀) (hyface ▸ hz₁.trans hxhi) ((cylinder_col_distance huCol hzcol).trans hlen)
    have htri' := abs_sub_le (lineOffset t h' u) (lineOffset t h' z) 0
    simp only [sub_zero] at htri'
    rw [cylinder_offset_diff t h h'] at htri'
    linarith only [htri', huDiff.trans hmod', hcenter, hR, hδ]
  · exact (hctrl.1 x y p q r happ (hxlo.trans hx.1) (hyface ▸ (hface ▸ hx.2).trans hxhi)
      (hxlo.trans hy.1) (hyface ▸ (hface ▸ hy.2).trans hxhi)).trans hcost'

/-- The subcrossings in a band with no shared edge satisfy the twin test once all visits are close.
-/
theorem cylinder_twin_of_no_shared {H v C n γ : ℝ} {M l : ℕ} {b : ℤ} {ω : Config 1}
    (hL : 1 ≤ L) (hb : κ ≤ b) (hbm : b + l ≤ κ + m)
    (w w' : CylinderCandidate μ t L m κ h D φ)
    (hw : IsCylinderTestWalk μ t L m κ h D φ H v ω w.val.2.2)
    (hw' : IsCylinderTestWalk μ t L m κ h D φ H v ω w'.val.2.2)
    (hω : ω ∈ visitControlEvent μ t h (κ * L) (m * L) M H C)
    (hpos : H * scaleW μ (m * L) t ≤ n ^ γ * scaleW μ (l * L : ℕ) t)
    (hcost : C * H * scaleR μ (m * L) t ≤ n ^ γ * scaleR μ (l * L : ℕ) t)
    (hclose : ∀ z ∈ w.val.2.2.support ++ w'.val.2.2.support,
      ∀ z' ∈ w.val.2.2.support ++ w'.val.2.2.support, z.1 = z'.1 →
        |((z.2 0 - z'.2 0 : ℤ) : ℝ)| ≤ scaleW μ (l * L : ℕ) t / n ^ 2)
    (hdisj : ¬ ∃ e ∈ walkEdgeSet w.val.2.2,
      e ∈ walkEdgeSet w'.val.2.2 ∧ b ≤ layerOf L e ∧ layerOf L e < b + l) :
    ω ∈ twinEvent μ t h (b * L) (l * L) n γ := by
  have hcost' : C * H * scaleR μ (↑(m * L : ℕ)) t ≤ n ^ γ * scaleR μ (l * L : ℕ) t := by
    simpa only [Nat.cast_mul] using hcost
  have hface : b * (L : ℤ) + ((l * L : ℕ) : ℤ) = (b + l) * L := by rw [Nat.cast_mul, add_mul]
  have hwhole : κ * (L : ℤ) + ((m * L : ℕ) : ℤ) = (κ + m) * L := by rw [Nat.cast_mul, add_mul]
  have hlo : κ * (L : ℤ) ≤ b * L := mul_le_mul_of_nonneg_right hb (Int.natCast_nonneg L)
  have hhi : b * (L : ℤ) + ((l * L : ℕ) : ℤ) ≤ κ * L + ((m * L : ℕ) : ℤ) := by
    rw [hface, hwhole]
    exact mul_le_mul_of_nonneg_right hbm (Int.natCast_nonneg L)
  obtain ⟨x, y, p, q, r, happ, hq, hcross⟩ := cylinder_band_piece hL hb hbm w
  obtain ⟨x', y', p', q', r', happ', hq', hcross'⟩ := cylinder_band_piece hL hb hbm w'
  have hmem {z : Vertex 1} (hz : z ∈ q.support) : z ∈ w.val.2.2.support :=
    happ ▸ Walk.support_subset_support_append_right p _ (Walk.support_subset_support_append_left q r
    hz)
  have hmem' {z : Vertex 1} (hz : z ∈ q'.support) : z ∈ w'.val.2.2.support :=
    happ' ▸ Walk.support_subset_support_append_right p' _ (Walk.support_subset_support_append_left
    q' r' hz)
  have hx := cylinder_columns_in_band hcross q.start_mem_support
  have hy := cylinder_columns_in_band hcross q.end_mem_support
  have hx' := cylinder_columns_in_band hcross' q'.start_mem_support
  have hy' := cylinder_columns_in_band hcross' q'.end_mem_support
  have hsub := (cylinder_visit_control w hw hω).1 x y p q r happ
    (hlo.trans hx.1) (hx.2.trans hhi) (hlo.trans hy.1) (hy.2.trans hhi)
  have hsub' := (cylinder_visit_control w' hw' hω).1 x' y' p' q' r' happ'
    (hlo.trans hx'.1) (hx'.2.trans hhi) (hlo.trans hy'.1) (hy'.2.trans hhi)
  refine ⟨x, y, x', y', q, q', ?_, ?_, hcross.2.1, hcross.2.2.1, hcross'.2.1, hcross'.2.2.1,
    (hw.2.2.2.2.2.1 _ (hmem q.start_mem_support)).1.trans hpos,
    (hw.2.2.2.2.2.1 _ (hmem q.end_mem_support)).1.trans hpos,
    (hw'.2.2.2.2.2.1 _ (hmem' q'.start_mem_support)).1.trans hpos,
    (hw'.2.2.2.2.2.1 _ (hmem' q'.end_mem_support)).1.trans hpos,
    hsub.trans hcost', hsub'.trans hcost', ?_, ?_⟩
  · rw [hface]
    exact cylinder_layered_isStripWalk hL hq
  · rw [hface]
    exact cylinder_layered_isStripWalk hL hq'
  · intro e he he'
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp (by simpa only [Walk.edges_eq_map_darts] using he)
    apply hdisj
    have hlay := hq.1 d hd
    refine ⟨⟨d.edge, d.edge_mem⟩, ?_, ?_, hlay.2.1, hlay.2.2⟩
    · simp only [walkEdgeSet, Set.mem_ofPred_eq, happ, Walk.edges_append, List.mem_append]
      exact Or.inr (Or.inl he)
    · simp only [walkEdgeSet, Set.mem_ofPred_eq, happ', Walk.edges_append, List.mem_append]
      exact Or.inr (Or.inl he')
  · intro z hz z' hz' hcol
    have transfer {u : Vertex 1} (hu : u ∈ q.support ++ q'.support) :
        u ∈ w.val.2.2.support ++ w'.val.2.2.support :=
      List.mem_append.mpr ((List.mem_append.mp hu).imp hmem hmem')
    exact hclose _ (transfer hz) _ (transfer hz') hcol

end FPPCurvature
