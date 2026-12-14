/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Cuts
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Tactic.Linarith

/-! Locating the portions to which l:whole applies at a visit near a shell center (pl:3805). -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice

/-- A visit within radius `r` of a center with margin `3s` has margin `2s`
on either side, provided `r ≤ s`. -/
theorem center_visit_margin {L : ℕ} {a b i₀ i' : ℤ} {r s : ℝ} (hr : 0 < r)
    (hrs : r ≤ s) (y₀ : ℤ) (x : Vertex 1) (hx : x.1 = i' * L)
    (hu : |scaledU (cutSite L i₀ y₀) r x| ≤ 1)
    (ha : (a : ℝ) * L + 3 * s ≤ i₀ * L)
    (hb : (i₀ : ℝ) * L ≤ b * L - 3 * s) :
    2 * s ≤ ((i' : ℝ) - a) * L ∧ 2 * s ≤ ((b : ℝ) - i') * L := by
  simp only [scaledU, hx, cutSite, vtx, Int.cast_sub, Int.cast_mul, Int.cast_natCast, abs_div,
    abs_of_pos hr, div_le_iff₀ hr, one_mul] at hu
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  constructor <;> rw [sub_mul] <;> linarith only [ha, hb, hrs, hl, hh]

private theorem center_abs_offset_reverse (t : ℝ) (x y : Vertex 1) :
    |lineOffset t 0 (x - y)| = |lineOffset t 0 (y - x)| := by
  rw [← abs_neg (lineOffset t 0 (y - x))]
  congr 1
  simp only [lineOffset, Prod.fst_sub, Prod.snd_sub, Pi.sub_apply, Int.cast_sub, sub_zero]
  ring

/-- The transition vertex at a cut, including either endpoint of the walk. -/
theorem center_walkCutHeight_spec_closed {L : ℕ} (hL : 0 < L)
    {a b c y w : ℤ} (p : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hp : IsLayeredWalk L a b p) (ha : a ≤ c) (hb : c ≤ b) :
    ∃ i ≤ p.length, p.getVert i = cutSite L c (walkCutHeight L c p) ∧
      (∀ j < i, (p.getVert j).1 ≤ c * L) ∧
      (∀ j, i ≤ j → j ≤ p.length → c * L ≤ (p.getVert j).1) := by
  have hLZ : 0 < (L : ℤ) := by exact_mod_cast hL
  have hcols (j : ℕ) : a * (L : ℤ) ≤ (p.getVert j).1 ∧ (p.getVert j).1 ≤ b * (L : ℤ) := by
    by_cases h : p.Nil
    · have hlen : p.length = 0 := SimpleGraph.Walk.length_eq_zero_iff.mpr h
      rw [p.getVert_of_length_le (by omega : p.length ≤ j)]
      exact ⟨mul_le_mul_of_nonneg_right (ha.trans hb) hLZ.le, le_rfl⟩
    · exact compact_walk_columns hL p hp h _ (p.getVert_mem_support j)
  rcases ha.eq_or_lt with rfl | ha
  · have hfind : p.darts.findIdx (fun d => decide (a ≤ layerOf L ⟨d.edge, d.edge_mem⟩)) = 0 := by
      cases hd : p.darts with
      | nil => rfl
      | cons d ds =>
        have hmem : d ∈ p.darts := by rw [hd]; exact List.mem_cons_self
        rw [List.findIdx_cons, ite_eq_left (decide_eq_true (hp.1 _ hmem).2.1)]
    refine ⟨0, Nat.zero_le _, ?_, by omega, fun j _ _ => (hcols j).1⟩
    rw [walkCutHeight, hfind, SimpleGraph.Walk.getVert_zero]
    rfl
  rcases hb.eq_or_lt with rfl | hb
  · have hfind : p.darts.findIdx (fun d => decide (c ≤ layerOf L ⟨d.edge, d.edge_mem⟩)) = p.length
  := by
      rw [← p.length_darts]
      exact List.findIdx_eq_length_of_false fun d hd => decide_eq_false (not_le_of_gt (hp.1 d
      hd).2.2)
    refine ⟨p.length, le_rfl, ?_, fun j _ => (hcols j).2, ?_⟩
    · rw [walkCutHeight, hfind, SimpleGraph.Walk.getVert_length]
      rfl
    · intro j hj _
      rw [p.getVert_of_length_le hj]
      exact le_rfl
  · exact center_walkCutHeight_spec hL p hp (mul_lt_mul_of_pos_right ha hLZ)
      (mul_lt_mul_of_pos_right hb hLZ)

/-- A positive gap between visit columns forces the visit on the correct side
of the canonical transition. The candidate cut lies between the two endpoints. -/
theorem center_whole_visit_offsets {L : ℕ} (hL : 0 < L)
    {a b i' : ℤ} {y w : ℤ} (π : (latticeGraph 1).Walk (cutSite L a y) (cutSite L b w))
    (hπ : IsLayeredWalk L a b π) {m₀ : ℕ} (hm₀ : m₀ ≤ π.length)
    (hx : (π.getVert m₀).1 = i' * L)
    (μ : PtNorm 1) (t : ℝ) {r S H : ℝ} (hr : 0 < r)
    (Hwhole : ∀ i j : ℕ, i ≤ j → j ≤ π.length →
      (π.getVert i).1 ∈ Set.range (fun c : ℤ => c * (L : ℤ)) →
      (π.getVert j).1 ∈ Set.range (fun c : ℤ => c * (L : ℤ)) →
      r ≤ ((π.getVert j).1 - (π.getVert i).1 : ℤ) →
      (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) ≤ S →
      |lineOffset t 0 (π.getVert j - π.getVert i)| ≤
        H * scaleW μ (((π.getVert j).1 - (π.getVert i).1 : ℤ) : ℝ) t)
    {c : ℤ} (ha : a ≤ c) (hb : c ≤ b) (σ : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hl : r ≤ (σ * (c - i') * L : ℝ)) (hu : (σ * (c - i') * L : ℝ) ≤ S) :
    |lineOffset t 0 (cutSite L c (walkCutHeight L c π) - π.getVert m₀)| ≤
      H * scaleW μ (σ * (c - i') * L : ℝ) t := by
  obtain ⟨j, hj, hjv, hjleft, hjright⟩ := center_walkCutHeight_spec_closed hL π hπ ha hb
  have hjc : (π.getVert j).1 = c * L := congrArg Prod.fst hjv
  rcases hσ with rfl | rfl
  · have hlen : (((π.getVert j).1 - (π.getVert m₀).1 : ℤ) : ℝ) = (1 : ℤ) * (c - i') * L := by
      push_cast [hjc, hx]
      ring
    have hlt : (π.getVert m₀).1 < c * (L : ℤ) := by
      have hh := hr.trans_le (hlen ▸ hl)
      rw [hjc, Int.cast_pos, sub_pos] at hh
      exact hh
    have hmj : m₀ ≤ j := by
      by_contra! h
      exact (not_le_of_gt hlt) (hjright m₀ h.le hm₀)
    rw [← hjv, ← hlen]
    exact Hwhole m₀ j hmj hj ⟨i', hx.symm⟩ ⟨c, hjc.symm⟩ (hlen ▸ hl) (hlen ▸ hu)
  · have hlen : (((π.getVert m₀).1 - (π.getVert j).1 : ℤ) : ℝ) = (-1 : ℤ) * (c - i') * L := by
      push_cast [hjc, hx]
      ring
    have hlt : c * (L : ℤ) < (π.getVert m₀).1 := by
      have hh := hr.trans_le (hlen ▸ hl)
      rw [hjc, Int.cast_pos, sub_pos] at hh
      exact hh
    have hjm : j ≤ m₀ := by
      by_contra! h
      exact (not_le_of_gt hlt) (hjleft m₀ h)
    rw [← hjv, center_abs_offset_reverse, ← hlen]
    exact Hwhole j m₀ hjm hm₀ ⟨c, hjc.symm⟩ ⟨i', hx.symm⟩ (hlen ▸ hl) (hlen ▸ hu)

end FPPCurvature
