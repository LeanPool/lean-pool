/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import LeanPool.FPPFluctuations.Curvature.Identity.Whole.Enclosing
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Profile.Defs.BasicAPI
import LeanPool.FPPFluctuations.Lattice.Scale

/-! Local confinement and absolute cost from a bound on an enclosing cut portion. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

private theorem whole_darts_sublist_layered {L : ℕ} {a b : ℤ} {x y x' y' : Vertex 1}
    {p : (latticeGraph 1).Walk x y} {q : (latticeGraph 1).Walk x' y'}
    (hp : IsLayeredWalk L a b p) (h : q.darts.Sublist p.darts) :
    IsLayeredWalk L a b q :=
  ⟨fun d hd => hp.1 d (h.subset hd), hp.2.sublist (h.map _)⟩

/-- At the enclosing cut portion's length, the linear tests bound every segment inside it. -/
theorem whole_enclosed_estimates
    {μ : PtNorm 1} {t h c u ε T z B E : ℝ} {ω : Config 1}
    {L : ℕ} {a b i j y w : ℤ}
    (hL : 1 ≤ L) (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b)
    (hc : 0 < c) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (htest : IntervalTests μ t h L a b c u ε T z ω)
    (p : (latticeGraph 1).Walk (cutSite L i y) (cutSite L j w))
    (hp : IsLayeredWalk L i j p)
    (herr : ∀ x ∈ p.support, ∀ y ∈ p.support,
      testError μ t h T z ((b - a) * L) ((j - i) * L) x y ≤ E * scaleR μ ((j - i) * L) t)
    (hcost : reducedCost μ t (deriv (slopeCost μ) t) ω p ≤ B * scaleR μ ((j - i) * L) t) :
    ∀ m n : ℕ, m ≤ n →
      |lineOffset t 0 (p.getVert n - p.getVert m)| ≤ ((B + 3 * E) / c) * scaleW μ ((j - i) * L) t ∧
      |segmentReduced μ t ω p m n| ≤ (B + 2 * E) * scaleR μ ((j - i) * L) t := by
  let l := ((j : ℝ) - i) * L
  let Q := scaleR μ l t
  have hL₀ : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hl : (L : ℝ) ≤ l := by
    apply le_mul_of_one_le_left hL₀.le
    exact le_sub_iff_add_le.mpr (by exact_mod_cast (show 1 + i ≤ j by omega))
  have hl₀ := hL₀.trans_le hl
  have hQ : 0 < Q := (FPPLattice.Provider.scaleR_spec μ hl₀ t).1
  have hspan : (i : ℝ) * L + l = j * L := by dsimp [l]; ring
  have hp₀ : ¬p.Nil := by
    intro hn
    have hlen := Walk.length_eq_zero_iff.mpr hn
    have he := p.getVert_length
    rw [hlen, Walk.getVert_zero] at he
    have hh : (i * (L : ℤ)) = j * L := congrArg Prod.fst he
    exact (mul_lt_mul_of_pos_right hij (by omega : 0 < (L : ℤ))).ne hh
  have hcols := compact_walk_columns hL p hp hp₀
  have hlin {x y : Vertex 1} (q : (latticeGraph 1).Walk x y)
      (hq : IsLayeredWalk L i j q) (hsub : q.support ⊆ p.support) :
      c * |lineOffset t 0 (y - x)| / Q - E * Q ≤ reducedCost μ t (deriv (slopeCost μ) t) ω q := by
    have ha : (a : ℝ) * L ≤ i * L :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hai) hL₀.le
    have hb : (i : ℝ) * L + l ≤ b * L := by
      rw [hspan]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hjb) hL₀.le
    have hq' := htest.1 l ((i : ℝ) * L) hl ha hb x y q (hq.mono hai hjb) (fun v hv => by
      obtain ⟨hlo, hhi⟩ := hcols v (hsub hv)
      rw [hspan]
      exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩)
    exact (sub_le_sub_left (herr x (hsub q.start_mem_support) y (hsub q.end_mem_support)) _).trans
      hq'
  intro m n hmn
  let p₁ := p.take m
  let p₂ := (p.drop m).take (n - m)
  let p₃ := p.drop n
  have ht (k : ℕ) : (p.take k).support ⊆ p.support := by
    rw [Walk.support_take]
    exact (List.take_sublist _ _).subset
  have hd (k : ℕ) : (p.drop k).support ⊆ p.support := by
    rw [Walk.drop_support_eq_support_drop_min]
    exact (List.drop_sublist _ _).subset
  have h₂end : (p.drop m).getVert (n - m) = p.getVert n := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hmn]
  have h₁ := hlin p₁ (whole_darts_sublist_layered hp (by
    rw [Walk.darts_take]
    exact List.take_sublist ..)) (ht m)
  have h₂ := hlin p₂ (compact_layered_take_drop p hp m (n - m)) (by
    dsimp [p₂]
    rw [Walk.support_take]
    exact fun _ hx => hd m ((List.take_sublist _ _).subset hx))
  have h₃ := hlin p₃ (whole_darts_sublist_layered hp (by
    rw [Walk.darts_drop]
    exact List.drop_sublist ..)) (hd n)
  have hn₁ : 0 ≤ c * |lineOffset t 0 (p.getVert m - cutSite L i y)| / Q := by positivity
  have hn₂ : 0 ≤ c * |lineOffset t 0 (p.getVert n - p.getVert m)| / Q := by positivity
  have hn₃ : 0 ≤ c * |lineOffset t 0 (cutSite L j w - p.getVert n)| / Q := by positivity
  have hmid := compact_segmentReduced_eq μ t ω p hmn
  change _ = reducedCost μ t (deriv (slopeCost μ) t) ω p₂ at hmid
  conv at h₂ => lhs; rw [h₂end]
  rw [← hmid] at h₂
  rw [compact_reducedCost_split μ t ω p hmn] at hcost
  have htotal : c * |lineOffset t 0 (p.getVert n - p.getVert m)| / Q ≤ (B + 3 * E) * Q := by
    linarith only [h₁, h₂, h₃, hn₁, hn₃, hcost]
  refine ⟨?_, abs_le.mpr ⟨?_, ?_⟩⟩
  · have hh := (le_div_iff₀ hc).mpr (show |lineOffset t 0 (p.getVert n - p.getVert m)| * c ≤
        (B + 3 * E) * Q ^ 2 by
      have hh := (div_le_iff₀ hQ).mp htotal
      linarith only [show |lineOffset t 0 (p.getVert n - p.getVert m)| * c =
        c * |lineOffset t 0 (p.getVert n - p.getVert m)| by ring,
        hh, show (B + 3 * E) * Q * Q = (B + 3 * E) * Q ^ 2 by ring])
    calc
      _ ≤ (B + 3 * E) * Q ^ 2 / c := hh
      _ = (B + 3 * E) / c * scaleW μ l t := by change _ = _ / c * Q ^ 2; ring
  · linarith only [h₂, hn₂, mul_nonneg hB hQ.le, mul_nonneg hE hQ.le]
  · linarith only [h₁, h₃, hn₁, hn₃, hcost]

/-- The reduced cost of the middle walk equals the indexed cost in the full walk. -/
theorem whole_middle_reducedCost_eq (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    {x y u v : Vertex 1}
    (p : (latticeGraph 1).Walk x u) (q : (latticeGraph 1).Walk u v)
    (r : (latticeGraph 1).Walk v y) :
    segmentReduced μ t ω ((p.append q).append r) p.length (p.length + q.length) =
      reducedCost μ t (deriv (slopeCost μ) t) ω q := by
  rw [whole_segmentReduced_middle μ t ω p q r le_rfl (Nat.le_add_right ..) le_rfl,
    Nat.sub_self, Nat.add_sub_cancel_left]
  simp only [segmentReduced, segmentCost, Walk.getVert_zero, Walk.getVert_length, List.drop_zero,
    Nat.sub_zero, reducedCost, walkCost, NNReal.coe_list_sum, List.map_map]
  rw [← q.length_darts, List.take_length]
  rfl

end FPPCurvature
