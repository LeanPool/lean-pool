/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Sites
public import LeanPool.FPPFluctuations.Curvature.Identity.Defs.Tests
import LeanPool.FPPFluctuations.Curvature.Approach.Defs.API
import LeanPool.FPPFluctuations.Curvature.Found.Layers.Walks
import LeanPool.FPPFluctuations.Curvature.Identity.Center.Boundary
import LeanPool.FPPFluctuations.Curvature.Identity.Compact.WalkGeometry
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Used layers and fixed-endpoint slack of an indexed portion of the original walk. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- If all vertices of a layered walk are between two cuts, all its darts use the layers
between them. Edges on the right face itself are forbidden joining verticals. -/
theorem center_layered_of_columns {L : ℕ} (hL : 0 < L) {a b i j : ℤ} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p)
    (hcol : ∀ m ≤ p.length, i * (L : ℤ) ≤ (p.getVert m).1 ∧ (p.getVert m).1 ≤ j * (L : ℤ)) :
    IsLayeredWalk L i j p := by
  have hLZ : 0 < (L : ℤ) := by exact_mod_cast hL
  refine ⟨?_, hp.2⟩
  intro d hd
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hd
  have hm' : m < p.length := p.length_darts ▸ hm
  obtain ⟨h₁, h₂⟩ := hcol m hm'.le
  obtain ⟨h₃, h₄⟩ := hcol (m + 1) hm'
  refine ⟨(hp.1 _ (List.getElem_mem hm)).1, ?_, ?_⟩
  · rw [p.darts_getElem_eq_getVert m hm]
    exact (Int.le_ediv_iff_mul_le hLZ).mpr (le_min h₁ h₃)
  · rw [p.darts_getElem_eq_getVert m hm]
    change min (p.getVert m).1 (p.getVert (m + 1)).1 / (L : ℤ) < j
    apply (Int.ediv_lt_iff_lt_mul hLZ).mpr
    by_contra! h
    obtain ⟨hu, hv⟩ := le_min_iff.mp h
    have hu' := le_antisymm h₂ hu
    have hv' := le_antisymm h₄ hv
    have hn := (hp.1 p.darts[m] (List.getElem_mem hm)).1
    rw [p.darts_getElem_eq_getVert m hm] at hn
    apply hn
    change (p.getVert m).1 = (p.getVert (m + 1)).1 ∧
      (L : ℤ) ∣ min (p.getVert m).1 (p.getVert (m + 1)).1
    rw [hu', hv', min_self, mul_comm j]
    exact ⟨rfl, dvd_mul_right _ _⟩

private theorem center_take_layered {L : ℕ} {a b : ℤ} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p) (m : ℕ) :
    IsLayeredWalk L a b (p.take m) := by
  have hs : (p.take m).darts.Sublist p.darts := by
    rw [Walk.darts_take]
    exact List.take_sublist _ _
  exact ⟨fun d hd => hp.1 d (hs.subset hd), hp.2.sublist (hs.map _)⟩

private theorem center_drop_layered {L : ℕ} {a b : ℤ} {x y : Vertex 1}
    (p : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b p) (m : ℕ) :
    IsLayeredWalk L a b (p.drop m) := by
  have hs : (p.drop m).darts.Sublist p.darts := by
    rw [Walk.darts_drop]
    exact List.drop_sublist _ _
  exact ⟨fun d hd => hp.1 d (hs.subset hd), hp.2.sublist (hs.map _)⟩

private theorem center_layered_inter {L : ℕ} {a b i j : ℤ} {x y : Vertex 1}
    {p : (latticeGraph 1).Walk x y}
    (hp : IsLayeredWalk L a b p) (hq : IsLayeredWalk L i j p) :
    IsLayeredWalk L (max a i) (min b j) p :=
  ⟨fun d hd => ⟨(hp.1 d hd).1, max_le (hp.1 d hd).2.1 (hq.1 d hd).2.1,
    lt_min (hp.1 d hd).2.2 (hq.1 d hd).2.2⟩, hp.2⟩

private theorem center_nil_layered {L : ℕ} {a b : ℤ} {x y : Vertex 1}
    {p : (latticeGraph 1).Walk x y} (h : p.Nil) : IsLayeredWalk L a b p := by
  cases h
  simp [IsLayeredWalk]

/-- A portion between arbitrary cut visits can use at most one extra layer at each end. -/
theorem center_portion_layered_padded {L : ℕ} (hL : 1 ≤ L) {a b i j : ℤ} {x y : Vertex 1}
    (π : (latticeGraph 1).Walk x y) (hp : IsLayeredWalk L a b π) {m n : ℕ} (hmn : m ≤ n)
    (hm : (π.getVert m).1 = i * L) (hn : (π.getVert n).1 = j * L) :
    IsLayeredWalk L (i - 1) (j + 1) ((π.drop m).take (n - m)) := by
  let p := (π.drop m).take (n - m)
  have he : (π.drop m).getVert (n - m) = π.getVert n := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hmn]
  by_cases hnil : p.Nil
  · exact center_nil_layered hnil
  have hp' := compact_layered_take_drop π hp m (n - m)
  obtain ⟨i', j', _, h, hstart, hend⟩ := compact_tight_layers hL p hp' hnil
  have hLZ : 0 < (L : ℤ) := by omega
  have hstart' : (i - 1) * (L : ℤ) ≤ i' * L := by
    simpa only [sub_mul, one_mul, hm] using hstart
  have hend' : j' * (L : ℤ) ≤ (j + 1) * L := by
    simpa only [add_mul, one_mul, he, hn] using hend
  exact h.mono (le_of_mul_le_mul_right hstart' hLZ) (le_of_mul_le_mul_right hend' hLZ)

/-- The slack comparison for an indexed portion with specified cut vertices. -/
theorem center_indexed_portion_slack {L : ℕ} (hL : 1 ≤ L) {a i j b ya yi yj yb : ℤ}
    (hai : a ≤ i) (hij : i < j) (hjb : j ≤ b) (μ : PtNorm 1) (t : ℝ) (ω : Config 1)
    (π : (latticeGraph 1).Walk (cutSite L a ya) (cutSite L b yb))
    (hπ : IsLayeredWalk L a b π) {m n : ℕ} (hmn : m ≤ n)
    (hm : π.getVert m = cutSite L i yi) (hn : π.getVert n = cutSite L j yj)
    (S : ℝ) (hslack : reducedCost μ t (deriv (slopeCost μ) t) ω π ≤
      cutReduced μ t L ω a b ya yb + (S : EReal)) :
    (segmentReduced μ t ω π m n : EReal) ≤ cutReduced μ t L ω i j yi yj + (S : EReal) := by
  have he : (π.drop m).getVert (n - m) = π.getVert n := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le hmn]
  let p := (π.take m).copy rfl hm
  let q := ((π.drop m).take (n - m)).copy hm (he.trans hn)
  let r := (π.drop n).copy hn rfl
  have hLZ : 0 < (L : ℤ) := by omega
  have hpp : IsLayeredWalk L a (i + 1) p := by
    have hp := center_take_layered π hπ m
    by_cases hnil : (π.take m).Nil
    · simpa only [p, IsLayeredWalk, Walk.darts_copy] using
        (center_nil_layered (L := L) (a := a) (b := i + 1) hnil)
    obtain ⟨c, d, _, hcd, _, hend⟩ := compact_tight_layers hL (π.take m) hp hnil
    have hm' : (π.getVert m).1 = i * (L : ℤ) := congrArg Prod.fst hm
    have hend' : d * L ≤ (i + 1) * (L : ℤ) := by
      simpa only [hm', add_mul, one_mul] using hend
    have hs := (center_layered_inter hp hcd).mono (le_max_left a c)
      ((min_le_right b d).trans (le_of_mul_le_mul_right hend' hLZ))
    simpa only [p, IsLayeredWalk, Walk.darts_copy] using hs
  have hrr : IsLayeredWalk L (j - 1) b r := by
    have hp := center_drop_layered π hπ n
    by_cases hnil : (π.drop n).Nil
    · simpa only [r, IsLayeredWalk, Walk.darts_copy] using
        (center_nil_layered (L := L) (a := j - 1) (b := b) hnil)
    obtain ⟨c, d, _, hcd, hstart, _⟩ := compact_tight_layers hL (π.drop n) hp hnil
    have hn' : (π.getVert n).1 = j * (L : ℤ) := congrArg Prod.fst hn
    have hstart' : (j - 1) * (L : ℤ) ≤ c * L := by
      simpa only [hn', sub_mul, one_mul] using hstart
    have hs := (center_layered_inter hp hcd).mono
      ((le_of_mul_le_mul_right hstart' hLZ).trans (le_max_right a c)) (min_le_left b d)
    simpa only [r, IsLayeredWalk, Walk.darts_copy] using hs
  have hcopy {x y x' y' : Vertex 1} (s : (latticeGraph 1).Walk x y) (hx : x = x') (hy : y = y') :
      reducedCost μ t (deriv (slopeCost μ) t) ω (s.copy hx hy) =
        reducedCost μ t (deriv (slopeCost μ) t) ω s := by subst x' y'; rfl
  have hpart : reducedCost μ t (deriv (slopeCost μ) t) ω q = segmentReduced μ t ω π m n := by
    rw [hcopy, ← compact_segmentReduced_eq μ t ω π hmn]
  have happ : reducedCost μ t (deriv (slopeCost μ) t) ω ((p.append q).append r) =
      reducedCost μ t (deriv (slopeCost μ) t) ω π := by
    rw [reducedCost_append, reducedCost_append, hpart]
    dsimp only [p, r]
    rw [hcopy, hcopy, compact_reducedCost_split μ t ω π hmn]
  rw [← hpart]
  exact center_segment_slack hai hij hjb μ t ω p q r hpp hrr S (happ ▸ hslack)

end FPPCurvature
