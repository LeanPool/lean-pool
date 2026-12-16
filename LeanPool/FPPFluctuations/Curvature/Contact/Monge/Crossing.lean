/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorChart.Defs
import LeanPool.FPPFluctuations.Curvature.Contact.Monge.Rotate
import LeanPool.FPPFluctuations.Lattice.CorChart.Coordinates
import LeanPool.FPPFluctuations.Lattice.CorPlanar.Costs
import LeanPool.FPPFluctuations.Lattice.Planar.StripCrossing
import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Strip
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations

/-! Walks in a chart strip that connect oppositely ordered face endpoints share a vertex. -/

public section

namespace FPPCurvature

open CurvatureVariance FPPLattice SimpleGraph

/-- In an oblique chart each step changes the column, so there are no edges along a face. -/
theorem corWalkIn_corStripEdges_iff_of_oblique {k N : ℤ} (hk : k = 1 ∨ k = -1)
    {u v : Vertex 1} (hu : corInStrip k 0 N u) (p : (latticeGraph 1).Walk u v) :
    corWalkIn (corStripEdges k 0 N) p ↔ ∀ x ∈ p.support, corInStrip k 0 N x := by
  constructor
  · intro hp x hx
    exact corContact_support_inStrip p hp hu hx
  · intro hp d hd
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hp _ (p.dart_fst_mem_support_of_mem_darts hd)
      · exact hp _ (p.dart_snd_mem_support_of_mem_darts hd)
    · rintro ⟨l, _, hl⟩
      have hf := hl d.fst (Sym2.mem_mk_left _ _)
      have hs := hl d.snd (Sym2.mem_mk_right _ _)
      have h := (corRotate_adj hk d.adj).1
      change |corColumn k d.snd - corColumn k d.fst| = 1 at h
      rw [hf, hs, sub_self, abs_zero] at h
      exact zero_ne_one h

private theorem exists_mem_support_of_corStrip_oblique {k N : ℤ} (hk : k = 1 ∨ k = -1)
    {i i' j j' : ℤ} (hi : i < i') (hj : j < j')
    (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j'))
    (q : (latticeGraph 1).Walk (corVtx k 0 i') (corVtx k N j))
    (hp : ∀ x ∈ p.support, corInStrip k 0 N x) (hq : ∀ x ∈ q.support, corInStrip k 0 N x) :
    ∃ x, x ∈ p.support ∧ x ∈ q.support := by
  obtain ⟨z, hzp, hzq⟩ := AhlbergHoffman.Planar.exists_mem_support_of_strip
    (corSubdivide hk p) (corSubdivide hk q)
    (fun z hz => corSubdivide_support_columns hk p hp hz)
    (fun z hz => corSubdivide_support_columns hk q hq hz)
    (corColumn_corVtx k 0 i) (corColumn_corVtx k 0 i')
    (corColumn_corVtx k N j') (corColumn_corVtx k N j)
    (by rw [corRotate_corVtx hk, corRotate_corVtx hk]; omega)
    (by rw [corRotate_corVtx hk, corRotate_corVtx hk]; omega)
  by_cases he : Even (z.1 + z.2)
  · obtain ⟨x, hx, ex⟩ := corSubdivide_exists_rotate_of_even hk p hzp he
    obtain ⟨y, hy, ey⟩ := corSubdivide_exists_rotate_of_even hk q hzq he
    have e := corRotate_injective hk (ex.symm.trans ey)
    exact ⟨x, hx, e ▸ hy⟩
  · obtain ⟨x, hx, ex⟩ := corSubdivide_exists_shift_of_not_even hk p hzp he
    obtain ⟨y, hy, ey⟩ := corSubdivide_exists_shift_of_not_even hk q hzq he
    have hxy := ex.symm.trans ey
    have h₁ := congrArg Prod.fst hxy
    have h₂ := congrArg Prod.snd hxy
    have e : x = y := corRotate_injective hk (Prod.ext (add_right_cancel h₁) h₂)
    exact ⟨x, hx, e ▸ hy⟩

theorem exists_mem_support_of_corStrip {k N : ℤ} (hk : |k| ≤ 1) (hN : 1 ≤ N) {i i' j j' : ℤ}
    (hi : i < i') (hj : j < j')
    (p : (latticeGraph 1).Walk (corVtx k 0 i) (corVtx k N j'))
    (q : (latticeGraph 1).Walk (corVtx k 0 i') (corVtx k N j))
    (hp : corWalkIn (corStripEdges k 0 N) p) (hq : corWalkIn (corStripEdges k 0 N) q) :
    ∃ x, x ∈ p.support ∧ x ∈ q.support := by
  have hstart (t : ℤ) : corInStrip k 0 N (corVtx k 0 t) := by
    unfold corInStrip
    rw [corColumn_corVtx]
    exact ⟨le_rfl, (by omega : 0 ≤ N)⟩
  have hp' : ∀ x ∈ p.support, corInStrip k 0 N x :=
    fun x hx => corContact_support_inStrip p hp (hstart i) hx
  have hq' : ∀ x ∈ q.support, corInStrip k 0 N x :=
    fun x hx => corContact_support_inStrip q hq (hstart i') hx
  by_cases hzero : k = 0
  · subst k
    have hface (l t : ℤ) : corVtx 0 l t = vtx l t := by
      simp only [corVtx, zero_mul, sub_zero]
    have hmeet := exists_mem_support_of_crossing hi hj
      (p.copy (hface 0 i) (hface N j')) (q.copy (hface 0 i') (hface N j))
      (fun x hx => by
        rw [Walk.support_copy] at hx
        simpa only [corInStrip, corColumn, zero_mul, add_zero] using hp' x hx)
      (fun x hx => by
        rw [Walk.support_copy] at hx
        simpa only [corInStrip, corColumn, zero_mul, add_zero] using hq' x hx)
    simpa only [Walk.support_copy] using hmeet
  · have ⟨hl, hu⟩ := abs_le.mp hk
    exact exists_mem_support_of_corStrip_oblique (by omega) hi hj p q hp' hq'

end FPPCurvature
