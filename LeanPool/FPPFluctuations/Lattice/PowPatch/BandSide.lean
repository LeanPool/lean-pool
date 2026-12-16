/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.PowPatch.Band
public import LeanPool.FPPFluctuations.Frozen.Lattice.Defs.Vtx
import LeanPool.FPPFluctuations.Lattice.PowPatch.GridLine
import LeanPool.FPPFluctuations.Lattice.PowPatch.QuarterTurn
import LeanPool.FPPFluctuations.Lattice.Planar.Adjacency
import LeanPool.FPPFluctuations.Lattice.Contact.PlanarCosts

/-! Lower prefixes meet the switch route before reaching its counterclockwise band. -/

public section

namespace FPPLattice

open AhlbergHoffman.Planar CurvatureVariance SimpleGraph

private def powPatch_grid (x : Vertex 1) : ℤ × ℤ := (x.1, x.2 0)

private theorem powPatch_grid_injective : Function.Injective powPatch_grid := by
  intro u v h
  apply Prod.ext
  · exact congrArg (fun w : ℤ × ℤ => w.1) h
  · funext j
    fin_cases j
    exact congrArg Prod.snd h

private def powPatch_gridHom : latticeGraph 1 →g squareLattice where
  toFun := powPatch_grid
  map_rel' := by
    intro u v h
    exact squareLattice_adj.mpr ((latticeGraph_adj_iff u v).mp h)

private theorem powPatch_gridPoint_grid (x : Vertex 1) : powPatchGridPoint (powPatch_grid x) =
  point x := by
  apply WithLp.ofLp_injective
  apply Prod.ext
  · rfl
  · apply PiLp.ext
    intro j
    fin_cases j
    rfl

/-- The band-side assertion from the switch argument, expressed as intersection of strip walks. -/
theorem powPatch_lower_prefix_meets {n : ℕ} {j y : ℤ}
    (q : (latticeGraph 1).Walk (vtx 0 j) (vtx n y)) (hq : q.IsPath) (hstrip : IsStripWalk 0 n q)
    {s r : ℕ} (hsr : s ≤ r) (hr : r ≤ q.length) {e : Pt 1} {S ε : ℝ} {x : Vertex 1}
    (he : ‖e‖ = 1) (hε : 0 < ε) (hε₀ : ε ≤ 1 / 100) (hS : 100 ≤ ε * S)
    (hstart : 4 * S ≤ ‖point (q.getVert s) - point (q.getVert r)‖)
    (hafter : ∀ k, s ≤ k → k ≤ r → ‖point (q.getVert k) - point (q.getVert r)‖ ≤ 5 * S)
    (hbefore : ∀ k < s, 3 * S < ‖point (q.getVert k) - point (q.getVert r)‖)
    (hneigh : ∀ w : Vertex 1, ‖point w - point x‖ ≤ 5 * ε * S + 2 → InStrip 0 n w)
    (hray : PowHalfLineNear q r (q.getVert r) e S ε) (hx : PowPatchBand (q.getVert r) e S ε x) :
    ∀ i < j, ∀ p : (latticeGraph 1).Walk (vtx 0 i) x, IsStripWalk 0 n p →
      ∃ w ∈ p.support, w ∈ q.support := by
  let g := powPatch_gridHom
  let Q : squareLattice.Walk (0, j) ((n : ℤ), y) := q.map g
  let ℓ := powPatchGridLine Q
  have hstartstrip (i : ℤ) : InStrip 0 n (vtx 0 i) := ⟨le_rfl, Int.natCast_nonneg n⟩
  have hsupport : Q.support = q.support.map g := Walk.support_map g q
  have hqstrip : ∀ v ∈ Q.support, 0 ≤ v.1 ∧ v.1 ≤ (n : ℤ) := by
    intro v hv
    have hv' : v ∈ q.support.map g := hsupport ▸ hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv'
    exact contact_support_inStrip q hstrip (hstartstrip j) hw
  have hQlen : Q.length = q.length := Walk.length_map g q
  have hℓ := powPatch_gridLine_isLine Q (hq.map powPatch_grid_injective) hqstrip
  have hfin₁ : ColumnFinite ℓ := fun a => (powPatch_gridLine_coordinateFinite Q a).1
  have hfin₂ : ∀ a : ℤ, {k : ℤ | (ℓ k).2 = a}.Finite := fun a =>
    (powPatch_gridLine_coordinateFinite Q a).2
  have hat (k : ℤ) (hk₀ : 0 ≤ k) (hk : k ≤ q.length) :
      powPatchGridPoint (ℓ k) = point (q.getVert k.toNat) := by
    have h := powPatch_gridLine_at_index Q (k := k.toNat) (by omega)
    rw [Int.toNat_of_nonneg hk₀] at h
    rw [show ℓ k = Q.getVert k.toNat from h, show Q.getVert k.toNat = powPatch_grid (q.getVert
      k.toNat)
      from Walk.getVert_map g q _]
    exact powPatch_gridPoint_grid _
  have hat' (k : ℕ) (hk : k ≤ q.length) : powPatchGridPoint (ℓ k) = point (q.getVert k) := by
    simpa only [Int.toNat_natCast] using hat k (by omega) (by omega)
  have heq : powPatchGridPoint (powPatch_grid x) = point x := powPatch_gridPoint_grid x
  have hsd := hat' s (hsr.trans hr)
  have hrd := hat' r hr
  have hleft : IsLeftOf ℓ (powPatch_grid x) := by
    refine powPatch_transversal_left_any_direction hℓ hfin₁ hfin₂ (by omega : (s : ℤ) ≤ r)
      (N := (q.length : ℤ)) he hε hε₀ hS (by rwa [hsd, hrd]) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      let w := vtx (ℓ k).1 (ℓ k).2
      have hw : powPatchGridPoint (ℓ k) = point w := powPatch_gridPoint_grid w
      rw [hw, heq] at hk
      have h := powPatch_gridLine_index_of_column Q (k := k) (hneigh w hk)
      exact ⟨h.1, by simpa only [hQlen] using h.2⟩
    · intro k hk hks
      rw [hat k hk (by omega), hrd]
      exact hbefore _ (by omega)
    · intro k hk hkr
      rw [hat k (by omega) (by omega), hrd]
      obtain ⟨c, hc, h⟩ := hray.1 k.toNat (by omega) (hafter k.toNat (by omega) (by omega))
      refine ⟨c, hc, ?_⟩
      rwa [show point (q.getVert k.toNat) - point (q.getVert r) + c • e =
        point (q.getVert k.toNat) - (point (q.getVert r) - c • e) by abel]
    · intro k hk hkN hnear
      rw [hat k (by omega) hkN, hrd] at hnear ⊢
      have ht : 3 * S ≤ 5 * S := by nlinarith only [hε, hS]
      obtain ⟨c, hc, h⟩ := hray.2 k.toNat (by omega) (by omega) (hnear.trans ht)
      refine ⟨c, hc, ?_⟩
      rwa [sub_sub]
    · have hrd' : powPatchGridPoint (powPatchGridLine Q (r : ℤ)) = point (q.getVert r) := hrd
      simpa only [heq, hrd', PowPatchBand] using hx
  intro i hij p hp
  by_contra! hdisj
  have hstart' : ((0 : ℤ), i) ∉ Q.support := by
    intro h
    rw [hsupport] at h
    obtain ⟨w, hw, he⟩ := List.mem_map.mp h
    have hw' : w = vtx 0 i := powPatch_grid_injective he
    exact hdisj w (hw'.symm ▸ p.start_mem_support) hw
  have hright := powPatch_gridLine_right_of_below Q (Int.natCast_nonneg n) hqstrip hij hstart'
  obtain ⟨w, hw, hwℓ⟩ := exists_mem_range_of_isLeftOf_of_isRightOf hℓ hfin₁ hleft hright (p.map
    g).reverse
  change w ∈ ((p.map g).reverse).support at hw
  rw [Walk.support_reverse, List.mem_reverse, Walk.support_map] at hw
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  have hvstrip := contact_support_inStrip p hp (hstartstrip i) hv
  have hwQ := (powPatch_gridLine_mem_iff Q (v := g v) hvstrip).mp hwℓ
  rw [hsupport] at hwQ
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hwQ
  have hwv : w = v := powPatch_grid_injective he
  exact hdisj v hv (hwv ▸ hw)

end FPPLattice
