/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.Lattice.CorFill.Certificate
import LeanPool.FPPFluctuations.Lattice.CorChart.Rectangle
import LeanPool.FPPFluctuations.Lattice.CorCoarse.Geometry
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-! Interior margins for short walks used in the fine upper certificate. -/

@[expose] public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace FPPLattice

open CurvatureVariance SimpleGraph

/-- The box of radius `m` around this vertex stays in the rectangle, strictly inside
the strip faces when `m` is positive and the radius is reduced by one. -/
def corFillInterior (k N : ℤ) (x : Vertex 1) (r m : ℕ) (y : Vertex 1) : Prop :=
  max 0 (corColumn k x - r) + m ≤ corColumn k y ∧
  corColumn k y ≤ min N (corColumn k x + r) - m ∧
  x.2 0 - r + m ≤ y.2 0 ∧ y.2 0 ≤ x.2 0 + r - m

theorem corFillInterior_mem {k N : ℤ} {x y : Vertex 1} {r m : ℕ}
    (hy : corFillInterior k N x r m y) :
    y ∈ corBox k x r ∧ corInStrip k 0 N y := by
  obtain ⟨hl, hu, hb, ht⟩ := hy
  have h₁ := le_max_left 0 (corColumn k x - (r : ℤ))
  have h₂ := le_max_right 0 (corColumn k x - (r : ℤ))
  have h₃ := min_le_left N (corColumn k x + (r : ℤ))
  have h₄ := min_le_right N (corColumn k x + (r : ℤ))
  exact ⟨(mem_corBox_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩,
    ⟨by omega, by omega⟩⟩

private theorem corFill_clamp {a b y m : ℤ} (hm : 0 ≤ m)
    (hy : y ∈ Icc a b) (hw : a + 2 * m ≤ b) :
    let z := max (a + m) (min (b - m) y)
    a + m ≤ z ∧ z ≤ b - m ∧ |z - y| ≤ m := by
  intro z
  refine ⟨le_max_left .., max_le (by omega) (min_le_left ..), abs_le.mpr ⟨?_, ?_⟩⟩
  · have h : y - m ≤ min (b - m) y := le_min (by have := hy.2; omega) (by omega)
    have h' := h.trans (le_max_right (a + m) (min (b - m) y))
    dsimp only [z]
    omega
  · have h' : max (a + m) (min (b - m) y) ≤ y + m :=
      max_le (by have := hy.1; omega) ((min_le_right ..).trans (by omega))
    dsimp only [z]
    omega

theorem corFill_exists_interior {k N : ℤ} {x y : Vertex 1} {r m : ℕ}
    (hm : 2 * m ≤ r) (hN : (2 * m : ℤ) ≤ N)
    (hx : corInStrip k 0 N x) (hy : y ∈ corBox k x r) (hys : corInStrip k 0 N y) :
    ∃ z, corFillInterior k N x r m z ∧
      |corColumn k z - corColumn k y| ≤ m ∧ |z.2 0 - y.2 0| ≤ m := by
  let a := max 0 (corColumn k x - (r : ℤ))
  let b := min N (corColumn k x + (r : ℤ))
  obtain ⟨hxl, hxu⟩ := hx
  obtain ⟨hyl, hyu⟩ := hys
  obtain ⟨hl, hu, hb, ht⟩ := (mem_corBox_iff ..).mp hy
  have hab : a + 2 * (m : ℤ) ≤ b := by
    dsimp only [a, b]
    apply le_min <;> rw [← max_add_add_right, max_le_iff] <;> exact ⟨by omega, by omega⟩
  let l := max (a + m) (min (b - m) (corColumn k y))
  let j := max (x.2 0 - r + m) (min (x.2 0 + r - m) (y.2 0))
  have hc := corFill_clamp (m := (m : ℤ)) (Int.natCast_nonneg m)
    (show corColumn k y ∈ Icc a b from ⟨max_le hyl hl, le_min hyu hu⟩) hab
  have hj := corFill_clamp (m := (m : ℤ)) (Int.natCast_nonneg m)
    (show y.2 0 ∈ Icc (x.2 0 - (r : ℤ)) (x.2 0 + (r : ℤ)) from ⟨hb, ht⟩) (by omega)
  refine ⟨corVtx k l j, ?_, ?_, ?_⟩
  · unfold corFillInterior
    rw [corColumn_corVtx, corVtx_height]
    exact ⟨hc.1, hc.2.1, hj.1, hj.2.1⟩
  · rw [corColumn_corVtx]
    exact hc.2.2
  · rw [corVtx_height]
    exact hj.2.2

private theorem corFill_radius_support_le_length {k : ℤ} (hk : |k| ≤ 1)
    {x y z : Vertex 1} (γ : (latticeGraph 1).Walk x y) (hz : z ∈ γ.support) :
    corRadius k (z - x) ≤ γ.length := by
  classical
  exact (corCoarse_radius_sub_le_length hk (γ.takeUntil z hz)).trans
    (γ.length_takeUntil_le_length hz)

theorem corWalkIn_fill_of_length_lt {k N : ℤ} {p x y : Vertex 1} {r m : ℕ}
    (hk : |k| ≤ 1) (hx : corFillInterior k N p r m x)
    (γ : (latticeGraph 1).Walk x y) (hγ : γ.length < m) :
    corWalkIn (corFillEdges k N p r) γ := by
  have hsupport (v : Vertex 1) (hv : v ∈ γ.support) :
      v ∈ corBox k p r ∧ 0 < corColumn k v ∧ corColumn k v < N := by
    have hrad := corFill_radius_support_le_length hk γ hv
    have hmem : v ∈ corBox k x γ.length := hrad
    obtain ⟨hl, hu, hb, ht⟩ := (mem_corBox_iff ..).mp hmem
    obtain ⟨hxl, hxu, hxb, hxt⟩ := hx
    have h₁ := le_max_left 0 (corColumn k p - (r : ℤ))
    have h₂ := le_max_right 0 (corColumn k p - (r : ℤ))
    have h₃ := min_le_left N (corColumn k p + (r : ℤ))
    have h₄ := min_le_right N (corColumn k p + (r : ℤ))
    exact ⟨(mem_corBox_iff ..).mpr ⟨by omega, by omega, by omega, by omega⟩,
      by omega, by omega⟩
  intro d hd
  have hverts (v : Vertex 1) (hv : v ∈ d.edge) : v ∈ γ.support := by
    change v ∈ s(d.fst, d.snd) at hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact γ.dart_fst_mem_support_of_mem_darts hd
    · exact γ.dart_snd_mem_support_of_mem_darts hd
  refine ⟨⟨fun v hv => ⟨(hsupport v (hverts v hv)).2.1.le, (hsupport v (hverts v hv)).2.2.le⟩, ?_⟩,
    fun v hv => (hsupport v (hverts v hv)).1⟩
  rintro ⟨l, hl, hface⟩
  have hdv : d.fst ∈ d.edge := Sym2.mem_mk_left _ _
  have hstrict := (hsupport d.fst (γ.dart_fst_mem_support_of_mem_darts hd)).2
  have heq := hface d.fst hdv
  rcases (mem_insert_iff.mp hl) with rfl | hl
  · omega
  · have h := mem_singleton_iff.mp hl
    omega

end FPPLattice
