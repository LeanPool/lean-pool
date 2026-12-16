/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Probability.Distributions.SetBernoulli
import Mathlib.SetTheory.Cardinal.Continuum
public import LeanPool.FPPFluctuations.Lattice.Strip.Defs
public import LeanPool.FPPFluctuations.Lattice.Defs
import LeanPool.FPPLimitShape.AhlbergHoffman.Bridge.Basic
import LeanPool.FPPFluctuations.AhlbergHoffman.Infra.Planar.Strip

/-! The vertical-ray separation used in the transfer argument of power.tex, lines 377–380 and 429.
-/

public section

namespace FPPLattice

open CurvatureVariance SimpleGraph Set
open AhlbergHoffman.Planar
open AhlbergHoffman.Bridge (gridIso toVertex)

private theorem pow_ray_strip_columns {a b : ℤ} {u v : Vertex 1}
    (p : (latticeGraph 1).Walk u v) (hp : IsStripWalk a b p) (hu : InStrip a b u) :
    ∀ z ∈ p.support, InStrip a b z := by
  induction p with
  | nil =>
    intro z hz
    exact (Walk.mem_support_nil_iff.mp hz).symm ▸ hu
  | @cons u w v h p ih =>
    let d : (latticeGraph 1).Dart := ⟨(u, w), h⟩
    have hd : d ∈ (Walk.cons h p).darts := by
      rw [Walk.darts_cons]
      exact List.mem_cons_self
    have hw : InStrip a b w := (hp d hd).1 w (Sym2.mem_mk_right _ _)
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hu
    · exact ih (fun e he => hp e (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ he)) hw z hz

private def powRayGridHom : latticeGraph 1 →g squareLattice where
  toFun := toVertex.symm
  map_rel' h := by
    rw [squareLattice_eq_fromRel]
    exact gridIso.symm.map_adj_iff.mpr h

private theorem pow_ray_mem_support_map {u v : Vertex 1} (P : (latticeGraph 1).Walk u v)
    (z : ℤ × ℤ) :
    z ∈ (P.map powRayGridHom).support ↔ toVertex z ∈ P.support := by
  rw [Walk.support_map, List.mem_map]
  change (∃ w, w ∈ P.support ∧ toVertex.symm w = z) ↔ _
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa only [Equiv.apply_symm_apply] using hw
  · intro hz
    exact ⟨toVertex z, hz, toVertex.symm_apply_apply z⟩

private theorem pow_ray_grid_columns {a b : ℤ} {u v : Vertex 1}
    (P : (latticeGraph 1).Walk u v) (hP : IsStripWalk a b P) (hu : InStrip a b u) :
    ∀ z ∈ (P.map powRayGridHom).support, a ≤ z.1 ∧ z.1 ≤ b := by
  intro z hz
  exact pow_ray_strip_columns P hP hu (toVertex z) ((pow_ray_mem_support_map P z).mp hz)

private theorem pow_ray_grid_disjoint {u v s x : Vertex 1}
    (P : (latticeGraph 1).Walk u v) (Q : (latticeGraph 1).Walk s x)
    (h : Disjoint (↑P.support.toFinset : Set (Vertex 1)) (↑Q.support.toFinset : Set (Vertex 1))) :
    ∀ z ∈ (P.map powRayGridHom).support, z ∉ (Q.map powRayGridHom).support := by
  intro z hzP hzQ
  exact Set.disjoint_left.mp h
    (List.mem_toFinset.mpr ((pow_ray_mem_support_map P z).mp hzP))
    (List.mem_toFinset.mpr ((pow_ray_mem_support_map Q z).mp hzQ))

private theorem pow_ray_mem_support_hWalk_of_le {y a b : ℤ} {z : ℤ × ℤ}
    (hab : a ≤ b) (hz : z ∈ (hWalk y a b).support) :
    z.2 = y ∧ a ≤ z.1 ∧ z.1 ≤ b := by
  obtain ⟨hy, hx | hx⟩ := mem_support_hWalk hz
  · exact ⟨hy, hx⟩
  · exact ⟨hy, by omega, by omega⟩

private theorem pow_ray_grid_downward {a b i j y : ℤ} {x : ℤ × ℤ}
    (P : squareLattice.Walk (a, i) (b, y)) (Q : squareLattice.Walk (a, j) x)
    (hij : i < j)
    (hP : ∀ z ∈ P.support, a ≤ z.1 ∧ z.1 ≤ b)
    (hQ : ∀ z ∈ Q.support, a ≤ z.1 ∧ z.1 ≤ b)
    (hdisj : ∀ z ∈ P.support, z ∉ Q.support) :
    ∃ z ∈ P.support, z.1 = x.1 ∧ z.2 ≤ x.2 := by
  have hab : a ≤ b := (hP _ P.end_mem_support).1
  obtain ⟨hxa, hxb⟩ := hQ _ Q.end_mem_support
  obtain ⟨M, hM⟩ := exists_bound_list (P.support ++ Q.support) (fun z => -z.2)
  let B : ℤ := -M
  have hBP : ∀ z ∈ P.support, B < z.2 := by
    intro z hz
    have := hM z (List.mem_append_left _ hz)
    change -M < z.2
    omega
  have hBQ : ∀ z ∈ Q.support, B < z.2 := by
    intro z hz
    have := hM z (List.mem_append_right _ hz)
    change -M < z.2
    omega
  have hBi : B < i := hBP _ P.start_mem_support
  have hBy : B < y := hBP _ P.end_mem_support
  have hBx : B < x.2 := hBQ _ Q.end_mem_support
  let L := hWalk i (a - 1) a
  let R := hWalk y b (b + 1)
  let U := hWalk j (a - 1) a
  let V := vWalk x.1 x.2 B
  let H := hWalk B x.1 (b + 1)
  let P' := L.append (P.append R)
  let Q' := U.append (Q.append (V.append H))
  have hL : ∀ z ∈ L.support, z.2 = i ∧ a - 1 ≤ z.1 ∧ z.1 ≤ a :=
    fun z hz => pow_ray_mem_support_hWalk_of_le (by omega) hz
  have hR : ∀ z ∈ R.support, z.2 = y ∧ b ≤ z.1 ∧ z.1 ≤ b + 1 :=
    fun z hz => pow_ray_mem_support_hWalk_of_le (by omega) hz
  have hU : ∀ z ∈ U.support, z.2 = j ∧ a - 1 ≤ z.1 ∧ z.1 ≤ a :=
    fun z hz => pow_ray_mem_support_hWalk_of_le (by omega) hz
  have hV : ∀ z ∈ V.support, z.1 = x.1 ∧ z.2 ≤ x.2 := by
    intro z hz
    obtain ⟨he, h | h⟩ := mem_support_vWalk hz
    · exact ⟨he, by omega⟩
    · exact ⟨he, h.2⟩
  have hH : ∀ z ∈ H.support, z.2 = B ∧ x.1 ≤ z.1 ∧ z.1 ≤ b + 1 :=
    fun z hz => pow_ray_mem_support_hWalk_of_le (by omega) hz
  have hP' : ∀ z ∈ P'.support, a - 1 ≤ z.1 ∧ z.1 ≤ b + 1 := by
    intro z hz
    simp only [P', Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz | hz
    · obtain ⟨_, hl, hr⟩ := hL z hz
      exact ⟨hl, by omega⟩
    · obtain ⟨hl, hr⟩ := hP z hz
      exact ⟨by omega, by omega⟩
    · obtain ⟨_, hl, hr⟩ := hR z hz
      exact ⟨by omega, hr⟩
  have hQ' : ∀ z ∈ Q'.support, a - 1 ≤ z.1 ∧ z.1 ≤ b + 1 := by
    intro z hz
    simp only [Q', Walk.mem_support_append_iff] at hz
    rcases hz with hz | hz | hz | hz
    · obtain ⟨_, hl, hr⟩ := hU z hz
      exact ⟨hl, by omega⟩
    · obtain ⟨hl, hr⟩ := hQ z hz
      exact ⟨by omega, by omega⟩
    · rw [(hV z hz).1]
      exact ⟨by omega, by omega⟩
    · obtain ⟨_, hl, hr⟩ := hH z hz
      exact ⟨by omega, hr⟩
  obtain ⟨z, hzP', hzQ'⟩ :=
    exists_mem_support_of_strip P' Q' hP' hQ' rfl rfl rfl rfl hij hBy
  -- Any point of an extension in the original columns is its original endpoint.
  have hPcases : z ∈ P.support ∨ (z.1 = a - 1 ∧ z.2 = i) ∨ (z.1 = b + 1 ∧ z.2 = y) := by
    simp only [P', Walk.mem_support_append_iff] at hzP'
    rcases hzP' with hz | hz | hz
    · obtain ⟨hy, hl, hr⟩ := hL z hz
      rcases eq_or_lt_of_le hr with he | he
      · have hz : z = (a, i) := Prod.ext he hy
        exact Or.inl (hz.symm ▸ P.start_mem_support)
      · exact Or.inr (Or.inl ⟨by omega, hy⟩)
    · exact Or.inl hz
    · obtain ⟨hy, hl, hr⟩ := hR z hz
      rcases eq_or_lt_of_le hl with he | he
      · have hz : z = (b, y) := Prod.ext he.symm hy
        exact Or.inl (hz.symm ▸ P.end_mem_support)
      · exact Or.inr (Or.inr ⟨by omega, hy⟩)
  have hQcases :
      z ∈ Q.support ∨ (z.1 = a - 1 ∧ z.2 = j) ∨ z ∈ V.support ∨ z.2 = B := by
    simp only [Q', Walk.mem_support_append_iff] at hzQ'
    rcases hzQ' with hz | hz | hz | hz
    · obtain ⟨hy, hl, hr⟩ := hU z hz
      rcases eq_or_lt_of_le hr with he | he
      · have hz : z = (a, j) := Prod.ext he hy
        exact Or.inl (hz.symm ▸ Q.start_mem_support)
      · exact Or.inr (Or.inl ⟨by omega, hy⟩)
    · exact Or.inl hz
    · exact Or.inr (Or.inr (Or.inl hz))
    · exact Or.inr (Or.inr (Or.inr (hH z hz).1))
  rcases hPcases with hzP | ⟨hl, hi⟩ | ⟨hr, hy⟩
  · rcases hQcases with hzQ | ⟨hl, _⟩ | hzV | hb
    · exact (hdisj z hzP hzQ).elim
    · have := (hP z hzP).1
      omega
    · exact ⟨z, hzP, hV z hzV⟩
    · have := hBP z hzP
      omega
  · rcases hQcases with hzQ | ⟨_, hj⟩ | hzV | hb
    · have := (hQ z hzQ).1
      omega
    · omega
    · have := (hV z hzV).1
      omega
    · omega
  · rcases hQcases with hzQ | ⟨hl, _⟩ | hzV | hb
    · have := (hQ z hzQ).2
      omega
    · omega
    · have := (hV z hzV).1
      omega
    · omega

/-- A disjoint walk from the upper start stays above some vertex of the lower crossing in its
terminal column, as in power.tex, lines 377–380. -/
theorem pow_downward_ray_meets_of_disjoint
    (n : ℕ) (hn : 2 ≤ n) (i j y : ℤ) (hij : i < j) (x : Vertex 1)
    (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
    (η : (latticeGraph 1).Walk (vtx 0 j) x)
    (hγ : IsStripWalk 0 n γ) (hη : IsStripWalk 0 n η)
    (hdisj : Disjoint (↑γ.support.toFinset : Set (Vertex 1)) (↑η.support.toFinset : Set (Vertex 1)))
    :
    ∃ v ∈ γ.support, v.1 = x.1 ∧ v.2 0 ≤ x.2 0 := by
  have hn₀ : (0 : ℤ) ≤ n := by omega
  have hi : InStrip 0 n (vtx 0 i) := ⟨le_rfl, hn₀⟩
  have hj : InStrip 0 n (vtx 0 j) := ⟨le_rfl, hn₀⟩
  obtain ⟨z, hz, hz₁, hz₂⟩ := pow_ray_grid_downward
    (γ.map powRayGridHom) (η.map powRayGridHom) hij
    (pow_ray_grid_columns γ hγ hi) (pow_ray_grid_columns η hη hj)
    (pow_ray_grid_disjoint γ η hdisj)
  exact ⟨toVertex z, (pow_ray_mem_support_map γ z).mp hz, hz₁, hz₂⟩

private theorem pow_ray_mem_support_reflect {u v z : ℤ × ℤ} (P : squareLattice.Walk u v)
    (hz : z ∈ (P.map reflectHom).support) : ∃ w ∈ P.support, reflect w = z := by
  rw [Walk.support_map, List.mem_map] at hz
  exact hz

private theorem pow_ray_grid_upward {a b i j y : ℤ} {x : ℤ × ℤ}
    (P : squareLattice.Walk (a, i) (b, y)) (Q : squareLattice.Walk (a, j) x)
    (hji : j < i)
    (hP : ∀ z ∈ P.support, a ≤ z.1 ∧ z.1 ≤ b)
    (hQ : ∀ z ∈ Q.support, a ≤ z.1 ∧ z.1 ≤ b)
    (hdisj : ∀ z ∈ P.support, z ∉ Q.support) :
    ∃ z ∈ P.support, z.1 = x.1 ∧ x.2 ≤ z.2 := by
  have within {u v : ℤ × ℤ} (p : squareLattice.Walk u v)
      (hp : ∀ z ∈ p.support, a ≤ z.1 ∧ z.1 ≤ b) :
      ∀ z ∈ (p.map reflectHom).support, a ≤ z.1 ∧ z.1 ≤ b := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := pow_ray_mem_support_reflect p hz
    exact hp w hw
  have hdisj' : ∀ z ∈ (P.map reflectHom).support, z ∉ (Q.map reflectHom).support := by
    intro z hzP hzQ
    obtain ⟨u, hu, rfl⟩ := pow_ray_mem_support_reflect P hzP
    obtain ⟨v, hv, he⟩ := pow_ray_mem_support_reflect Q hzQ
    have huv : v = u := reflect.injective he
    exact hdisj u hu (huv ▸ hv)
  obtain ⟨z, hz, hz₁, hz₂⟩ := pow_ray_grid_downward
    (P.map reflectHom) (Q.map reflectHom) (neg_lt_neg hji)
    (within P hP) (within Q hQ) hdisj'
  obtain ⟨w, hw, rfl⟩ := pow_ray_mem_support_reflect P hz
  have hheight : -w.2 ≤ -x.2 := hz₂
  exact ⟨w, hw, hz₁, neg_le_neg_iff.mp hheight⟩

/-- The upward-ray version of `pow_downward_ray_meets_of_disjoint`, by reflection in height. -/
theorem pow_upward_ray_meets_of_disjoint
    (n : ℕ) (hn : 2 ≤ n) (i j y : ℤ) (hji : j < i) (x : Vertex 1)
    (γ : (latticeGraph 1).Walk (vtx 0 i) (vtx n y))
    (η : (latticeGraph 1).Walk (vtx 0 j) x)
    (hγ : IsStripWalk 0 n γ) (hη : IsStripWalk 0 n η)
    (hdisj : Disjoint (↑γ.support.toFinset : Set (Vertex 1)) (↑η.support.toFinset : Set (Vertex 1)))
    :
    ∃ v ∈ γ.support, v.1 = x.1 ∧ x.2 0 ≤ v.2 0 := by
  have hn₀ : (0 : ℤ) ≤ n := by omega
  have hi : InStrip 0 n (vtx 0 i) := ⟨le_rfl, hn₀⟩
  have hj : InStrip 0 n (vtx 0 j) := ⟨le_rfl, hn₀⟩
  obtain ⟨z, hz, hz₁, hz₂⟩ := pow_ray_grid_upward
    (γ.map powRayGridHom) (η.map powRayGridHom) hji
    (pow_ray_grid_columns γ hγ hi) (pow_ray_grid_columns η hη hj)
    (pow_ray_grid_disjoint γ η hdisj)
  exact ⟨toVertex z, (pow_ray_mem_support_map γ z).mp hz, hz₁, hz₂⟩

end FPPLattice
