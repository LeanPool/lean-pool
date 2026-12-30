/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CrossingMinimizerSpecAuxBasic

/-!
# Helpers for `crossingMinimizer_spec`: the first minimizing crossing

Deterministic core. Fix a world `x` in which the link is finite and the two prepared walls `W_j`,
`W_{j+1}` track their nominal
lines. The set `S` of simple admissible crossings is finite: its vertices lie in a finite set of
lattice points, a simple path
in a finite set of vertices has boundedly many steps, and the tracking of a wall bounds the nominal
level, hence (by the
properness of the nominal clock) the occurrence index, of every wall occurrence in a bounded region.
It is nonempty because a
crossing exists (the link is finite) and loop erasure produces a simple one. So the cost is
minimized on `S`, the minimizing
list of `crossingMinimizer` is nonempty, and, since loop erasure does not increase the cost, the
link equals the cost of the
selected minimizer.
-/

@[expose] public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AhlbergHoffman.Strict.Improvement.CrossingMinimizerSpecAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Finiteness -/

/-- A walk tracking the nominal line `{z + t B}` in the oblique norm has finitely many vertex
occurrences in a set of
lattice points of bounded oblique norm (at scale `n`): the nominal level of such an occurrence is
  bounded and the clock is
proper. -/
theorem finite_index_of_tracking (g : RoadGeometry f) (n : ℕ+) (p : ParametrizedWalk) (z : Plane) (r
M : ℝ)
    (htrack : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint p u - z - p.val.2 u • directionB g)‖ ≤ r)
    (V : Set (ℤ × ℤ)) (hV : ∀ v ∈ V, ‖g.frame ((1 / (n : ℝ)) • toPlane v)‖ ≤ M) :
    {i : ℤ | p.val.1 i ∈ V}.Finite := by
  set T : ℝ := M + ‖g.frame z‖ + r with hT
  refine (p.property.2.2.2.2.1 (-T) T).subset ?_
  intro i hi
  have hi' : p.val.1 i ∈ V := hi
  have h1 := htrack (i : ℝ)
  rw [WallStripAux.walkPoint_intCast] at h1
  have h2 := norm_le_pi_norm
    (g.frame ((1 / (n : ℝ)) • toPlane (p.val.1 i) - z - p.val.2 (i : ℝ) • directionB g)) 1
  rw [Real.norm_eq_abs] at h2
  have hB1 : g.frame (directionB g) 1 = 1 := by simp [WallStripAux.frame_directionB]
  have h3 : g.frame ((1 / (n : ℝ)) • toPlane (p.val.1 i) - z - p.val.2 (i : ℝ) • directionB g) 1 =
      g.frame ((1 / (n : ℝ)) • toPlane (p.val.1 i)) 1 - g.frame z 1 - p.val.2 (i : ℝ) := by
    simp only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hB1, mul_one]
  rw [h3] at h2
  have h4 : |g.frame ((1 / (n : ℝ)) • toPlane (p.val.1 i)) 1| ≤ M := by
    have := norm_le_pi_norm (g.frame ((1 / (n : ℝ)) • toPlane (p.val.1 i))) 1
    rw [Real.norm_eq_abs] at this
    exact this.trans (hV _ hi')
  have h5 : |g.frame z 1| ≤ ‖g.frame z‖ := by
    have := norm_le_pi_norm (g.frame z) 1
    rwa [Real.norm_eq_abs] at this
  have h6 : |p.val.2 (i : ℝ)| ≤ T := by
    obtain ⟨h2a, h2b⟩ := abs_le.1 (h2.trans h1)
    obtain ⟨h4a, h4b⟩ := abs_le.1 h4
    obtain ⟨h5a, h5b⟩ := abs_le.1 h5
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨h6a, h6b⟩ := abs_le.1 h6
  refine ⟨h6b, ?_⟩
  have hmono : p.val.2 (i : ℝ) ≤ p.val.2 ((i : ℝ) + 1) := p.property.2.1 (by linarith)
  linarith

/-- The simple paths between two vertices inside a finite set of vertices form a finite set. -/
theorem finite_paths_in (V : Set (ℤ × ℤ)) (hV : V.Finite) (a b : ℤ × ℤ) :
    {γ : grid.Walk a b | γ.IsPath ∧ ∀ v ∈ γ.support, v ∈ V}.Finite := by
  classical
  refine (boundedPaths_finite a b hV.toFinset.card).subset ?_
  rintro γ ⟨hγ, hsub⟩
  refine ⟨hγ, ?_⟩
  have hcard : γ.support.toFinset.card = γ.support.length := List.toFinset_card_of_nodup
    hγ.support_nodup
  have hle : γ.support.toFinset ⊆ hV.toFinset := by
    intro v hv
    rw [List.mem_toFinset] at hv
    rw [Set.Finite.mem_toFinset]
    exact hsub v hv
  have := Finset.card_le_card hle
  have hl := γ.length_support
  omega

/-- The set of simple admissible crossings of the link `(j, k)` in the world `x`: the triples `(a,
a', γ)` of vertex
occurrences and a simple admissible crossing between them (the set over which `crossingMinimizer`
  minimizes). -/
def crossingSet (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) :
    Set (CrossingTriple π φ j x) :=
  {t | t.2.2.IsPath ∧ IsAdmissibleCrossing g n φ j k t.2.2}

/-- If the two prepared walls track their nominal lines, the set of simple admissible crossings is
finite.
-/
theorem crossingSet_finite (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (r : ℝ)
    (h0 : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n φ (true, j)) x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j)).shift -
        (copyWalk π (gridRoad g n φ (true, j)) x).val.2 u • directionB g)‖ ≤ r)
    (h1 : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n φ (true, j + 1)) x)
    u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j + 1)).shift -
        (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 u • directionB g)‖ ≤ r) :
    (crossingSet π φ j k x).Finite := by
  set M := regionBound g j k with hM
  set V : Set (ℤ × ℤ) := {v | ‖g.frame ((1 / (n : ℝ)) • toPlane v)‖ ≤ M} with hV
  have hVfin : V.Finite := finite_region g n M
  have hI0 := finite_index_of_tracking g n _ _ r M h0 V (fun v hv => hv)
  have hI1 := finite_index_of_tracking g n _ _ r M h1 V (fun v hv => hv)
  refine Set.Finite.subset (hI0.biUnion fun a _ => hI1.biUnion fun a' _ =>
    (finite_paths_in V hVfin _ _).image (fun γ => (⟨a, a', γ⟩ : CrossingTriple π φ j x))) ?_
  intro t ht
  obtain ⟨a, a', γ⟩ := t
  obtain ⟨hpath, hadm⟩ := ht
  have hv : ∀ v ∈ γ.support, v ∈ V := fun v hv => norm_frame_le_regionBound g n j k v (hadm.1 v hv)
  simp only [Set.mem_iUnion]
  exact ⟨a, hv _ γ.start_mem_support, a', hv _ γ.end_mem_support, γ, ⟨hpath, hv⟩, rfl⟩

/-! ### The minimizer -/

/-- Deterministic core of `crossingMinimizer_spec`: if the link is finite and the two prepared walls
track their nominal
lines, the first minimizing simple crossing exists and its cost is the link. -/
theorem exists_minimizer (π : RoadPair P g n) (φ : ℝ) (j k : ℤ) (x : World π.U (Bool × ℤ)) (r : ℝ)
    (hlink : link π φ j k x < ⊤)
    (h0 : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n φ (true, j)) x) u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j)).shift -
        (copyWalk π (gridRoad g n φ (true, j)) x).val.2 u • directionB g)‖ ≤ r)
    (h1 : ∀ u : ℝ, ‖g.frame ((1 / (n : ℝ)) • walkPoint (copyWalk π (gridRoad g n φ (true, j + 1)) x)
    u -
        (1 / (n : ℝ)) • toPlane (gridRoad g n φ (true, j + 1)).shift -
        (copyWalk π (gridRoad g n φ (true, j + 1)) x).val.2 u • directionB g)‖ ≤ r) :
    ∃ t : CrossingTriple π φ j x, crossingMinimizer π φ j k x = some t ∧
      link π φ j k x = (linkCost π φ j k x t.1 t.2.1 t.2.2 : EReal) := by
  classical
  have hfin := crossingSet_finite π φ j k x r h0 h1
  obtain ⟨a, a', γ, hγ⟩ : ∃ (a a' : ℤ) (γ : grid.Walk ((copyWalk π (gridRoad g n φ
      (true, j)) x).val.1
  a)
      ((copyWalk π (gridRoad g n φ (true, j + 1)) x).val.1 a')), IsAdmissibleCrossing g n φ j k γ :=
      by
    by_contra hno
    exact hlink.ne (link_eq_top_of_forall_not_admissible π φ j k x fun a a' γ hγ => hno ⟨a, a', γ,
    hγ⟩)
  have hne : (crossingSet π φ j k x).Nonempty :=
    ⟨⟨a, a', γ.bypass⟩, γ.bypass_isPath, isAdmissibleCrossing_bypass g n φ j k γ hγ⟩
  obtain ⟨t₀, ht₀, hmin₀⟩ := Set.exists_min_image (crossingSet π φ j k x)
    (fun t : CrossingTriple π φ j x => linkCost π φ j k x t.1 t.2.1 t.2.2) hfin hne
  have hex : ∃ N : ℕ, ∃ t ∈ crossingSet π φ j k x,
      (∀ t' ∈ crossingSet π φ j k x, linkCost π φ j k x t.1 t.2.1 t.2.2 ≤ linkCost π φ j k x t'.1
      t'.2.1 t'.2.2) ∧
      Encodable.encode (t.1 - ⌊wallCenter π φ j k x⌋, t.2.1 - ⌊wallCenter π φ (j + 1) k x⌋,
        walkCode t.2.2) = N :=
    ⟨_, t₀, ht₀, hmin₀, rfl⟩
  have hcm : crossingMinimizer π φ j k x = some (Classical.choose (Nat.find_spec hex)) := by
    unfold crossingMinimizer
    exact dite_eq_left_of_eq_true (eq_true hex)
  obtain ⟨hmem, hmin, -⟩ := Classical.choose_spec (Nat.find_spec hex)
  refine ⟨_, hcm, le_antisymm ?_ ?_⟩
  · exact link_le_linkCost π φ j k x _ _ _ hmem.2
  · refine le_iInf fun a => le_iInf fun a' => le_iInf fun γ => le_iInf fun hγ => ?_
    exact EReal.coe_le_coe_iff.2 <|
      (hmin ⟨a, a', γ.bypass⟩ ⟨γ.bypass_isPath, isAdmissibleCrossing_bypass g n φ j k γ hγ⟩).trans
        (linkCost_bypass_le π φ j k x a a' γ)

end AhlbergHoffman.Strict.Improvement.CrossingMinimizerSpecAux
