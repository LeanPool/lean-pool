/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.AccountingAuxDefs
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CopyWindowLocalAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.ExteriorProjectionAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.CommonPointExistsAuxBasic
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WindowQuantitiesLocalAux

/-!
# Geometry for `centerCost_local`

Source: Part V, Lemma 7.2.

The center cost reads the physical weights on the edges of the connecting walk `γ`, the clocks,
gauges and signed
excesses of two road copies at occurrences near the endpoints of `γ`. All of these lie in the
observation region
`I = z + [-r_obs, r_obs + 1)²` (in the `(A, B)` coordinates of scaled space), because the vertices
of `γ` are within
`3K` of the cell `z` and `r_obs ≥ 3K + 48`.

* `nominal_near`: if a vertex of a tracking copy is within `ρ` of the cell, the nominal point of the
copy at a level
  `t` is within `ρ + 1 + |t - τ|` of it, `τ` the level of the vertex.
* `tube_subset_obs`, `gauge_subset_obs`: the radius-`11` tube of a window of levels and the gauge
windows of its
  marked cuts lie in `I` when the nominal points do (with a margin of `40`).
* `weight_eq_of_support`: the physical weight of every edge of a walk inside the ball of radius `3K`
is read in `I`.
* `walkExcess_copy_eq`: the excess of a walk is unchanged by transporting its endpoints and agreeing
weights.
-/

@[expose] public section

open MeasureTheory Set
open AhlbergHoffman.Strict.R415.P1
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (abCoord_le s_lt' s_pos' coord_sub
  coord_smul)
open AhlbergHoffman.Strict.Improvement.ExteriorProjectionAux (coord_add coord_copyDirection
  coord_copyNominal_sub)

namespace AhlbergHoffman.Strict.Improvement.AccountingAux

variable {μ : PlaneNorm} {f : FlatFace μ} {g : RoadGeometry f} {n : ℕ+} {Λ : Type}

/-- The `(A, B)` coordinates of the direction of a copy are at most `1`. -/
theorem abs_coord_copyDirection_le (c : RoadCopy Λ) (k : Fin 2) :
    |abCoord g (copyDirection g c) k| ≤ 1 := by
  rw [coord_copyDirection]
  cases h : c.isB <;> fin_cases k <;> simp

/-- The nominal point of a copy at level `t` is within `ρ + 1 + |t - τ|` of the center of the cell
when a tracking
vertex of the copy, at level `τ`, is within `ρ` of it. -/
theorem nominal_near (c : RoadCopy Λ) (V : Plane) (τ t : ℝ) (zc : Fin 2 → ℝ) (ρ : ℝ)
    (htrack : ‖g.frame (V - (1 / (n : ℝ)) • toPlane c.shift - τ • copyDirection g c)‖ ≤ (g.s : ℝ) /
    1000)
    (hV : ∀ i, |abCoord g V i - zc i| ≤ ρ) (i : Fin 2) :
    |abCoord g (copyNominal g n c t) i - zc i| ≤ ρ + 1 + |t - τ| := by
  have hs := s_lt' g
  have hs0 := s_pos' g
  have hE : |abCoord g (V - (1 / (n : ℝ)) • toPlane c.shift - τ • copyDirection g c) i| ≤ 1 := by
    have := abCoord_le g (V - (1 / (n : ℝ)) • toPlane c.shift - τ • copyDirection g c) i
    linarith
  have e1 : abCoord g (V - (1 / (n : ℝ)) • toPlane c.shift - τ • copyDirection g c) i =
      abCoord g V i - abCoord g ((1 / (n : ℝ)) • toPlane c.shift) i - τ * abCoord g (copyDirection g
      c) i := by
    simp only [coord_sub, coord_smul]
  have e2 := coord_copyNominal_sub g n c t V i
  rw [coord_sub, ← coord_copyDirection (g := g) c] at e2
  have e3 : abCoord g ((1 / (n : ℝ)) • toPlane c.shift - V) i =
      abCoord g ((1 / (n : ℝ)) • toPlane c.shift) i - abCoord g V i := coord_sub _ _ _ _
  have hd := abs_coord_copyDirection_le (g := g) c i
  have hd2 : |(t - τ) * abCoord g (copyDirection g c) i| ≤ |t - τ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hd
  obtain ⟨hE1, hE2⟩ := abs_le.mp hE
  obtain ⟨hd1, hd3⟩ := abs_le.mp hd2
  obtain ⟨hV1, hV2⟩ := abs_le.mp (hV i)
  have hmul : (t - τ) * abCoord g (copyDirection g c) i =
      t * abCoord g (copyDirection g c) i - τ * abCoord g (copyDirection g c) i := by ring
  rw [abs_le]
  constructor <;> nlinarith

/-- A point within `40` (in `(A, B)` coordinates) of a nominal point near the cell lies in the
observation region.
-/
theorem mem_observationRegion_of_near {rObs : ℕ} {z : ℤ × ℤ} {y nom : Plane}
    (h1 : ∀ i, |abCoord g ((1 / (n : ℝ)) • y - nom) i| ≤ 40)
    (h2 : ∀ i, |abCoord g nom i - cellCoord z i| ≤ (rObs : ℝ) - 40) :
    y ∈ observationRegion g n rObs z := by
  intro i
  have e : abCoord g ((1 / (n : ℝ)) • y) i = abCoord g ((1 / (n : ℝ)) • y - nom) i + abCoord g nom i
  := by
    rw [coord_sub]; ring
  obtain ⟨a1, a2⟩ := abs_le.mp (h1 i)
  obtain ⟨b1, b2⟩ := abs_le.mp (h2 i)
  rw [e]
  constructor <;> linarith

/-- The radius-`11` tube over a window of levels lies in the observation region if the nominal
points do.
-/
theorem tube_subset_obs (c : RoadCopy Λ) {A B : ℝ} {rObs : ℕ} {z : ℤ × ℤ}
    (h : ∀ t ∈ Icc A B, ∀ i, |abCoord g (copyNominal g n c t) i - cellCoord z i| ≤ (rObs : ℝ) - 40)
    :
    CopyWindowLocal.copyTube g n c A B ⊆ observationRegion g n rObs z := by
  rintro y ⟨t, ht, hy⟩
  refine mem_observationRegion_of_near (nom := copyNominal g n c t) (fun i => ?_) (h t ht)
  have := abCoord_le g ((1 / (n : ℝ)) • y - copyNominal g n c t) i
  linarith

/-- The gauge window of a marked cut lies in the observation region if its nominal point does. -/
theorem gauge_subset_obs (c : RoadCopy Λ) (i : ℤ) {rObs : ℕ} {z : ℤ × ℤ}
    (h : ∀ k, |abCoord g (copyNominal g n c (i : ℝ)) k - cellCoord z k| ≤ (rObs : ℝ) - 40) :
    gaugeWindow g n c i ⊆ observationRegion g n rObs z := by
  intro y hy
  exact mem_observationRegion_of_near (nom := copyNominal g n c (i : ℝ)) (fun k => (norm_le_pi_norm
  _ k).trans hy) h

/-- The `(A, B)` coordinate of the midpoint of two lattice points is the mean of their coordinates.
-/
theorem coord_midpoint (a b : ℤ × ℤ) (i : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • midpoint ℝ (toPlane a) (toPlane b)) i =
      (abCoord g ((1 / (n : ℝ)) • toPlane a) i + abCoord g ((1 / (n : ℝ)) • toPlane b) i) / 2 := by
  have e : (1 / (n : ℝ)) • midpoint ℝ (toPlane a) (toPlane b) =
      (1 / 2 : ℝ) • ((1 / (n : ℝ)) • toPlane a + (1 / (n : ℝ)) • toPlane b) := by
    rw [midpoint_eq_smul_add, smul_comm, ← smul_add, smul_add]
    simp
  rw [e, coord_smul, coord_add]
  ring

variable {P : Measure Config} [IsProbabilityMeasure P]

/-- The physical weight of every edge of a walk inside the ball of radius `3K` about the cell is
read in the
observation region, hence agrees in every merge along it. -/
theorem weight_eq_of_support (π : RoadPair P g n) {u v : ℤ × ℤ} (γ : grid.Walk u v) {K rObs : ℕ} {z
: ℤ × ℤ}
    (hr : 3 * (K : ℝ) ≤ rObs)
    (hγ : ∀ w ∈ γ.support, ∀ i : Fin 2,
      |abCoord g ((1 / (n : ℝ)) • toPlane w) i - cellCoord z i| ≤ 3 * (K : ℝ))
    (x y : World π.U (Bool × ℤ)) :
    ∀ d ∈ γ.darts, (mergeWorld (observationRegion g n rObs z) x y).1 ⟨d.edge, d.edge_mem⟩ =
      x.1 ⟨d.edge, d.edge_mem⟩ := by
  intro d hd
  have h1 := hγ d.fst (SimpleGraph.Walk.dart_fst_mem_support_of_mem_darts γ hd)
  have h2 := hγ d.snd (SimpleGraph.Walk.dart_snd_mem_support_of_mem_darts γ hd)
  have hmem : edgeMidpoint (⟨d.edge, d.edge_mem⟩ : Edge) ∈ observationRegion g n rObs z := by
    rw [CopyWindowLocal.edgeMidpoint_eq (a := d.fst) (b := d.snd) rfl]
    intro i
    rw [coord_midpoint]
    obtain ⟨a1, a2⟩ := abs_le.mp (h1 i)
    obtain ⟨b1, b2⟩ := abs_le.mp (h2 i)
    constructor <;> linarith
  simp [mergeWorld, hmem]

/-- The excess of a walk is unchanged by transporting its endpoints along equalities and by changing
the weights
along its darts to agreeing ones. -/
theorem walkExcess_copy_eq (h : Plane →L[ℝ] ℝ) (n : ℕ+) {u v u' v' : ℤ × ℤ} (γ : grid.Walk u v)
    (hu : u = u') (hv : v = v') {ω ω' : Config}
    (hω : ∀ d ∈ γ.darts, ω' ⟨d.edge, d.edge_mem⟩ = ω ⟨d.edge, d.edge_mem⟩) :
    walkExcess h n ω' (γ.copy hu hv) = walkExcess h n ω γ := by
  subst hu hv
  unfold walkExcess walkCost
  simp only [SimpleGraph.Walk.copy_rfl_rfl]
  rw [List.map_congr_left hω]

end AhlbergHoffman.Strict.Improvement.AccountingAux
