/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Core.Access
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.GridCornerPotentialMeanAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MarkedGaugeTranslateAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.WorldLawIndepDisjointAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.MergeWorldMeasurePreservingAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LocalMajorantAux
public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.BoxExcessIntegrableAuxBasic

/-!
# Deterministic helpers for `accessField_iid`

Source: Part V, Section 7.1. Integer translations of the `(A,B)` coordinates by `(Δ₁, Δ₂)` are the
lattice
translations of the plane by `w = Δ₁ nA + Δ₂ nB` (a lattice vector on the scales divisible by `q`).
They move

* the observation region of the cell `z'` to that of the cell `z' + Δ`
(`mem_observationRegion_shift_iff`),
* the edges of the box of `z'` to the edges of the box of `z' + Δ` (`edgeShift_mem_boxEdges_iff`),
hence the
  restricted passage times (`restrictedPassage_edgeShift`).

Merging commutes with the transformation of worlds (`worldTransform_mergeWorld`). The observation
regions of two
different sites of one translate of `S ℤ²` are disjoint (`disjoint_observationRegion`), and the
conditional mean over a
region is measurable (`measurable_condMean`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AhlbergHoffman.Strict.Improvement.CommonPointExistsAux (coord_sub coord_smul coord_A coord_B)
open AhlbergHoffman.Strict.Improvement.BoxExcessGePotentialAux (coord_add)

namespace AhlbergHoffman.Strict.Improvement.AccessFieldIidAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Translating the `(A,B)` coordinates by an integer vector -/

/-- The lattice vector of the translation of the `(A,B)` coordinates by `(z.1 - z'.1, z.2 - z'.2)`.
-/
def shiftVec (a b z z' : ℤ × ℤ) : ℤ × ℤ := (z.1 - z'.1) • a + (z.2 - z'.2) • b

theorem abCoord_shiftVec {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (z z' : ℤ × ℤ) (i : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • toPlane (shiftVec a b z z')) i = cellCoord z i - cellCoord z' i := by
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast n.ne_zero
  have h : (1 / (n : ℝ)) • toPlane (shiftVec a b z z') =
      ((z.1 - z'.1 : ℤ) : ℝ) • directionA g + ((z.2 - z'.2 : ℤ) : ℝ) • directionB g := by
    unfold shiftVec
    rw [toPlane_add_lattice, GridCornerPotentialMeanAux.toPlane_zsmul,
      GridCornerPotentialMeanAux.toPlane_zsmul, ha, hb]
    simp only [smul_add, smul_smul]
    congr 2 <;> field_simp
  rw [h, coord_add, coord_smul, coord_smul, coord_A, coord_B]
  fin_cases i <;> simp [cellCoord]

theorem abCoord_sub_shiftVec {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (z z' : ℤ × ℤ) (y : Plane) (i : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • (y - toPlane (shiftVec a b z z'))) i =
      abCoord g ((1 / (n : ℝ)) • y) i - (cellCoord z i - cellCoord z' i) := by
  rw [smul_sub, coord_sub, abCoord_shiftVec ha hb]

theorem abCoord_add_shiftVec {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (z z' : ℤ × ℤ) (v : ℤ × ℤ) (i : Fin 2) :
    abCoord g ((1 / (n : ℝ)) • toPlane (v + shiftVec a b z z')) i =
      abCoord g ((1 / (n : ℝ)) • toPlane v) i + (cellCoord z i - cellCoord z' i) := by
  rw [toPlane_add_lattice, smul_add, coord_add, abCoord_shiftVec ha hb]

/-- The observation region of `z` is the translate by `shiftVec` of the observation region of `z'`.
-/
theorem mem_observationRegion_shift_iff {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (r_obs : ℕ) (z z' : ℤ × ℤ) (p : Plane) :
    p - toPlane (shiftVec a b z z') ∈ observationRegion g n r_obs z' ↔ p ∈ observationRegion g n
      r_obs z := by
  simp only [observationRegion, Set.mem_ofPred_eq, abCoord_sub_shiftVec ha hb]
  refine forall_congr' fun i => ?_
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem setOf_sub_mem_observationRegion {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (r_obs : ℕ) (z z' : ℤ × ℤ) :
    {p | p - toPlane (shiftVec a b z z') ∈ observationRegion g n r_obs z'} = observationRegion g n
      r_obs z :=
  Set.ext fun p => mem_observationRegion_shift_iff ha hb r_obs z z' p

/-! ### The box edges and the restricted passage times -/

/-- The translation by `shiftVec` maps the edges of the box of `z'` onto those of the box of `z`. -/
theorem edgeShift_mem_boxEdges_iff {a b : ℤ × ℤ} (ha : toPlane a = (n : ℝ) • directionA g)
    (hb : toPlane b = (n : ℝ) • directionB g) (S : ℕ) (z z' : ℤ × ℤ) (e : Edge) :
    Bridge.edgeShift (shiftVec a b z z') e ∈ boxEdges g n S z ↔ e ∈ boxEdges g n S z' := by
  have key : ∀ (v : ℤ × ℤ) (i : Fin 2),
      |abCoord g ((1 / (n : ℝ)) • toPlane (v + shiftVec a b z z')) i - cellCoord z i| =
        |abCoord g ((1 / (n : ℝ)) • toPlane v) i - cellCoord z' i| := fun v i => by
    rw [abCoord_add_shiftVec ha hb]
    congr 1
    ring
  unfold boxEdges
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro h v hv i
    have := h (v + shiftVec a b z z') (by
      rw [Bridge.coe_edgeShift, Sym2.mem_map]
      exact ⟨v, hv, rfl⟩) i
    rwa [key] at this
  · intro h v hv i
    rw [Bridge.coe_edgeShift, Sym2.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [key]
    exact h u hu i

/-- Restricted passage times of a translated configuration. -/
theorem restrictedPassage_edgeShift (ω : Config) (w : ℤ × ℤ) (E E' : Set Edge)
    (hE : ∀ e : Edge, Bridge.edgeShift w e ∈ E' ↔ e ∈ E) (u v : ℤ × ℤ) :
    restrictedPassage (ω ∘ ⇑(Bridge.edgeShift w)) E u v = restrictedPassage ω E' (u + w) (v + w) :=
      by
  unfold restrictedPassage
  refine Eq.trans ?_ ((Bridge.walkEquivOfIso (Bridge.shiftIso w) u v).iInf_comp
    (g := fun γ' : grid.Walk (Bridge.shiftIso w u) (Bridge.shiftIso w v) =>
      ⨅ (_ : ∀ d ∈ γ'.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E'), (walkCost ω γ' : ℝ≥0∞)))
  refine iInf_congr fun γ => ?_
  have hcost : walkCost (ω ∘ ⇑(Bridge.edgeShift w)) γ =
      walkCost ω (Bridge.walkEquivOfIso (Bridge.shiftIso w) u v γ) :=
        Bridge.walkCost_comp_edgeShift ω w γ
  have hprop : (∀ d ∈ γ.darts, (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E) ↔
      (∀ d ∈ (Bridge.walkEquivOfIso (Bridge.shiftIso w) u v γ).darts,
        (⟨d.edge, d.edge_mem⟩ : Edge) ∈ E') := by
    rw [Bridge.walkEquivOfIso_apply, SimpleGraph.Walk.darts_map]
    constructor
    · intro h d' hd'
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hd'
      exact (hE ⟨d.edge, d.edge_mem⟩).2 (h d hd)
    · intro h d hd
      exact (hE ⟨d.edge, d.edge_mem⟩).1 (h _ (List.mem_map_of_mem hd))
  simp only [hcost]
  exact iInf_congr_Prop hprop fun _ => rfl

/-! ### Merging and the transformation of worlds -/

/-- Merging commutes with relabelling. -/
theorem mergeWorld_relabel (U : PrivateField) {Λ : Type} (σ : Λ → Λ) (I : Set Plane) (x y : World U
  Λ) :
    mergeWorld I (GridCornerPotentialMeanAux.relabel U σ x) (GridCornerPotentialMeanAux.relabel U σ
      y) =
      GridCornerPotentialMeanAux.relabel U σ (mergeWorld I x y) := rfl

/-- Merging two transformed worlds is the transform of merging along the translated region. -/
theorem worldTransform_mergeWorld (U : PrivateField) {Λ : Type} (σ : Λ → Λ) (w : ℤ × ℤ) (I : Set
  Plane)
    (x y : World U Λ) :
    mergeWorld I (GridCornerPotentialMeanAux.worldTransform U σ w x)
        (GridCornerPotentialMeanAux.worldTransform U σ w y) =
      GridCornerPotentialMeanAux.worldTransform U σ w (mergeWorld {p | p - toPlane w ∈ I} x y) := by
  unfold GridCornerPotentialMeanAux.worldTransform
  rw [mergeWorld_worldShift, mergeWorld_relabel]

/-! ### The observation regions of one translate are disjoint -/

theorem eq_of_mem_cells {S r : ℕ} (hS : 2 * r < S) {u u' c : ℤ} (hu : (S : ℤ) ∣ u - c)
    (hu' : (S : ℤ) ∣ u' - c) {t : ℝ} (h1 : (u : ℝ) - r ≤ t) (h2 : t < u + r + 1) (h1' : (u' : ℝ) -
      r ≤ t)
    (h2' : t < u' + r + 1) : u = u' := by
  have hd : (S : ℤ) ∣ u - u' := by
    have := dvd_sub hu hu'
    rwa [sub_sub_sub_cancel_right] at this
  have hlt1 : ((u - u' : ℤ) : ℝ) < ((2 * (r : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
  have hlt2 : ((u' - u : ℤ) : ℝ) < ((2 * (r : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
  have h3 : u - u' < 2 * (r : ℤ) + 1 := by exact_mod_cast hlt1
  have h4 : u' - u < 2 * (r : ℤ) + 1 := by exact_mod_cast hlt2
  have h5 : |u - u'| < (S : ℤ) := by
    rw [abs_lt]
    constructor <;> omega
  have := Int.eq_zero_of_abs_lt_dvd hd h5
  omega

theorem disjoint_observationRegion (S rObs r₀ : ℕ) (hS : 100 * (rObs + r₀) < S) (c : ℤ × ℤ) {z z' :
  ℤ × ℤ}
    (hz : (S : ℤ) ∣ z.1 - c.1 ∧ (S : ℤ) ∣ z.2 - c.2) (hz' : (S : ℤ) ∣ z'.1 - c.1 ∧ (S : ℤ) ∣ z'.2 -
      c.2)
    (hne : z ≠ z') :
    Disjoint (observationRegion g n rObs z) (observationRegion g n rObs z') := by
  rw [Set.disjoint_left]
  intro y hy hy'
  have hS' : 2 * rObs < S := by omega
  have h0 := hy 0
  have h1 := hy 1
  have h0' := hy' 0
  have h1' := hy' 1
  simp only [cellCoord, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1 h0' h1'
  have e1 := eq_of_mem_cells hS' hz.1 hz'.1 (t := abCoord g ((1 / (n : ℝ)) • y) 0) h0.1 (by
    linarith [h0.2])
    h0'.1 (by linarith [h0'.2])
  have e2 := eq_of_mem_cells hS' hz.2 hz'.2 (t := abCoord g ((1 / (n : ℝ)) • y) 1) h1.1 (by
    linarith [h1.2])
    h1'.1 (by linarith [h1'.2])
  exact hne (Prod.ext e1 e2)

end AhlbergHoffman.Strict.Improvement.AccessFieldIidAux
