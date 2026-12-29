/-
Copyright (c) 2026 Scott Armstrong and Ahmed Bou-Rabee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong, Ahmed Bou-Rabee
-/

/- Adapted for Lean Pool and its pinned dependencies. -/

module

public import LeanPool.FPPFluctuations.AhlbergHoffman.Strict.Improvement.Obligations.LinkLawTranslateAuxBasic

/-!
# Translating crossings and the link (helpers for `link_law_translate`)

A lattice translation `W` maps the walks between the vertex occurrences of two copies in a world to
the walks between
the vertex occurrences of the corresponding copies in the translated world (`shiftWalk`). It
preserves the excess of a
walk (`walkExcess_shiftWalk`) and, when the row and the column are changed accordingly, the
admissibility of a crossing
(`isAdmissibleCrossing_shiftWalk`). Hence the link is the same on both sides (`link_eq_of_corr`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux

variable {P : Measure Config} [IsProbabilityMeasure P] {μ : PlaneNorm} {f : FlatFace μ}
  {g : RoadGeometry f} {n : ℕ+}

/-! ### Translating walks -/

/-- The translate by `W` of a walk from `u'` to `v'`, as a walk from `u` to `v`. -/
def shiftWalk (W : ℤ × ℤ) {u v u' v' : ℤ × ℤ} (hu : Bridge.shiftIso W u' = u)
    (hv : Bridge.shiftIso W v' = v) (γ : grid.Walk u' v') : grid.Walk u v :=
  (Bridge.walkEquivOfIso (Bridge.shiftIso W) u' v' γ).copy hu hv

theorem support_shiftWalk (W : ℤ × ℤ) {u v u' v' : ℤ × ℤ} (hu : Bridge.shiftIso W u' = u)
    (hv : Bridge.shiftIso W v' = v) (γ : grid.Walk u' v') :
    (shiftWalk W hu hv γ).support = γ.support.map (fun x => x + W) := by
  subst hu hv
  rw [shiftWalk, SimpleGraph.Walk.support_copy, Bridge.support_walkEquivOfIso]
  rfl

/-- The infimum over the translated walks is the infimum over the original walks. -/
theorem iInf_shiftWalk (W : ℤ × ℤ) {u v u' v' : ℤ × ℤ} (hu : Bridge.shiftIso W u' = u)
    (hv : Bridge.shiftIso W v' = v) (Ax : grid.Walk u v → Prop) (Ay : grid.Walk u' v' → Prop)
    (cx : grid.Walk u v → ℝ) (cy : grid.Walk u' v' → ℝ)
    (hA : ∀ γ, Ax (shiftWalk W hu hv γ) ↔ Ay γ) (hc : ∀ γ, cx (shiftWalk W hu hv γ) = cy γ) :
    (⨅ (γ : grid.Walk u v) (_ : Ax γ), (cx γ : EReal)) =
      ⨅ (γ : grid.Walk u' v') (_ : Ay γ), (cy γ : EReal) := by
  subst hu hv
  rw [← (Bridge.walkEquivOfIso (Bridge.shiftIso W) u' v').iInf_comp
    (g := fun γ => ⨅ (_ : Ax γ), (cx γ : EReal))]
  refine iInf_congr fun γ => ?_
  have h1 := hA γ
  have h2 := hc γ
  simp only [shiftWalk, SimpleGraph.Walk.copy_rfl_rfl] at h1 h2
  rw [← h2]
  exact iInf_congr_Prop h1 (fun _ => rfl)

theorem walkExcess_shiftWalk (h : Plane →L[ℝ] ℝ) (n : ℕ+) (ω : Config) (W : ℤ × ℤ) {u v u' v' : ℤ ×
  ℤ}
    (hu : Bridge.shiftIso W u' = u) (hv : Bridge.shiftIso W v' = v) (γ : grid.Walk u' v') :
    walkExcess h n ω (shiftWalk W hu hv γ) = walkExcess h n (ω ∘ ⇑(Bridge.edgeShift W)) γ := by
  subst hu hv
  unfold walkExcess shiftWalk
  rw [SimpleGraph.Walk.copy_rfl_rfl, Bridge.walkCost_comp_edgeShift]
  simp only [Bridge.shiftIso_apply, toPlane_add_lattice]
  congr 3
  abel

/-! ### Admissibility -/

theorem abCoord_add' (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    abCoord g (x + y) i = abCoord g x i + abCoord g y i := by
  fin_cases i <;> simp [abCoord] <;> ring

theorem uyCoord_add (g : RoadGeometry f) (x y : Plane) (i : Fin 2) :
    uyCoord g (x + y) i = uyCoord g x i + uyCoord g y i := by
  fin_cases i <;> simp [uyCoord, abCoord_add'] <;> ring

theorem uyCoord_shift (g : RoadGeometry f) (n : ℕ+) (v W : ℤ × ℤ) (i : Fin 2) :
    uyCoord g ((1 / (n : ℝ)) • toPlane (v + W)) i =
      uyCoord g ((1 / (n : ℝ)) • toPlane v) i + uyCoord g ((1 / (n : ℝ)) • toPlane W) i := by
  rw [toPlane_add_lattice, smul_add, uyCoord_add]

theorem forall_fin_map_iff {α β : Type} (l : List α) (F : α → β) (Q : β → β → Prop) :
    (∀ i₁ i₂ : Fin (l.map F).length, i₁ ≤ i₂ → Q (l.map F)[i₁] (l.map F)[i₂]) ↔
      ∀ i₁ i₂ : Fin l.length, i₁ ≤ i₂ → Q (F l[i₁]) (F l[i₂]) := by
  constructor
  · intro h i₁ i₂ hle
    have := h ⟨i₁, by simp⟩ ⟨i₂, by simp⟩ hle
    simpa using this
  · intro h i₁ i₂ hle
    have := h ⟨i₁, by simpa using i₁.isLt⟩ ⟨i₂, by simpa using i₂.isLt⟩ hle
    simpa using this

/-- The conditions of an admissible crossing as a statement about the list of vertices. -/
def AdmList (g : RoadGeometry f) (n : ℕ+) (j k : ℤ) (L : List (ℤ × ℤ)) : Prop :=
  (∀ v ∈ L,
    |uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - rowHeight g k| ≤ bandWidth g ∧
    (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - backAllowance g ≤ uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ∧
    uyCoord g ((1 / (n : ℝ)) • toPlane v) 0 ≤ ((j : ℝ) + 1) * (1 - (g.s : ℝ) ^ 2) + backAllowance
      g) ∧
  ∀ i₁ i₂ : Fin L.length, i₁ ≤ i₂ →
    uyCoord g ((1 / (n : ℝ)) • toPlane L[i₁]) 0 - backAllowance g ≤
      uyCoord g ((1 / (n : ℝ)) • toPlane L[i₂]) 0

theorem isAdmissibleCrossing_iff (g : RoadGeometry f) (n : ℕ+) (φ : ℝ) (j k : ℤ) {a b : ℤ × ℤ}
    (γ : grid.Walk a b) : IsAdmissibleCrossing g n φ j k γ ↔ AdmList g n j k γ.support :=
  Iff.rfl

/-- Translating a crossing by `W` changes its admissibility only through the shift of the row and
the column.
-/
theorem isAdmissibleCrossing_shiftWalk (g : RoadGeometry f) (n : ℕ+) (φ φ' : ℝ) (j j' k k' : ℤ)
    (W : ℤ × ℤ) {u v u' v' : ℤ × ℤ} (hu : Bridge.shiftIso W u' = u) (hv : Bridge.shiftIso W v' = v)
    (γ : grid.Walk u' v')
    (hj : (j : ℝ) * (1 - (g.s : ℝ) ^ 2) - uyCoord g ((1 / (n : ℝ)) • toPlane W) 0 =
      (j' : ℝ) * (1 - (g.s : ℝ) ^ 2))
    (hk : rowHeight g k - uyCoord g ((1 / (n : ℝ)) • toPlane W) 1 = rowHeight g k') :
    IsAdmissibleCrossing g n φ j k (shiftWalk W hu hv γ) ↔ IsAdmissibleCrossing g n φ' j' k' γ := by
  rw [isAdmissibleCrossing_iff, isAdmissibleCrossing_iff, support_shiftWalk]
  unfold AdmList
  refine and_congr ?_ ?_
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, uyCoord_shift]
    refine forall₂_congr fun v _ => ?_
    have e1 : uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 +
        uyCoord g ((1 / (n : ℝ)) • toPlane W) 1 - rowHeight g k =
        uyCoord g ((1 / (n : ℝ)) • toPlane v) 1 - rowHeight g k' := by
      rw [← hk]; ring
    rw [e1]
    unfold backAllowance
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, by linarith, by linarith⟩
    · rintro ⟨h1, h2, h3⟩
      refine ⟨h1, by linarith, by linarith⟩
  · refine (forall_fin_map_iff γ.support (fun x => x + W) (fun a b =>
      uyCoord g ((1 / (n : ℝ)) • toPlane a) 0 - backAllowance g ≤
        uyCoord g ((1 / (n : ℝ)) • toPlane b) 0)).trans ?_
    refine forall₂_congr fun i₁ i₂ => forall_congr' fun _ => ?_
    simp only [uyCoord_shift]
    constructor <;> intro h <;> linarith

end AhlbergHoffman.Strict.Improvement.LinkLawTranslateAux
